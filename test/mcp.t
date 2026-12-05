SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

The MCP server on the signature and the interpretation of cli.t. Each line
on the standard input is one request; each answer is one line on the
standard output. Nothing here reaches a database: every query is rejected.

  $ cat > signature.json <<'EOF'
  > { "relations": [
  >     { "name": "patient", "columns": ["id"], "key": "id" },
  >     { "name": "condition",
  >       "columns": ["id", "patient_id", "verification_status"],
  >       "key": "id",
  >       "validity": "condition.verification_status IS DISTINCT FROM 'refuted'" },
  >     { "name": "condition_coding", "columns": ["condition_id", "system", "code"] } ] }
  > EOF

  $ cat > interpretation.json <<'EOF'
  > { "namespace": "public",
  >   "relations": [
  >     { "name": "patient", "table": "patient" },
  >     { "name": "condition", "table": "conditions" },
  >     { "name": "condition_coding", "table": "condition_codings" } ] }
  > EOF

The protocol. A client of an earlier revision opens with initialize and is
told the one revision spoken here. Every request carries the revision and
the capabilities of the client in its _meta; one without them is refused,
and so is one of another revision. server/discover names the revision and
the tools. ping is gone from this revision. A line that is no JSON gets the
error for it.

  $ cat > protocol.jsonl <<'EOF'
  > {"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25","capabilities":{},"clientInfo":{"name":"a client","version":"1"}}}
  > {"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}
  > {"jsonrpc":"2.0","id":3,"method":"server/discover","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}
  > {"jsonrpc":"2.0","id":4,"method":"server/discover","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2025-11-25","io.modelcontextprotocol/clientCapabilities":{}}}}
  > {"jsonrpc":"2.0","id":5,"method":"ping","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}
  > not json
  > EOF

  $ clearwater mcp --signature signature.json --interpretation interpretation.json < protocol.jsonl
  {"jsonrpc":"2.0","id":1,"error":{"code":-32602,"message":"Unsupported protocol version","data":{"supported":["2026-07-28"],"requested":"2025-11-25"}}}
  {"jsonrpc":"2.0","id":2,"error":{"code":-32602,"message":"a request must carry io.modelcontextprotocol/protocolVersion and io.modelcontextprotocol/clientCapabilities in its _meta"}}
  {"jsonrpc":"2.0","id":3,"result":{"resultType":"complete","supportedVersions":["2026-07-28"],"capabilities":{"tools":{}},"ttlMs":0,"cacheScope":"private","_meta":{"io.modelcontextprotocol/serverInfo":{"name":"clearwater","version":"0.1.0"}}}}
  {"jsonrpc":"2.0","id":4,"error":{"code":-32022,"message":"Unsupported protocol version","data":{"supported":["2026-07-28"],"requested":"2025-11-25"}}}
  {"jsonrpc":"2.0","id":5,"error":{"code":-32601,"message":"Method not found: ping"}}
  {"jsonrpc":"2.0","id":null,"error":{"code":-32700,"message":"Parse error"}}

The one tool is run.

  $ printf '%s\n' '{"jsonrpc":"2.0","id":6,"method":"tools/list","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}' | clearwater mcp --signature signature.json --interpretation interpretation.json | grep -o '"name":"run"'
  "name":"run"

The tool. A rejected query comes back with its reasons, for the model to
write again, and nobody is asked. When the model asks for an exemption, a
client that cannot ask a person in a form is told so; one that can gets the
question for the person inside the result. When the person declines, the
same call comes back with that answer, and the rejection stands. A tool of
another name does not exist.

  $ cat > tool.jsonl <<'EOF'
  > {"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"run","arguments":{"query":"SELECT COUNT(*) FROM patient p JOIN conditions c ON c.patient_id = p.id","grain":"c.id"},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}
  > {"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"run","arguments":{"query":"SELECT COUNT(*) FROM patient p JOIN conditions c ON c.patient_id = p.id","grain":"c.id","ask_for_exemption":true},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}
  > {"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"run","arguments":{"query":"SELECT COUNT(*) FROM patient p JOIN conditions c ON c.patient_id = p.id","grain":"c.id","ask_for_exemption":true},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{"elicitation":{}}}}}
  > {"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"run","arguments":{"query":"SELECT COUNT(*) FROM patient p JOIN conditions c ON c.patient_id = p.id","grain":"c.id","ask_for_exemption":true},"inputResponses":{"exemption":{"action":"decline"}},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{"elicitation":{}}}}}
  > {"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"count","arguments":{},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}
  > EOF

  $ clearwater mcp --signature signature.json --interpretation interpretation.json < tool.jsonl
  {"jsonrpc":"2.0","id":7,"result":{"resultType":"complete","content":[{"type":"text","text":"rejected\n  condition as c: its validity, written on c, must be a condition of WHERE; when c is on the right side of a LEFT JOIN, of that join's ON instead"}],"isError":true}}
  {"jsonrpc":"2.0","id":8,"result":{"resultType":"complete","content":[{"type":"text","text":"rejected\n  condition as c: its validity, written on c, must be a condition of WHERE; when c is on the right side of a LEFT JOIN, of that join's ON instead\nnot exempted: the client cannot ask a person"}],"isError":true}}
  {"jsonrpc":"2.0","id":9,"result":{"resultType":"input_required","inputRequests":{"exemption":{"method":"elicitation/create","params":{"mode":"form","message":"Clearwater rejected a query that the model wants to run: SELECT COUNT(*) FROM patient p JOIN conditions c ON c.patient_id = p.id. Why: condition as c: its validity, written on c, must be a condition of WHERE; when c is on the right side of a LEFT JOIN, of that join's ON instead. To let it run once, give your reason; nothing is stored.","requestedSchema":{"type":"object","properties":{"reason":{"type":"string","title":"Reason","description":"Why this query may run once although the check rejected it"}},"required":["reason"]}}}}}}
  {"jsonrpc":"2.0","id":10,"result":{"resultType":"complete","content":[{"type":"text","text":"rejected\n  condition as c: its validity, written on c, must be a condition of WHERE; when c is on the right side of a LEFT JOIN, of that join's ON instead\nnot exempted: the person declined"}],"isError":true}}
  {"jsonrpc":"2.0","id":11,"error":{"code":-32602,"message":"Unknown tool: count"}}
