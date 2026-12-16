# Contributing

## Useful tasks

1. Review the definitions against the source: [docs/problem.md](docs/problem.md) lists them,
   and [`Results.lean`](TransportConeEndpoint/Results.lean) states the theorems. In particular check
   the model of the conjugate space and its transpose, the endpoint set `sourceCfcLiteralEndpoint`,
   and the pair cone `sourceOrthPairConeLiteral`.
2. Settle the question for other topologies on the bounded operators (for example the strong or
   weak operator topology), which the source leaves open.
3. Settle whether the closure of the pair cone is exactly the compact part of the endpoint cone.
   This is not claimed here.
4. Report whether `scripts/verify.sh` works on your system.

## Rules

- No `sorry`, no new axioms, no `native_decide`.
- Run `scripts/verify.sh` before proposing a change.
- A change to a definition used by [`Results.lean`](TransportConeEndpoint/Results.lean) changes what
  is claimed. Propose it separately and explain why.
- Keep claims in the documentation to what Lean checks. Mark written but unformalized
  arguments as such.

Contributions are accepted under the Apache License 2.0, as in [LICENSE](LICENSE).
