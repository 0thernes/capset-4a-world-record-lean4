# Evidence by claim

| Object | Lean evidence | Independent Python scope |
|---|---|---|
| Flag table | [Degree, mass, triangle and bidirectionality checks](CapSet4aRecord/FlagTable.lean) | Reconstructs 401 edges, checks extensions and degrees, and verifies the mass and $\eta=42728205/134217728$. |
| Pivot masks | [132 masks, weights, distances, area and base at 120](CapSet4aRecord/PivotCode.lean) | Checks 8,646 pairs, the area $146151/131072$ and the arithmetic at 120. |
| Uniform tail | [Scaled Pascal recurrence and bound for all $b\ge120$](CapSet4aRecord/Tail.lean) | No all-length conclusion from numerical testing. |
| Seven-dimensional alphabets | [Finite seed and coloring checks](CapSet4aRecord/Alphabets7D.lean) | Tests sizes, the complement defining $U$ and the exclusion of $-M-M$ from $U$. |
| Walk | [Oriented triple test and algebraic implications](CapSet4aRecord/WalkSync.lean) | Tests all triples using the six interior positions and two ports, then checks the scores and forward heads. |
| Four rounds | [One-dimensional chain](CapSet4aRecord/BootstrapCert.lean) | Recomputes the rate and matrix inequalities. The two-dimensional last-round calculation is Python only. |

The [paper](paper/main.pdf) explains the arithmetic behind these comparisons. The [negative tests](scripts/tamper_test.py) reject thirteen specific perturbations. The two increased final parameters fail for the given inputs. A failed parameter test gives no upper bound on cap-set growth.
