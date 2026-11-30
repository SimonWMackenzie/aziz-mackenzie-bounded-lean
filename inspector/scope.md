# What Lean verifies

The Main protocol divides the entire interval among any positive number of agents. Each agent may receive several intervals. For every agent, the value of their own share is at least the value they assign to anyone else's share.

In the formalization, the number of agents determines a single Robertson–Webb query tree. The protocol learns interval values and cut positions through Evaluate and Cut queries. Each feasible Cut can have several correct replies. The theorem proves that an execution exists and that every admissible execution terminates within the stated bound and returns a complete, literally disjoint, envy-free allocation.

| Result in the manuscript | Where to read the formal proof |
| --- | --- |
| Main for every positive number of agents, including the stated six-level query bound | `BoundedCake.main` and `BoundedCake.all_runs` in `BoundedCake.lean`. The underlying notions of a run and an allocation are in `Target.lean`. |
| Interval valuations allowed in the paper | `PhysicalTarget.represents_raw_profile` constructs finite atomless measures agreeing on all interval values. The model permits zero-valued agents, flat intervals and unnormalized totals. |
| Core and SubCore | `SubCoreMachine.boundedCore_ok` in `CoreBounded.lean` connects the recursive symbolic operations to actual queries. It supplies an envy-free partial allocation, two whole pieces including the cutter's, and the query bound. |
| Discrepancy, extraction, compensation and recursive division | `DiscrepancyHeight.lean`, `GoLeftTrace.lean`, `GoLeftMain.lean` and `MainCompact.lean` supply the physical operations and proofs used by Main. |
| Small populations | The one- and two-agent proofs are in `Target.lean`, the three-agent Selfridge–Conway proof in `SelfridgeVerified.lean`, and the four-agent construction in `FourCompactBase.lean`. The four-agent tree has height 496. |
| Proportional partial allocation | `MainSchedule.partial_allocation` in `MainPrefixTree.lean` proves that a sweep through the cutters gives each agent at least a 1/n share by their own measure, with no envy. |
| Connected partial allocation | `ConnectedProtocol.connected_pieces` and `ConnectedProtocol.each_share_isConnected` prove that each agent receives a nonempty connected piece worth at least 1/(3n) of their whole-cake value, with no envy. |
| Costs of both partial allocations | `AbsolutePartial.proportional` and `AbsolutePartial.connected` give the exact bound n³(n²)ⁿ, including initial evaluations. In `OperationalSharp.lean`, `OperationalCost.proportional_relative` and `OperationalCost.connected_relative` allow any genuine worst-case upper bound F for SubCore, including the least one. The proof counts input preparation and gives a concrete family with a quadratic number of queries in a single SubCore call. |

The complete allocation uses adjacent cells with consistent endpoint ownership. In the connected partial allocation an agent who assigns zero value to the entire cake can use length to resolve choices. Fairness is evaluated using that agent's original valuation.

The statements cover deterministic query complexity. Numerical calculations on previously returned real numbers and operations on finite symbolic records are local computations in this model. The inspector links the mathematical statements and the six displayed procedures to their relevant Lean declarations. The archive contains the sources and pinned dependencies' revision information for an independent replay.

