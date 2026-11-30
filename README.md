# Lean companion to the Aziz–Mackenzie cake-cutting protocol

The formalization represents Robertson–Webb protocols as bounded decision trees. A tree is fixed before the valuation profile is supplied. At a cut, its correctness proof covers every legal reply, including all choices of endpoint on a zero-value interval.

In [BoundedCake.lean](BoundedCake.lean), `AzizMackenzie.BoundedCake.main` proves the protocol for every positive number of agents with finite atomless valuations. The theorem `all_runs` states that an execution exists for each profile and that every execution returns disjoint shares covering the entire cake, satisfies envy-freeness, and stays within the published query bound.

The partial connected allocation appears in [ConnectedProtocol.lean](ConnectedProtocol.lean). The proportional partial allocation after one visit per cutter is in [MainPrefixTree.lean](MainPrefixTree.lean). [AbsolutePartial.lean](AbsolutePartial.lean) states the two exact partial-allocation bounds from the abstract, including startup queries. [OperationalSharp.lean](OperationalSharp.lean) gives the relative bounds even for the least worst-case query count of SubCore. [SubCoreBudget.lean](SubCoreBudget.lean) proves the branching estimate for the recursive machine. [PaperCounting.lean](PaperCounting.lean) accounts for the initial measurements in the Core bound. The four-agent base program and its checked bound of 496 queries are in [FourCompactBase.lean](FourCompactBase.lean). [roots.json](roots.json) lists the entry modules selected for the paper and its proof inspector.

The [interactive proof inspector](https://simonwmackenzie.github.io/aziz-mackenzie-bounded-lean/inspector/) displays the revised manuscript beside the Lean statements and proofs. The [manuscript PDF](https://simonwmackenzie.github.io/aziz-mackenzie-bounded-lean/inspector/paper.pdf) is the edition verified here. The [arXiv record](https://arxiv.org/abs/1604.03655) contains the submission history.

## Checking the sources

Install Lean's Elan toolchain manager and Git. Open a terminal in this directory and run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean 4.30.0 and all dependency revisions. The axiom check enumerates the project's declarations, including internal theorems. It accepts `propext`, `Classical.choice`, and `Quot.sound`.

The following command recompiles the proof in a fresh output directory, writes source indexes, and records the individual compiler results and the axiom audit.

```sh
python replay.py
```

To select an empty output directory, pass `--results DIRECTORY`. To use a local project with the same dependency revisions, pass `--dependency-cache PATH/TO/.lake/packages`. The replay reports the location of `verification.json`, `audit.jsonl`, and the compiled module indexes.
