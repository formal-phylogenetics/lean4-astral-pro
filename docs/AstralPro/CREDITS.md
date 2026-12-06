# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization while other sessions
  formalized ASTRAL-II, ASTRAL-III and ASTRAL-multi, with the instruction to decide without asking
  and to aim to formalize everything.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (VS Code extension), in
  one session, which a summary of the context continued, with sub-agents of the same model. There was
  no draft: the formalization started from the collection's layout, with
  [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) as a requirement.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection (lean4-phylogenetics, `docs/CONVENTIONS.md`).
- Review: no person has reviewed the proofs. Sub-agents (Claude Opus 5.5), each other than the
  writer, reviewed the statements against the paper before the proofs, compared the formal proofs
  with the paper's arguments, and checked the report's findings and its account of the literature.

## First formalization (2026-12-05 and 2026-12-06)

How it was made:

- Phase 0 and the inventory (main session): the paper, its supplement and the corrigendum, read from
  the published texts; the collection's libraries searched for what the paper needs (hierarchies,
  unrooted trees and ASTRAL's recursion in lean4-phylogenetics; ASTRAL's problem, its Theorem 2 and
  the NP-hardness of MQSST in lean4-astral). The paper's claims were checked by brute force in Python
  on random trees before they were stated. One sub-agent looked for the definition of the GDL model
  that the paper cites. The sessions working on the ASTRAL family shared the cited results through a
  common registry, so that each result is formalized once.
- Statements and the Challenge (main session), then their independent review against the paper
  (one sub-agent), whose findings were applied before the proofs.
- Proofs: twelve sub-agents in parallel, each on one part, against private snapshots of the build
  (the quartets and Propositions 1 and 2; Lemma 2; Lemmas 3 and 4; the dynamic program and
  Theorem 1; Claim 1 and Algorithm 1; the GDL law; Proposition 3; Theorem 2; Algorithm 2 and Claim 3;
  Claim 2 and consistency under the multispecies coalescent; the NP-hardness; the figures), resumed
  six times for follow-up statements. A thirteenth searched the literature. The main session
  integrated their work, wrote the bridge to the Challenge and the Solution, and fixed what the
  provers found: a helper lemma on Algorithm 2's sample, false for the empty set, and the postorder
  relation of Definition 7, which had to require an internal node.
- Verification (main session): the axiom audit, the route check (the differences between the
  formal and the paper's routes were either removed, by routing the variants of Theorem 2 through
  Theorem 2, or recorded with their reasons), Comparator, then the cleanup.
- The audit of the paper and the documents (main session), then two independent checks: the formal
  proofs against the paper's arguments (one sub-agent), which found gaps of the paper that the report
  did not list and Theorem 2's added step unreported as a departure; and the report's findings and
  literature (one sub-agent), which found that two hypotheses on Algorithm 2's tree completion could
  not hold together, that Claim 2's scope was overstated, that the cited NP-hardness belongs to Lafond
  and Scornavacca, and errors in the account of the literature. Their findings were applied. One more
  sub-agent checked the directions of the report's Section 11 against the literature.

Figures, from 2026-12-05 22:51 CST (UTC-06:00) to the commit that completes [`REPORT.md`](REPORT.md)
(2026-12-06 02:05 CST):

- elapsed time: 3.2 hours;
- sub-agents: 18, all launched by the main session (one to find the GDL model's definition, the
  statement reviewer, twelve provers, the literature search, the proof reviewer, the report checker
  and the checker of Section 11), at most 14 running at once, 6 resumptions, 6.2 hours of working
  time in total;
- sub-agents: 1,320 tool calls; tokens: 2.31 M output, 6.05 M input, 243 M cache reads;
- main session: 475 tool calls; tokens: 0.68 M output, 1.41 M input, 218 M cache reads;
- model calls: Claude Opus 5.5, 469 by the main session and 1,258 by the sub-agents.

The figures come from the session transcript (the skill's `scripts/session_stats.py`). They leave
out the maintainer's time and the other sessions of the ASTRAL family that ran at the same time.

## Requiring lean4-astral-iii (2026-12-06)

The formalization was published at `48047a4` with Claim 3 conditional on Kane and Tao's bound. When
the maintainer reported that lean4-astral-iii was published, the main session, in the same session
and with no sub-agent:

- required lean4-astral-iii at the commit of its catalog entry, and proved Kane and Tao's bound and
  its exponent from its theorems, which removed the hypothesis from Claim 3;
- replaced its own restatements of two of ASTRAL's results by those of lean4-astral-ii and
  lean4-astral-iii, whose names they shared, so that the libraries can be imported together;
- reran the build, the audit, the route check and Comparator, and updated the documents.

Figures, from the maintainer's message (2026-12-06 08:19 CST) to the commit that completes the change
(`0265ddc`, 08:30 CST):

- elapsed time: 0.18 hours;
- main session: 67 tool calls; tokens: 0.07 M output, 0.15 M input, 15 M cache reads;
- model calls: Claude Opus 5.5, 65 by the main session.
