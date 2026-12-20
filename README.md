# The maximum perimeter of a convex equilateral 16-gon of diameter at most one

**[Preprint (PDF)](main.pdf)** · [LaTeX](main.tex) · [Verification output](verification.txt) · [File checksums](SHA256SUMS)

**Zhonghan Wang** · [Zenodo](https://doi.org/10.5281/zenodo.25440632) · [Lean 4 source](https://github.com/Wangzhonghan311/reinhardt16/tree/b266c214d0c84503b48bfdc7e21aa1806871123c) · [Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000017&version=1)

The formalization covers global optimality and uniqueness up to congruence.

On 20 December 2026 the author attribution was clarified. The mathematical results, proofs and verification code are unchanged. [Original release](https://github.com/Wangzhonghan311/reinhardt16/releases/tag/v1.1.0).

We prove global optimality and uniqueness up to congruence of the equilateral 16-gon of Bingane and Audet. A difference-body estimate bounds radial displacements. The closure equation fixes the sign pattern and forces equality. The Lean 4 proof permits collinear boundary vertices and both orientations.

## Reproduction

From the repository root, run

```sh
python3 -I -S verify.py
bash lean/replay.sh --all
```

Use Bash, gzip, Python 3.10+ and Lean 4.37.0-rc2. The original export is self-contained. See the [proof](REPORT.md), [explicit statement](lean/Statement.lean), [source and replay instructions](lean/README.md) and [third-party notices](lean/NOTICE.md). The separate palomar branch packages the proof for statement comparison. The kernel checks the formal statements. It does not certify any claim of publication priority.

## Contributors and terms

Zhonghan Wang led the research, set its direction and specified the verification requirements. He takes responsibility for the paper. OpenAI Codex contributed to the development of the proof from an exploratory polar reduction, produced the Lean formalization and verification scripts, and drafted the manuscript. This preprint has not been peer reviewed.

The manuscript and original accompanying data are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Source code is distributed under [Apache-2.0](LICENSE). Third-party materials retain their original licences.

Release v1.1.1, 20 December 2026. To typeset the manuscript, compile main.tex twice with pdfLaTeX or use Tectonic.
