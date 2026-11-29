# Final public release checklist

This file records the coordinated publication step for the integrated paper's
Lean project. Do not publish or mint a DOI until the paper and formalization
have reached their agreed final state.

## Current repository state

- This directory is already an independent Git repository.
- Current working branch: `lean-4.36-strict-verification`.
- No Git remote is configured yet.
- The manuscript has no citation to this repository's Git URL or a Zenodo DOI.
- No Zenodo DOI has been minted. Do not insert a guessed or placeholder DOI in
  the manuscript.

## One coordinated release, after technical completion

1. Finish the manuscript and Lean proofs; make `scripts/check_full_formalization.py`
   pass for the manuscript version intended for release.
2. Run the strict verification pipeline and preserve its receipts. Run the
   numerical reproduction smoke profile and record tool versions.
3. Review the release file list, remove generated build/cache files from the
   archive, confirm licenses for code and paper, and verify that no private or
   temporary working material is included.
4. Create the public Git hosting repository, add its remote here, commit the
   reviewed source, and create a versioned release/tag.
5. Archive that exact release on Zenodo and obtain the version-specific DOI.
6. Add the public Git URL and Zenodo DOI to the paper's software/code
   availability citation and bibliography. Keep the existing citation to the
   separate Torus-Node Lean archive distinct from this project.
7. Rebuild and inspect the final PDF and source bundle. Verify that the cited
   Git tag, archived Zenodo version, Lean receipt, and paper commit describe the
   same release.
8. Upload the final paper source and PDF to arXiv. Record the arXiv identifier
   back in the repository's release metadata if desired.

## Items to decide at release time

- Public Git hosting and repository URL.
- Code license and paper/source license.
- Version number and tag naming.
- Zenodo creator metadata, abstract, keywords, and community.
- Add a short code-availability paragraph at the end of the paper's Formal
  Verification appendix, plus a bibliography entry for the versioned software
  release. Keep its citation distinct from the existing Torus-Node Lean archive.
- Final arXiv category and submission metadata.

The order matters: the Zenodo DOI is inserted into the manuscript only after
Zenodo has archived the final tagged code release. Updating the manuscript
afterward does not require changing the archived code unless the code itself
changes.
