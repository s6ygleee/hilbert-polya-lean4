"""Decimal audit of the stored finite Feshbach diagnostics."""

import csv
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 80


def require(condition, message):
    if not condition:
        raise AssertionError(message)
    print(f"PASS {message}")


def main():
    root = Path(__file__).resolve().parents[1]
    rows = list(csv.DictReader((root / "data" / "feshbach_checkpoint.csv").open(encoding="ascii")))
    K = [Decimal(row["refined_K"]) for row in rows]
    require(all(value > 0 for value in K), "K positive at 80 decimal digits")
    require(all(K[i] > K[i + 1] for i in range(len(K) - 1)), "K strictly decreases at 80 decimal digits")
    for row, value in zip(rows, K):
        overlap = Decimal(row["overlap"])
        predicted = (Decimal(1) + value * value).sqrt() ** Decimal(-1)
        residual = predicted - overlap
        ratio = Decimal(row["eta"]) / Decimal(row["odd_even_gap"])
        print(
            "FESHBACH_DECIMAL",
            row["lambda_sq"],
            "predicted_overlap=", predicted,
            "residual=", residual,
            "eta_over_gap=", ratio,
        )
        require(abs(residual) < Decimal("6e-8"), f"overlap relation lambda_sq={row['lambda_sq']}")
    require(Decimal(rows[0]["eta"]) > Decimal(rows[1]["eta"]) > Decimal(rows[2]["eta"]), "eta decreases")
    print("DECIMAL FESHBACH AUDIT: PASS")


if __name__ == "__main__":
    main()

