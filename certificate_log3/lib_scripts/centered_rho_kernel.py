"""Certified polynomial rho model on [0,2a] for every finite a>0."""

from flint import arb, arb_series, ctx


def cauchy_data(support):
    support = arb(support)
    if not support.is_finite() or not support > 0:
        raise ValueError('Positive finite radius required')
    radius = (support**2 + 4).sqrt()
    gap = 4 / (radius + support)
    majorant = 8 * (support + 1) * (gap / 2).exp() + (radius + support) / 8
    ratio = support / radius
    if not 0 < ratio < 1:
        raise ValueError('Increase precision to resolve the Cauchy ratio')
    return radius, majorant.upper(), ratio


def operator_error(support, order):
    if order < 0:
        raise ValueError('Nonnegative polynomial order required')
    _, majorant, ratio = cauchy_data(support)
    return (2 * support * majorant * ratio**(order + 1) / (1 - ratio)).upper()


def choose_order(support, tolerance):
    support, tolerance = arb(support), arb(tolerance)
    if not tolerance.is_finite() or not tolerance > 0:
        raise ValueError('Positive finite tolerance required')
    _, majorant, ratio = cauchy_data(support)
    threshold = (tolerance * (1 - ratio) / (2 * support * majorant)).log() / ratio.log()
    order = max(0, int(threshold.upper().ceil().unique_fmpz()))
    while not operator_error(support, order) < tolerance:
        order += 1
    return order


def centered_coefficients(support, order):
    cauchy_data(support)
    if order < 0:
        raise ValueError('Nonnegative polynomial order required')
    old_cap = ctx.cap
    try:
        ctx.cap = order + 1
        variable = arb_series([support, arb(1)], order + 1)
        series = (-variable / 2).exp() / (1 - (-2 * variable).exp()) - 1 / (2 * variable)
        result = [series[index] for index in range(order + 1)]
        if not all(value.is_finite() for value in result):
            raise ValueError('Nonfinite formal coefficients; increase precision')
        return result
    finally:
        ctx.cap = old_cap


def monomial_coefficients(support, centered):
    if not centered:
        raise ValueError('Empty polynomial')
    result = [centered[-1]]
    for coefficient in reversed(centered[:-1]):
        expanded = [arb(0) for _ in range(len(result) + 1)]
        for degree, value in enumerate(result):
            expanded[degree] -= support * value
            expanded[degree + 1] += value
        expanded[0] += coefficient
        result = expanded
    return result


def evaluate_centered(argument, support, coefficients):
    value = arb(0)
    for coefficient in reversed(coefficients):
        value = value * (argument - support) + coefficient
    return value


def odd_gamma_bound(support, order, subdivisions=1024):
    if subdivisions < 1:
        raise ValueError('Positive partition size required')
    coefficients = centered_coefficients(support, order)
    error = operator_error(support, order) / (2 * support)
    lows, highs = [], []
    for index in range(subdivisions):
        argument = (2 * support * index / subdivisions).union(2 * support * (index + 1) / subdivisions)
        value = evaluate_centered(argument, support, coefficients)
        lows.append(value.lower())
        highs.append(value.upper())
    lower, upper = (min(lows) - error).lower(), (max(highs) + error).upper()
    return min((support * (upper - lower)).upper(), support.upper()), lower, upper
