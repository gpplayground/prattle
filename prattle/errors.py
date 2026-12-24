class PrattleError(Exception):
    """A parse, type, verification, or artifact-validation failure."""


def location(node):
    return f"line {getattr(node, 'lineno', '?')}"


def require(condition, message, node=None):
    if not condition:
        raise PrattleError(
            f"{location(node)}: {message}" if node is not None else message
        )
