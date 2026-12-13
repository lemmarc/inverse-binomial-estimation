module

public import Mathlib.Tactic.Ring

set_option warningAsError true

namespace Lemmarc

/-- Sophie Germain's identity, used to smoke-test Mathlib's ring tactic. -/
public theorem fourthPowerFactorization {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * b ^ 4 = (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) := by
  ring

end Lemmarc
