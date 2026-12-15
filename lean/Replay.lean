import SharpBridge
import Statements.SharpMordellConjectureProved

/-- Tests linkage to the genuine proof. This alone proves no new gap theorem. -/
theorem PowerGap.checked_heights :
    SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds :=
  PowerGap.extract_heights w256726.w765667

#print axioms PowerGap.checked_heights
