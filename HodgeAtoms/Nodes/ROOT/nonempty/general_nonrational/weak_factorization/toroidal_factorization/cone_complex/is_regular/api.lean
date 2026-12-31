module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular

/-!
# API for the regularity laws of cone complex data

Finite-ray and unfolding equations for regular cone complexes.
-/

public section

namespace HodgeAtoms

universe u

/-- Regular cone complex data has finitely many rays. -/
theorem PreConeComplex.IsRegular.finite_ray {K : PreConeComplex.{u}} (hK : K.IsRegular) :
    Finite K.Ray := hK.2.1

/-- The finiteness and face laws of a regular cone complex, spelled out. -/
theorem PreConeComplex.isRegular_iff {K : PreConeComplex.{u}} :
    K.IsRegular ↔
      Finite K.Cell ∧ Finite K.Ray ∧
      (∀ c, K.faceLE c c) ∧
      (∀ c d e, K.faceLE c d → K.faceLE d e → K.faceLE c e) ∧
      (∀ c d, K.faceLE c d → K.faceLE d c → c = d) ∧
      (∀ c d, K.faceLE d c → K.rays d ⊆ K.rays c) ∧
      (∀ c, ∀ S ⊆ K.rays c, ∃! d, K.faceLE d c ∧ K.rays d = S) ∧
      (∀ r, ∃! c, K.rays c = {r}) := by rfl

end HodgeAtoms
