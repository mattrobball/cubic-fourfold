module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.signed_coordinate_contraction.api

public section

namespace HodgeAtoms

/-- A signed coordinate contraction of two single-supported vectors: for a twist `twist`
and a kernel `kernel`, contracting `Pi.single i a` against `Pi.single l h` in a coordinate
`k` is `a * twist i h * kernel i l k`. -/
theorem signedCoordinateContraction_single {S J K : Type*} [Ring S] [Fintype J] [DecidableEq J]
    (twist : J → S →+ S) (kernel : J → J → K → S) (i l : J) (a h : S) (k : K) :
    signedCoordinateContraction twist kernel (Pi.single i a) (Pi.single l h) k =
      a * twist i h * kernel i l k := by
  simp only [signedCoordinateContraction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hl
      simp at hl
  · intro j _ hj
    simp [hj]
  · intro hi
    simp at hi

end HodgeAtoms
