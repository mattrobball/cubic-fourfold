module

public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import Hironaka.Algebra.Proj.BaseChange
import all HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1

public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The structure map of standard projective space agrees with the native polynomial Proj
projection to the coefficient field. -/
theorem standardProjectiveO1_hom_eq_projToSpec (n : ℕ) :
    (standardProjectiveO1 n).1.hom = Proj.projToSpec (Fin (n + 1)) ℂ := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let : GradedRing A := MvPolynomial.gradedAlgebra
  change Proj.toSpecCoeff A = Proj.projToSpec (Fin (n + 1)) ℂ
  apply Scheme.hom_ext_of_forall
  intro x
  have hCover := Proj.iSup_basicOpen_eq_top A MvPolynomial.X
    (Proj.irrelevant_le_span_range_X (Fin (n + 1)) ℂ)
  have hx : x ∈ ⨆ i, Proj.basicOpen A (MvPolynomial.X i) := hCover.symm ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let f := MvPolynomial.X (R := ℂ) i
  have hf : f ∈ A 1 := MvPolynomial.isHomogeneous_X ℂ i
  refine ⟨Proj.basicOpen A f, hi, ?_⟩
  apply (cancel_epi (Proj.basicOpenIsoSpec A f hf Nat.one_pos).inv).mp
  rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.basicOpenIsoSpec_inv_ι_assoc]
  exact (Proj.awayι_toSpecCoeff A hf Nat.one_pos).trans
    (Proj.awayι_projToSpec (Fin (n + 1)) ℂ f hf).symm

/-- The underlying module of the standard degree-one twist is the degree-one twisting sheaf
on polynomial `Proj`. -/
theorem standardProjectiveO1_snd_obj (n : ℕ) :
    (standardProjectiveO1 n).2.obj =
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) 1 := by
  rfl
