module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical homogeneous-coordinate map to standard projective complex points is bijective. -/
@[blueprint "standard_projective_complex_point_map_bijective"]
theorem standardProjectiveComplexPointMapBijective (n : ℕ) :
    Function.Bijective (standardProjectiveComplexPointMap n) := by
  let P := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
  let e := standardProjectiveComparison n
  have h1 : e.hom ≫ P.hom = Proj.projToSpec (Fin (n + 1)) ℂ :=
    IsPullback.isoPullback_hom_fst _
  have hProj : (standardProjectiveO1 n).1.hom = Proj.projToSpec (Fin (n + 1)) ℂ := by
    change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
    rw [Proj.toSpecCoeff_def]
    rfl
  have h : e.hom ≫ P.hom = (standardProjectiveO1 n).1.hom :=
    h1.trans hProj.symm
  let fromP : P ⟶ (standardProjectiveO1 n).1 :=
    Over.homMk e.inv (by rw [← h, Iso.inv_hom_id_assoc])
  let lines := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
  have hlines : Function.Bijective lines :=
    lines.bijective
  have hpmap : Function.Bijective (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
    ⟨projectivization_injective n, AlgebraicGeometry.ComplexProjectiveSpace.surjective_projectivizationToComplexPoint⟩
  have hfrom : Function.Bijective (AlgebraicGeometry.Point.map fromP) := by
    let eOver : P ≅ (standardProjectiveO1 n).1 :=
      Over.isoMk e.symm (by
        change e.inv ≫ (standardProjectiveO1 n).1.hom = P.hom
        rw [← h, Iso.inv_hom_id_assoc])
    have hmapEq : AlgebraicGeometry.Point.map fromP = AlgebraicGeometry.Point.map eOver.hom := rfl
    rw [hmapEq]
    exact ⟨fun x y hxy => by
      have h1 := congrArg (AlgebraicGeometry.Point.map eOver.inv) hxy
      simp only [← AlgebraicGeometry.Point.map_comp_apply, eOver.hom_inv_id, AlgebraicGeometry.Point.map_id] at h1
      exact h1, fun x => ⟨AlgebraicGeometry.Point.map eOver.inv x, by
      rw [← AlgebraicGeometry.Point.map_comp_apply, eOver.inv_hom_id, AlgebraicGeometry.Point.map_id]⟩⟩
  have hcomp : Function.Bijective (AlgebraicGeometry.Point.map fromP ∘ AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint ∘ lines) :=
    hfrom.comp (hpmap.comp hlines)
  change Function.Bijective (AlgebraicGeometry.Point.map fromP ∘ AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint ∘ (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n : TauCeti.ComplexProjectiveSpace n → Projectivization ℂ (AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n)))
  exact hcomp

end HodgeAtoms
