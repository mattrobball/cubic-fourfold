module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_projectivization_chart

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical homogeneous-coordinate map to standard projective complex points is holomorphic. -/
@[blueprint "standard_projective_complex_point_map_holomorphic"]
theorem standardProjectiveComplexPointMapHolomorphic (n : ℕ)
    [SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom] :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (standardProjectiveComplexPointMap n) := by
  let P := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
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
  have hP : SmoothOfRelativeDimension n P.hom := by
    have he : e.inv ≫ (standardProjectiveO1 n).1.hom = P.hom := Over.w fromP
    have hc : SmoothOfRelativeDimension (0 + n)
        (e.inv ≫ (standardProjectiveO1 n).1.hom) := by
      infer_instance
    simpa [he] using hc
  letI : SmoothOfRelativeDimension n P.hom := hP
  have hScheme := HodgeAtoms.complexPoint_map_contMDiff P (standardProjectiveO1 n).1
    fromP n n
  have hProj : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun x : TauCeti.ComplexProjectiveSpace n ↦
        AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n x)) := by
    have hopen : ∀ i : Fin (n + 1),
        IsOpen (TauCeti.ComplexProjectiveSpace.affineOpen i) := by
      intro i
      exact TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i
    have hcover : (⋃ i : Fin (n + 1), TauCeti.ComplexProjectiveSpace.affineOpen i) =
        Set.univ := by
      ext x
      constructor
      · intro _
        exact Set.mem_univ x
      · intro _
        rcases TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen x with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
    rw [← contMDiffOn_univ, ← hcover]
    refine (contMDiffOn_iUnion_iff_of_isOpen hopen).2 ?_
    intro i
    let chartMap : (Fin n → ℂ) → ComplexPoint P := fun z ↦
      AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
          (TauCeti.ComplexProjectiveSpace.affineParam i z))
    have hchart : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω chartMap := by
      simpa [chartMap] using
        HodgeAtoms.standardProjectiveComplexPointMapProjectivizationChartHolomorphic n i
    have hcomp : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (chartMap ∘ TauCeti.ComplexProjectiveSpace.affineChart i)
        (TauCeti.ComplexProjectiveSpace.affineOpen i) :=
      hchart.comp_contMDiffOn
        (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart i ω)
    refine hcomp.congr ?_
    intro x hx
    change
      AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n x) =
        AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
            (TauCeti.ComplexProjectiveSpace.affineParam i
              (TauCeti.ComplexProjectiveSpace.affineChart i x)))
    have hleft : TauCeti.ComplexProjectiveSpace.affineParam i
        (TauCeti.ComplexProjectiveSpace.affineChart i x) = x := by
      rw [← TauCeti.ComplexProjectiveSpace.affineChart_symm_apply]
      exact (TauCeti.ComplexProjectiveSpace.affineChart i).left_inv
        (by simpa only [TauCeti.ComplexProjectiveSpace.affineChart_source] using hx)
    exact congrArg
      (fun p : TauCeti.ComplexProjectiveSpace n ↦
        AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p)) hleft.symm
  change ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
    (fun x ↦ Point.map fromP
      (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n x)))
  exact hScheme.comp hProj

end HodgeAtoms
