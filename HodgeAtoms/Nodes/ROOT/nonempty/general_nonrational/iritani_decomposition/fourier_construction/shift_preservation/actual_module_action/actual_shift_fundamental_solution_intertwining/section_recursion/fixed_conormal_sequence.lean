module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.affine_exactness_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation
import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
/-- For a smooth closed subscheme in a smooth complex scheme, the conormal
sequence is short exact and any ambient endomorphism fixing the subscheme
acts trivially on the quotient. -/
theorem conormalSequence_fixedQuotient
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [Smooth pY] [Smooth pW]
    [QuasiCompact pY] [LocallyOfFiniteType pY]
    [QuasiCompact pW] [LocallyOfFiniteType pW]
    [IsClosedImmersion i] :
    let f := conormalToPullbackDifferentialsMap W Y pY i
    let g := (letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩;
      letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩;
      letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
      TauCeti.AlgebraicGeometry.cotangentMap ℂ i)
    ∃ hzero : f ≫ g = 0,
      (ShortComplex.mk f g hzero).ShortExact ∧
      ∀ (a : Y ⟶ Y) (ha : a ≫ pY = pY) (ca : i ≫ a = i),
      letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
      letI : a.IsOver (Spec (CommRingCat.of ℂ)) := ⟨ha⟩
      let Ω := Y.relativeDifferentials ℂ
      let Φ := (Scheme.Modules.pullbackCongr ca.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i a).inv.app Ω ≫
        (Scheme.Modules.pullback i).map (TauCeti.AlgebraicGeometry.cotangentMap ℂ a)
      Φ ≫ g = g := by
  classical
  intro f g
  haveI : (letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩; W.relativeDifferentials ℂ).IsQuasicoherent :=
    kahler_differentials_quasicoherent W pW
  haveI : (letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩; Y.relativeDifferentials ℂ).IsQuasicoherent :=
    kahler_differentials_quasicoherent Y pY
  haveI : i.conormal.obj.IsQuasicoherent :=
    i.conormal.property
  haveI : ((Scheme.Modules.pullback i).obj
    (letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩; Y.relativeDifferentials ℂ)).IsQuasicoherent :=
    inferInstance
  let J := Y.affineOpens
  let U : J → W.Opens := fun j => i ⁻¹ᵁ (j : Y.Opens)
  have hcover : ⨆ j, U j = ⊤ := by
    apply eq_top_iff.mpr
    intro w _
    have hw : i w ∈ (⊤ : Y.Opens) := trivial
    rw [show (⊤ : Y.Opens) = ⨆ j : Y.affineOpens, (j : Y.Opens) from
      (AlgebraicGeometry.iSup_affineOpens_eq_top Y).symm] at hw
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩
  have haffine : ∀ j, IsAffineOpen (U j) := fun j => j.2.preimage i
  have hsections : ∀ j,
      Function.Injective (f.app (U j)) ∧
      Function.Exact (f.app (U j)) (g.app (U j)) ∧
      Function.Surjective (g.app (U j)) := by
    intro j
    exact HodgeAtoms.conormal_sequence_chart_exactness W Y pY pW i hcomp j
  obtain ⟨hzero, hexact⟩ := HodgeAtoms.affine_exactness_gluing U hcover haffine
    i.conormal.obj ((Scheme.Modules.pullback i).obj
      (letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩; Y.relativeDifferentials ℂ))
    (letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩; W.relativeDifferentials ℂ)
    (f := f) (g := g) hsections
  refine ⟨hzero, hexact, ?_⟩
  intro a ha ca
  letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩
  letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
  letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩
  letI : a.IsOver (Spec (CommRingCat.of ℂ)) := ⟨ha⟩
  have h := TauCeti.AlgebraicGeometry.cotangentMap_congr ℂ ca.symm
  rw [TauCeti.AlgebraicGeometry.cotangentMap_comp] at h
  dsimp only
  simp only [Category.assoc]
  exact h

end HodgeAtoms
