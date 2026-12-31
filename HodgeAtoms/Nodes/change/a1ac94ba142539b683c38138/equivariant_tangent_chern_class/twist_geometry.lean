module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_linearized
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.linearization
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_projective
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_relative
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.nonzero_sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- The associated bundle over a smooth projective base is smooth and projective.
Descend an ample linearized sheaf and check relative ampleness on local sections. -/
theorem associatedBundle_projective {U B : Over S} [ModObj (T).X U] {π : U ⟶ B}
    [hπ : IsFppfGTorsor (G := (T).X) π] [Smooth π.left] [Smooth U.hom]
    [AlgebraicGeometry.IsIntegral U.left] [Smooth B.hom] [IsProjective B.hom]
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    {V : Over B.left} {q : U ⊗ Y.over ⟶ (Over.map B.hom).obj V}
    (h : IsAlgebraicAssociatedBundle γ[(T).X, U] γ[(T).X, Y.over] π V q)
    {I : Type} (O : I → B.left.Opens) (hO : (⨆ i, O i) = ⊤)
    (s : ∀ i, (O i).toScheme ⟶ U.left) (hs : ∀ i, s i ≫ π.left = (O i).ι) :
    Smooth q.left ∧ Smooth V.hom ∧ AlgebraicGeometry.IsIntegral V.left ∧
      IsProjective (V.hom ≫ B.hom) := by
  have hb : IsPullback q.left (fst U Y.over).left V.hom π.left :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h).1.map (Over.forget _)
  have hp := (isPullback_overTensor U Y.over).flip
  have hq : Smooth q.left := MorphismProperty.of_isPullback hb.flip ‹Smooth π.left›
  have hsur : Surjective q.left := MorphismProperty.of_isPullback hb.flip hπ.isSurjective
  have hf : Smooth (fst U Y.over).left := MorphismProperty.of_isPullback hp Y.smooth
  have hv : Smooth V.hom := morphismProperty_of_local_sections O hO s hs hb @Smooth hf
  have hy : IsProper Y.over.hom := by have := Y.projective; infer_instance
  have hproper : IsProper V.hom := morphismProperty_of_local_sections O hO s hs hb
    @IsProper (MorphismProperty.of_isPullback hp hy)
  refine ⟨hq, hv, ?_, ?_⟩
  · have hred := isReduced_of_smooth (V.hom ≫ B.hom)
    have hI := Stacks.AlgebraicGeometry.IsIntegral.pullback_of_isAlgClosed ℂ U.hom Y.over.hom
    let g := hp.flip.isoPullback.inv ≫ q.left
    have hg : Surjective g := by unfold g; infer_instance
    have hirr : IrreducibleSpace V.left := Function.Surjective.irreducibleSpace g.continuous hg.surj
    exact isIntegral_of_irreducibleSpace_of_isReduced V.left
  · have hU := LocallyOfFiniteType.isLocallyNoetherian U.hom
    have hX := LocallyOfFiniteType.isLocallyNoetherian (fst U Y.over).left
    have hY := LocallyOfFiniteType.isLocallyNoetherian Y.over.hom
    obtain ⟨L, hL, ⟨lin⟩⟩ := SeidelVarietyHelpers.exists_ample_coherentLinearization Y
    obtain ⟨M, ⟨e⟩⟩ := associatedBundle_descend_invertible h L lin
    have he : LineBundleClass.pullback q.left (LineBundleClass.mk M) =
        LineBundleClass.pullback (snd U Y.over).left (LineBundleClass.mk L) := by
      rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
      exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩
    have ha : (LineBundleClass.mk L).IsRelativelyAmple Y.over.hom :=
      (LineBundleClass.isRelativelyAmple_iff_isAmple _ _).mpr hL
    have hM : (LineBundleClass.mk M).IsRelativelyAmple V.hom := by
      apply isRelativelyAmple_of_local_sections O hO s hs hb
      rw [he]
      exact LineBundleClass.IsRelativelyAmple.of_isPullback hp ha
    letI : B.left.Over S := ⟨B.hom⟩
    letI : V.left.Over S := ⟨V.hom ≫ B.hom⟩
    have : V.hom.IsOver S := ⟨rfl⟩
    have : B.left.IsProjectiveOver ℂ := isProjectiveOver_complex B.left ‹IsProjective B.hom›
    have : V.left.IsProjectiveOver ℂ := Scheme.IsProjectiveOver.of_isRelativelyAmple ℂ V.hom hM
    exact isProjective_of_projectiveOver ℂ V.left

end HodgeAtoms
