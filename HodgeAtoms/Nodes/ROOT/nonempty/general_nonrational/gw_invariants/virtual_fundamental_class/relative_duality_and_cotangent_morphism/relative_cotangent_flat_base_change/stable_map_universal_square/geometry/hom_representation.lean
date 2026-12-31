module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.morphism_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

@[blueprint "stable_map_square_geometry_hom_representation"]
theorem stableMapSquare_geometry_homRepresentation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let B₀ := prestableCurveStack n S
    let C₀ := (universalPrestableCurve.{0} n).over S
    let q₀ := (universalPrestableCurve.{0} n).projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let M := (stableMapDMRealization Y n β).X
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge)
      (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
      let B := (StackOver.ofSlice B₀ hBG hBS).X
      let C' := (StackOver.ofSlice C₀ hCG hCS).X
      ∀ (iM : M₀ ⟶ abs.comp Mabs)
        (iB : B₀ ⟶ abs.comp Babs)
        (iC : C₀ ⟶ abs.comp Cabs)
        (p : Mabs ⟶ Babs)
        (q : Cabs ⟶ Babs)
        (bCurve : Babs ⟶ markedCurveStack n)
        (ib : iB ≫ abs.whiskerLeft bCurve ≅ 𝟙 B₀)
        (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
        (_iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
        IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
        IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
        IsSliceInclusion.{1, 0, 0, 1} C₀ iC →
      (∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ Babs),
        let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
        let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
        let g := SliceExtension.g baseFamily
        let tCurve := t ≫ bCurve
        let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
        let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
        let d := D.space.hom.hom
        let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
        let target := Over.mk (yoneda.map Y.structureMap)
        ∃ (R : SpaceRep p t) (H : Over (yoneda.obj T)) (j : R.space ⟶ H.left),
          IsAlgebraicSpace H.left ∧ (@IsOpenImmersion).presheaf j ∧
          ∃ (hj : j ≫ H.hom = R.toBase),
            Nonempty (tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target)) := by
  classical
  dsimp only
  intro p₀ mp hBG hBS hCG hCS
  intro iM iB iC p q bCurve ib ip iq
  intro hM hB hC
  intro T t
  have hProps := stableMapSquare_geometry_morphismProperties
    Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip iq hM hB hC
  rcases hProps with ⟨_, hRep, _⟩
  obtain ⟨R, _hR⟩ := hRep.2.2 T t
  let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
  let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
  let g := SliceExtension.g baseFamily
  let tCurve := t ≫ bCurve
  let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
  obtain ⟨H, hHAlg, hHom⟩ := stableMapSquare_geometry_homSpace Y n T g D
  obtain ⟨j, hj, hOpen, _⟩ := stableMapSquare_geometry_homCompatibility
    Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip iq hM hB hC T t R H
      (Classical.choice hHom)
  exact ⟨R, H, j, hHAlg, hOpen, hj, hHom⟩

end HodgeAtoms.Stack
