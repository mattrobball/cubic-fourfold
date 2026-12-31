module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.morphism_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Hironaka.AnalyticSpace.KSpace

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- For any slice-level data of the stable-map comparison square (slice inclusions and
extensions of the forgetful map and of the universal projection with their comparison cells),
the stable-map stack is Deligne–Mumford, the prestable-curve stack and its universal curve are
algebraic, the extended forgetful map is faithful on fibres and representable, the extended
universal projection is flat and representable, and over each test family the forgetful map
is represented by an open subspace of the relative Hom-space of the curve, compatibly with the
transported maps. -/
@[blueprint "stable_map_square_geometry"]
theorem stableMapSquare_geometry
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
      IsDeligneMumford M ∧ IsAlgebraicStack B ∧ IsAlgebraicStack C' ∧
      (∀ T : Scheme.{0}, (p.app ⟨op T⟩).toFunctor.Faithful) ∧
      IsRepresentableWith (fun _ _ _ => True) p ∧
      IsRepresentableWith (HoldsViaSome @Flat) q ∧
      (∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ Babs),
        let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
        let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
        let g := SliceExtension.g baseFamily
        let tCurve := t ≫ bCurve
        let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
        let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
        let d := D.space.hom.hom
        -- A test V over T is sent to V ×_T D over Spec ℂ in presheaves.
        let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
        let target := Over.mk (yoneda.map Y.structureMap)
        ∃ (R : SpaceRep p t) (H : Over (yoneda.obj T)) (j : R.space ⟶ H.left),
          IsAlgebraicSpace H.left ∧ (@IsOpenImmersion).presheaf j ∧
          ∃ (hj : j ≫ H.hom = R.toBase)
            (homRepresentation : tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target),
            let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
            let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
              Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫
                homRepresentation.hom
            ∀ (V : Over T) (x : stableMapFiber.obj (op V)),
              let f := x.left.app (op V.left) (𝟙 V.left)
              let a := (⟨op V.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
              let z := (R.equiv (op V.left)).obj ⟨⟨f⟩⟩
              let mapToHom := inclusion.app (op V) x
              let v := V.hom.op.toLoc
              ∃ (k : V.left ⟶ S)
                (u : M₀.obj ⟨op (Over.mk k)⟩)
                (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
                (h : ((schemeStack T).toSchPseudofunctor.map v).toFunctor.obj idT = z.snd),
                let s := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
                let F := u.obj.of.obj
                let forgotten := (p₀.app s).toFunctor.obj u
                let toModel :=
                  (tCurve.naturality v).inv.toNatTrans.app idT ≫
                    (tCurve.app a).toFunctor.map (eqToHom h) ≫
                    (bCurve.app a).toFunctor.map
                      (z.iso.inv ≫ (p.app a).toFunctor.map e.inv ≫
                        (ip.hom.as.app s).toNatTrans.app u) ≫
                    (ib.hom.as.app s).toNatTrans.app forgotten
                let toScheme := ((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom
                mapToHom.left = (pullbackSymmetry (yoneda.map V.hom) d).hom ≫
                  (MarkedCurveSections.familyHom toModel).left.hom ≫ toScheme.1.left.hom ≫
                  yoneda.map (F.map ≫ pullback.fst Y.structureMap k)) := by
  dsimp only
  intro p₀ mp hBG hBS hCG hCS
  intro iM iB iC p q bCurve ib ip iq
  intro hM hB hC
  have hStack := stableMapSquare_geometry_stackProperties Y n β p₀ mp hBG hBS hCG hCS
    iM iB iC p q bCurve ib ip iq hM hB hC
  have hMaps := stableMapSquare_geometry_morphismProperties Y n β p₀ mp hBG hBS hCG hCS
    iM iB iC p q bCurve ib ip iq hM hB hC
  have hRep := stableMapSquare_geometry_homRepresentation Y n β p₀ mp hBG hBS hCG hCS
    iM iB iC p q bCurve ib ip iq hM hB hC
  refine ⟨hStack.1, hStack.2.1, hStack.2.2, hMaps.1, hMaps.2.1, hMaps.2.2, ?_⟩
  intro T t
  obtain ⟨R, H, _jRep, hSpace, _hOpenRep, hRepData⟩ := hRep T t
  obtain ⟨_hjRep, hHom⟩ := hRepData
  let homRepresentation := Classical.choice hHom
  obtain ⟨j, hj, hOpen, hCompat⟩ :=
    stableMapSquare_geometry_homCompatibility Y n β p₀ mp hBG hBS hCG hCS
      iM iB iC p q bCurve ib ip iq hM hB hC T t R H homRepresentation
  refine ⟨R, H, j, hSpace, hOpen, hj, homRepresentation, ?_⟩
  exact hCompat

end HodgeAtoms.Stack
