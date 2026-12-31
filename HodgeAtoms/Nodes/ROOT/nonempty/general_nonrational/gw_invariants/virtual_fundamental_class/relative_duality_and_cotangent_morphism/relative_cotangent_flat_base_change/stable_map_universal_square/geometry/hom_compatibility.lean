module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Hironaka.AnalyticSpace.KSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.ladder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.representing_space_lfp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.tests_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.stable_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Regrouping a composite around the image of a composite under a functor. -/
private theorem map_comp_regroup {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {x₀ x₁ w : D} {b₀ b₁ b₂ b₃ : C} (α : x₀ ⟶ x₁) (β : x₁ ⟶ F.obj b₀) (ζ : b₀ ⟶ b₁)
    (π : b₁ ⟶ b₂) (ι : b₂ ⟶ b₃) (κ : F.obj b₃ ⟶ w) :
    α ≫ β ≫ F.map (ζ ≫ π ≫ ι) ≫ κ = (α ≫ β ≫ F.map ζ) ≫ F.map π ≫ F.map ι ≫ κ := by
  simp only [F.map_comp, Category.assoc]

@[blueprint "stable_map_square_geometry_hom_compatibility"]
theorem stableMapSquare_geometry_homCompatibility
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
        ∀ (R : SpaceRep p t) (H : Over (yoneda.obj T)),
          (homRepresentation : tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target) →
          ∃ (j : R.space ⟶ H.left) (hj : j ≫ H.hom = R.toBase),
            (@IsOpenImmersion).presheaf j ∧
            let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
            let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
              Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫
                homRepresentation.hom
          ∀ (V : Over T) (x : stableMapFiber.obj (op V)),
            let f := yonedaEquiv x.left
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
  intro S M₀ B₀ C₀ q₀ pLarge M abs Mabs Babs Cabs p₀ mp hBG hBS hCG hCS B Cq iM iB iC p q
    bCurve ib ip iq hM hB hC T t idT baseFamily gSpace tCurve D tests d domains target R H
    homRepresentation
  let P := degreeStableMapProperty Y n β
  have hP : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y n β
  let Z : ∀ (V : Over T) (_ : tests.obj V ⟶ Over.mk R.toBase),
      CategoricalPullback (p.app ⟨op V.left⟩).toFunctor (t.app ⟨op V.left⟩).toFunctor :=
    fun V x => (R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩
  have hZ : ∀ (V : Over T) (x : tests.obj V ⟶ Over.mk R.toBase),
      ((schemeStack T).toSchPseudofunctor.map V.hom.op.toLoc).toFunctor.obj idT = (Z V x).snd :=
    fun V x => spaceRep_test_snd R V x
  choose k u e using fun (V : Over T) (x : tests.obj V ⟶ Over.mk R.toBase) =>
    exists_sliceLift iM hM (Z V x).fst
  have hk : ∀ (V : Over T) (x : tests.obj V ⟶ Over.mk R.toBase), V.hom ≫ gSpace = k V x :=
    fun V x => sliceLift_base_of_fibre iM iB hB p₀ p ip t idT V.hom (Z V x) (hZ V x) (k V x)
      (u V x) (e V x).some
  let τ : ∀ (V : Over T) (x : tests.obj V ⟶ Over.mk R.toBase),
      pullback (yoneda.map V.hom) d ⟶ yoneda.obj Y.scheme := fun V x =>
    liftCurveMap P p₀ mp iM iB p bCurve ib ip t idT V.hom (Z V x) (hZ V x) (k V x) (u V x)
      (e V x).some
  have hτ : ∀ (V : Over T) (x : tests.obj V ⟶ Over.mk R.toBase),
      τ V x ≫ target.hom = (domains.obj V).hom := by
    intro V x
    refine (liftCurveMap_comp_structure P p₀ mp iM iB p bCurve ib ip t idT V.hom (Z V x) (hZ V x)
      (k V x) (u V x) (e V x).some).trans ?_
    refine (congrArg (fun m => pullback.fst (yoneda.map V.hom) d ≫ yoneda.map m)
      (hk V x).symm).trans ?_
    refine (congrArg (pullback.fst (yoneda.map V.hom) d ≫ ·) (yoneda.map_comp _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ yoneda.map gSpace)
      pullback.condition).trans (Category.assoc _ _ _))
  let G : tests.op ⋙ yoneda.obj (Over.mk R.toBase) ⟶ domains.op ⋙ yoneda.obj target :=
    { app := fun V => TypeCat.ofHom fun x => Over.homMk (τ V.unop x) (hτ V.unop x)
      naturality := by
        intro V V' φ
        apply ConcreteCategory.hom_ext
        intro x
        apply Over.OverMorphism.ext
        obtain ⟨l⟩ := spaceRep_test_restrict R φ.unop x (tests.map φ.unop ≫ x) rfl
        exact liftCurveMap_restrict P p₀ mp iM iB p bCurve ib ip t idT φ.unop.left V.unop.hom
          V'.unop.hom (Over.w φ.unop) (Z _ x) (hZ _ x) (Z _ (tests.map φ.unop ≫ x)) (hZ _ _) l
          (k _ x) (k _ (tests.map φ.unop ≫ x)) (by
            rw [← hk, ← hk, ← Category.assoc, Over.w φ.unop])
          (sliceInclusion_full iM hM _) (u _ x) (e _ x).some (u _ _) (e _ _).some
          (domains.map φ.unop).left (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) }
  obtain ⟨j, hj⟩ := exists_over_hom_of_tests (Over.mk R.toBase) H (G ≫ homRepresentation.inv)
  have hread : ∀ (V : Over T) (x : tests.obj V ⟶ Over.mk R.toBase),
      homRepresentation.hom.app (op V) (x ≫ j) = G.app (op V) x := by
    intro V x
    have h2 : x ≫ j = homRepresentation.inv.app (op V) (G.app (op V) x) := hj V x
    exact (congrArg (homRepresentation.hom.app (op V)) h2).trans
      (Iso.inv_hom_id_apply (homRepresentation.app (op V)) (G.app (op V) x))
  have hOpen : (@IsOpenImmersion).presheaf j.left := by
    obtain ⟨H', hH', hHf', ⟨i'⟩⟩ := stableMapSquare_homSpace_lfp Y n T gSpace D
    obtain ⟨iH⟩ := nonempty_iso_of_tests (homRepresentation ≪≫ i'.symm)
    have hH : IsAlgebraicSpace H.left := hH'.of_iso ((Over.forget _).mapIso iH.symm)
    have hHf : HoldsViaSome @LocallyOfFinitePresentation H.hom :=
      holdsViaSome_of_iso_over ((Over.forget _).mapIso iH.symm) (Over.w iH.inv) hHf'
    obtain ⟨hMG, hMS, hft⟩ := degreeStableMaps_isLocallyOfFiniteType Y n β
    have hRf := spaceRep_lfp_of_prestableCurveStack hMG hMS hft hBG hBS iM hM iB hB p₀ p ip t R
    refine openImmersion_of_point_comparison iB hB bCurve ib P p₀ mp iM hM p ip t R H
      (fun V v => (homRepresentation.hom.app (op V) v).left) ?_ j ?_ hH
      (fun W => sliceExtension_isGroupoid (fun U => hBG _) W)
      (fun g _ ξ h => degreeStableMapProperty_of_surjective Y n β g ξ h)
      (degreeStableMapProperty_closedUnderIso Y n β) ?_ ?_ hHf hRf
    · intro V v v' h
      have h1 : homRepresentation.hom.app (op V) v = homRepresentation.hom.app (op V) v' :=
        Over.OverMorphism.ext h
      exact ((Iso.hom_inv_id_apply (homRepresentation.app (op V)) v).symm.trans
        (congrArg (homRepresentation.inv.app (op V)) h1)).trans
          (Iso.hom_inv_id_apply (homRepresentation.app (op V)) v')
    · intro V x k' u' e'
      obtain rfl : k' = k V x := (sliceLift_base_of_fibre iM iB hB p₀ p ip t idT V.hom (Z V x)
        (hZ V x) k' u' e').symm.trans (hk V x)
      have := sliceInclusion_full iM hM (k V x)
      refine (congrArg (fun m => m.left) (hread V x)).trans ?_
      exact (liftCurveMap_eq_of_lift P p₀ mp iM iB p bCurve ib ip t idT V.hom (Z V x) (hZ V x)
        (k V x) (u V x) u' (e V x).some e').symm
    · intro V v
      refine (Over.w (homRepresentation.hom.app (op V) v)).trans ?_
      refine Eq.trans ?_ (congrArg (pullback.fst (yoneda.map V.hom) d ≫ ·)
        (yoneda.map_comp V.hom gSpace).symm)
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ yoneda.map gSpace)
        pullback.condition).trans (Category.assoc _ _ _))).symm
    · intro V V' φ v
      refine ⟨(domains.map φ).left, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
      exact congrArg (fun m => m.left)
        (ConcreteCategory.congr_hom (homRepresentation.hom.naturality φ.op) v)
  refine ⟨j.left, Over.w j, hOpen, ?_⟩
  intro stableMapFiber inclusion V x f a z mapToHom v
  refine ⟨k V x, u V x, (e V x).some, hZ V x, ?_⟩
  intro s' F forgotten toModel toScheme
  have h1 : mapToHom = G.app (op V) x := by
    have h2 : x ≫ j = homRepresentation.inv.app (op V) (G.app (op V) x) := hj V x
    change homRepresentation.hom.app (op V) (x ≫ Over.homMk j.left (Over.w j)) = _
    have h3 : (Over.homMk j.left (Over.w j) : Over.mk R.toBase ⟶ H) = j :=
      Over.OverMorphism.ext rfl
    rw [h3, h2]
    exact Iso.inv_hom_id_apply (homRepresentation.app (op V)) (G.app (op V) x)
  have h4 : toModel = fibreCurveComparison p bCurve t V.hom idT z (hZ V x) ≫
      (bCurve.app a).toFunctor.map ((p.app a).toFunctor.map (e V x).some.inv) ≫
        liftCurveComparison p₀ iM iB p bCurve ib ip (s := s') (u V x) := by
    rw [fibreCurveComparison_def, liftCurveComparison_def]
    exact map_comp_regroup (bCurve.app a).toFunctor _ _ _ _ _ _
  rw [h1]
  change τ V x = _
  refine (liftCurveMap_def P p₀ mp iM iB p bCurve ib ip t idT V.hom z (hZ V x) (k V x) (u V x)
    (e V x).some).trans ((testCurveMap_def P p₀ mp _ (s := s') V.hom (u V x) _).trans ?_)
  rw [← h4]
  exact congrArg (fun m => (pullbackSymmetry (yoneda.map V.hom) d).hom ≫
    (MarkedCurveSections.familyHom toModel).left.hom ≫ m) (smallCurveMap_def P p₀ mp (u V x))

end HodgeAtoms.Stack
