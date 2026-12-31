module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_atlas_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_coherent_insertion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_square_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_absolute_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_canonical_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_chart_flatten
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_chart_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_contraction_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_etale_family_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_relative_atlas_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_represented_atlas_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_stable_range_contraction.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
open Limits Bicategory TauCeti.Stack.twoFiberProduct MarkedCurveSections
attribute [local irreducible] sliceExtension actualStabilizationStableRange

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The unit for the contraction of the pulled-back universal curves is invertible
on shifts of vector bundles, as tested on a common stable-map atlas. -/
theorem forgettingContractionAtlasUnit
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let abs := (Over.forget S).op.toPseudofunctor
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let M := (stableMapDMRealization Y (n+1) β).X
    let st := (actualStabilizationStableRange Y n β hStable).2.val
    let F := (universalPrestableCurve.{0} (n+1)).over S
    let G := (universalPrestableCurve.{0} n).over S
    let B := prestableCurveStack n S
    let B' := prestableCurveStack (n+1) S
    let c := (universalPrestableCurve.{0} n).projectionOver S
    let c' := (universalPrestableCurve.{0} (n+1)).projectionOver S
    ∀ (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨T⟩))
      (hBS : B.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨T⟩))
      (hCS : G.IsStack (Scheme.fppfTopology.over S))
      (hBG' : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B'.obj ⟨T⟩))
      (hBS' : B'.IsStack (Scheme.fppfTopology.over S))
      (hCG' : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hCS' : F.IsStack (Scheme.fppfTopology.over S)),
    let X := (StackOver.ofSlice G hCG hCS).X
    let X' := (StackOver.ofSlice F hCG' hCS').X
    let Z := (StackOver.ofSlice B hBG hBS).X
    let Z' := (StackOver.ofSlice B' hBG' hBS').X
    ∀ (q : StackInGroupoids.Hom X Z) (q' : StackInGroupoids.Hom X' Z')
      (i : StackInGroupoids.Hom X Z') (d : StackInGroupoids.Hom M X)
      (a : G ⟶ B')
      (iM : N ⟶ abs.comp (sliceExtension N))
      (iC : G ⟶ abs.comp (sliceExtension G)) (iC' : F ⟶ abs.comp (sliceExtension F))
      (iB : B ⟶ abs.comp (sliceExtension B)) (iB' : B' ⟶ abs.comp (sliceExtension B'))
      (b : sliceExtension B ⟶ markedCurveStack n)
      (_ib : iB ≫ abs.whiskerLeft b ≅ 𝟙 B)
      (b' : sliceExtension B' ⟶ markedCurveStack (n+1))
      (_ib' : iB' ≫ abs.whiskerLeft b' ≅ 𝟙 B')
      (iq : iC ≫ abs.whiskerLeft q ≅ c ≫ iB)
      (iq' : iC' ≫ abs.whiskerLeft q' ≅ c' ≫ iB')
      (ai : iC ≫ abs.whiskerLeft i ≅ a ≫ iB'),
    IsSliceInclusion.{1,0,0,1} N iM → IsSliceInclusion.{1,0,0,1} G iC →
    IsSliceInclusion.{1,0,0,1} F iC' → IsSliceInclusion.{1,0,0,1} B iB →
    IsSliceInclusion.{1,0,0,1} B' iB' → IsDeligneMumford M →
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) q →
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) q' →
    ∀ contract : ∀ (T : Over S) (x : G.obj ⟨op T⟩),
        (familyOf ((a.app ⟨op T⟩).toFunctor.obj x)).space ⟶ (familyOf x.obj).space,
      (∀ (T U : Over S) (f : U ⟶ T) (x : G.obj ⟨op T⟩),
        let z := (G.map f.op.toLoc).toFunctor.obj x
        let l := (a.naturality f.op.toLoc).inv.toNatTrans.app x
        (familyHom l).left.hom ≫ (contract U z).left.hom ≫
            pullback.fst (familyOf x.obj).space.hom.hom (yoneda.map f.left) =
          pullback.fst (familyOf ((a.app ⟨op T⟩).toFunctor.obj x)).space.hom.hom (yoneda.map f.left) ≫
            (contract T x).left.hom) →
    ∀ (θ : st.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} st.1)
      (p : N ⟶ B')
      (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies (n+1) S ≅
        degreeForgetfulMorphism Y (n+1) β),
      (∀ T (η : N.obj ⟨op T⟩),
        let y := (st.2.2.1.app ⟨op T⟩).toFunctor.obj η
        let l := ((θ.hom.as.app ⟨op T⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
        let m := ((mp.hom.as.app ⟨op T⟩).toNatTrans.app η).hom.iso.hom.1.left.hom
        Nonempty ((d.app ⟨op T.left⟩).toFunctor.obj ((iM.app ⟨op T⟩).toFunctor.obj η) ≅
          (iC.app ⟨op T⟩).toFunctor.obj y.snd) ∧
        ∃ e : (p.app ⟨op T⟩).toFunctor.obj η ≅ (a.app ⟨op T⟩).toFunctor.obj y.snd,
          (familyHom e.hom).left.hom ≫ (contract T y.snd).left.hom ≫
            y.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l = m ≫ yoneda.map (st.2.2.2 T η)) →
    ∀ (R : TauCeti.Stack.twoFiberProduct q' i ⟶ TauCeti.Stack.twoFiberProduct q q)
      (π : R ≫ fst q q ≅ snd q' i),
      (∀ (T : Over S) (o : G.obj ⟨op T⟩),
        let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let t := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        ∀ (z : (TauCeti.Stack.twoFiberProduct q' i).obj t) (b₀ : z.snd ≅ (iC.app s).toFunctor.obj o),
        let w := (R.app t).toFunctor.obj z
        ∃ (u : F.obj s) (ε : u.obj ≅ (a.app s).toFunctor.obj o)
          (l : z.fst ≅ (iC'.app s).toFunctor.obj u),
          (q'.app t).toFunctor.map l.hom ≫ (iq'.hom.as.app s).toNatTrans.app u ≫
            (iB'.app s).toFunctor.map ε.hom =
            z.iso.hom ≫ (i.app t).toFunctor.map b₀.hom ≫ (ai.hom.as.app s).toNatTrans.app o ∧
          ∃ (A : (TauCeti.Stack.twoFiberProduct c c).obj s) (ho : A.fst = o)
            (k : w.snd ≅ (iC.app s).toFunctor.obj A.snd),
            A.snd.obj = o.obj ∧ HEq A.iso (Iso.refl o.obj) ∧
            HEq A.snd.val.section_
              (((sections (n+1) T.left).map ε.hom u.val).section_ ≫ (contract T o).left) ∧
            (q.app t).toFunctor.map ((π.hom.as.app t).toNatTrans.app z ≫
              b₀.hom ≫ eqToHom (congrArg (iC.app s).toFunctor.obj ho.symm)) ≫
              (iq.hom.as.app s).toNatTrans.app A.fst ≫ (iB.app s).toFunctor.map A.iso.hom =
              w.iso.hom ≫ (q.app t).toFunctor.map k.hom ≫ (iq.hom.as.app s).toNatTrans.app A.snd) →
    let R' := TauCeti.Stack.twoFiberProduct.swap i q' ≫ R
    let cellR := (α_ (TauCeti.Stack.twoFiberProduct.swap i q') R (fst q q)) ≪≫
      whiskerLeftIso _ π ≪≫ swapCompSnd i q'
    let V₀ := twoFibreProductStack d (show StackInGroupoids.Hom (twoFibreProductStack q q) X from fst q q)
    let V₁ := twoFibreProductStack d (show StackInGroupoids.Hom (twoFibreProductStack i q') X from fst i q')
    let l₁ := snd d (fst i q')
    let θR := TauCeti.Stack.twoFiberProduct.iso d (fst i q') ≪≫
      (whiskerLeftIso l₁ cellR).symm ≪≫ (α_ l₁ R' (fst q q)).symm
    let ρ : StackInGroupoids.Hom V₁ V₀ :=
      twoFibreProductLift d (fst q q) (fst d (fst i q')) (l₁ ≫ R') θR
    ∀ (hV₀ : IsDeligneMumford V₀) (hV₁ : IsDeligneMumford V₁)
      (W : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing V₀.toSchPseudofunctor)))
      (_hW : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing V₀.toSchPseudofunctor)) W)
      (j : ℤ),
      IsIso ((derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism ρ hV₀ hV₁)).derivedAdj.unit.app
          ((DerivedCategory.singleFunctor _ j).obj W)) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro S abs N M st F G B B' c c' hBG hBS hCG hCS hBG' hBS' hCG' hCS' X X' Z Z'
    q q' i d a iM iC iC' iB iB' b ib b' ib' iq iq' ai hiM hiC hiC' hiB hiB' hM hq hq'
    contract hp θ p mp hfamily R π action R' cellR V₀ V₁ l₁ θR ρ hV₀ hV₁ W hW j
  let t₀ : StackInGroupoids.Hom V₀ M := fst d (fst q q)
  let t₁ : StackInGroupoids.Hom V₁ M := fst d (fst i q')
  have hr₀ := twoFiberProductFst_isRepresentableWith_gen q q X.isGroupoid X.isGroupoid hq
  have hr₁ := twoFiberProductFst_isRepresentableWith_gen i q' X.isGroupoid X'.isGroupoid hq'
  have ht₀ : IsRepresentableWith (fun _ _ _ => True) t₀ := by
    have h := twoFiberProductFst_isRepresentableWith_gen d (fst q q) M.isGroupoid
      (twoFibreProductStack q q).isGroupoid hr₀
    exact ⟨h.1, h.2.1, fun U m => (h.2.2 U m).elim fun A _ => ⟨A, trivial⟩⟩
  have ht₁ : IsRepresentableWith (fun _ _ _ => True) t₁ := by
    have h := twoFiberProductFst_isRepresentableWith_gen d (fst i q') M.isGroupoid
      (twoFibreProductStack i q').isGroupoid hr₁
    exact ⟨h.1, h.2.1, fun U m => (h.2.2 U m).elim fun A _ => ⟨A, trivial⟩⟩
  refine (forgettingEtaleFamilyAtlas Y (n+1) β hM iM hiM).elim fun T h =>
    h.elim fun η h => h.elim fun m h => h.elim fun hT h => h.elim fun hm h =>
    h.elim fun hm' h => h.elim fun τ => ?_
  let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
  let y := (st.2.2.1.app s).toFunctor.obj η
  let o := y.snd
  let H : (schemeStack T.left).toSchPseudofunctor ⟶ X.toSchPseudofunctor := m ≫ d
  refine (hfamily T η).1.elim fun δ => (hfamily T η).2.elim fun ε hε => ?_
  let σ := (d.app ⟨op T.left⟩).toFunctor.mapIso τ.symm ≪≫ δ
  refine (hq.2.2 T.left (H ≫ q)).elim fun L _ =>
    (hq'.2.2 T.left (H ≫ i)).elim fun L' _ => ?_
  have charts := forgettingChartContraction S n q q' i a iC iC' iB iB' b ib b' ib' iq iq' ai
    hiC hiC' hiB hiB' contract hp R π action T H o σ L L'
  refine charts.elim fun e h => h.elim fun e' h => h.elim fun he h =>
    h.elim fun he' hpoints => ?_
  refine (forgettingContractionCoordinates Y n β hStable θ p mp T η _ ε (contract T o) hε).elim
    fun j₁ h => h.elim fun j₀ h => h.elim fun hj₁ h => h.elim fun hj₀ hc => ?_
  refine (ht₀.2.2 T.left m).elim fun D₀ _ => (ht₁.2.2 T.left m).elim fun D₁ _ => ?_
  refine (forgettingChartFlatten (d := d) (r := q) (q := q) (b := m) D₀ L).elim fun g₀ h =>
    h.elim fun hg₀ he₀ => ?_
  refine (forgettingChartFlatten (d := d) (r := i) (q := q') (b := m) D₁ L').elim fun g₁ h =>
    h.elim fun hg₁ he₁ => ?_
  let U := η.obj.of.obj.curve
  let V := ((st.1.app s).toFunctor.obj η).obj.of.obj.curve
  let r := st.2.2.2 T η
  have hb : r ≫ V.toBase = U.toBase := (forgettingStableRangeContraction Y n β hStable T η).choose
  let E := g₀ ≪≫ e ≪≫ j₀
  let E' := g₁ ≪≫ e' ≪≫ j₁
  have hE : E.hom ≫ yoneda.map V.toBase = D₀.toBase := by
    unfold E
    erw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, hj₀, he, hg₀]
  have hE' : E'.hom ≫ yoneda.map U.toBase = D₁.toBase := by
    unfold E'
    erw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, hj₁, he', hg₁]
  have points (P : Scheme.{0}) (z : (TauCeti.Stack.twoFiberProduct t₁ m).obj ⟨op P⟩) :
      E.hom.app (op P) (D₀.pointOf ⟨(ρ.app ⟨op P⟩).toFunctor.obj z.fst, z.snd, z.iso⟩) =
        E'.hom.app (op P) (D₁.pointOf z) ≫ r := by
    let t := (⟨op P⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
    let z' := ((TauCeti.Stack.twoFiberProduct.swap i q').app t).toFunctor.obj z.fst.snd
    let rz := (ρ.app t).toFunctor.obj z.fst
    let zz : (TauCeti.Stack.twoFiberProduct t₀ m).obj t := ⟨rz, z.snd, z.iso⟩
    let η₀ := z.fst.iso.symm ≪≫ (d.app t).toFunctor.mapIso z.iso
    let πz := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp π t)).app z'
    have hπ : πz.hom = (π.hom.as.app t).toNatTrans.app z' := by
      simp only [πz, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hδ : rz.iso.symm ≪≫ (d.app t).toFunctor.mapIso z.iso = πz ≪≫ η₀ := by
      apply Iso.ext
      change ((𝟙 _ ≫ 𝟙 _ ≫ (π.hom.as.app t).toNatTrans.app z' ≫ 𝟙 _) ≫ z.fst.iso.inv) ≫
        (d.app t).toFunctor.map z.iso.hom = πz.hom ≫ z.fst.iso.inv ≫ (d.app t).toFunctor.map z.iso.hom
      erw [hπ, Category.id_comp, Category.id_comp, Category.comp_id, Category.assoc]
    have h0 := he₀ P zz
    have h1 := he₁ P z
    erw [hδ] at h0
    let v := e'.hom.app (op P) (g₁.hom.app (op P) (D₁.pointOf z))
    have hpoint : (contract T o).left.hom.app (op P) v =
        e.hom.app (op P) (g₀.hom.app (op P) (D₀.pointOf zz)) := by
      unfold v
      erw [h0, h1]
      exact hpoints P z' z.snd η₀
    have h := congrArg (fun l => l.app (op P) v) hc
    change j₀.hom.app (op P) ((contract T o).left.hom.app (op P) v) =
      j₁.hom.app (op P) v ≫ r at h
    erw [hpoint] at h
    exact h
  let u : V₁.toSchPseudofunctor ⟶ M.toSchPseudofunctor := ρ ≫ t₀
  let ι : u ≅ t₁ := liftCompFst d (fst q q) t₁ (l₁ ≫ R') θR
  have hu := isRepresentableWith_of_iso ι.symm ht₁
  refine (hu.2.2 T.left m).elim fun D _ => ?_
  let im : (show (schemeStack T.left).toSchPseudofunctor ⟶ M.toSchPseudofunctor from m) ≅ m := Iso.refl _
  let Φ := lift t₁ m (fst u m) (snd u m)
    (whiskerLeftIso (fst u m) ι.symm ≪≫ TauCeti.Stack.twoFiberProduct.iso u m ≪≫
      whiskerLeftIso (snd u m) im.symm)
  have hΦ : ∀ t, (Φ.app t).toFunctor.IsEquivalence :=
    fun t => twoFiberProduct_lift_app_isEquivalence_of_iso ι.symm im t
  refine (exists_spaceRep_iso_of_fibre_equiv Φ hΦ D D₁).elim fun g h =>
    h.elim fun hg hval => ?_
  let G : D.space ≅ D₁.space := @asIso _ _ _ _ g hg
  have gbase : g ≫ D₁.toBase = D.toBase := by
    ext γ x
    change D₁.toBase.app γ (g.app γ x) = D.toBase.app γ x
    rw [hval γ x, D₁.toBase_pointOf, D.toBase_app]
    rfl
  have gv (P : Scheme.{0}) (z : (TauCeti.Stack.twoFiberProduct u m).obj ⟨op P⟩) :
      g.app (op P) (D.pointOf z) = D₁.pointOf ⟨z.fst, z.snd, z.iso⟩ := by
    rw [hval (op P) (D.pointOf z)]
    apply D₁.pointOf_eq_iff.mpr
    obtain ⟨w⟩ := D.objOf_pointOf_iso z
    refine ⟨(Φ.app ⟨op P⟩).toFunctor.mapIso w ≪≫ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    change (t₁.app ⟨op P⟩).toFunctor.map (𝟙 z.fst) ≫ z.iso.hom =
      (𝟙 _ ≫ z.iso.hom ≫ 𝟙 _) ≫ (m.app ⟨op P⟩).toFunctor.map (𝟙 z.snd)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have hE'' : (G ≪≫ E').hom ≫ yoneda.map U.toBase = D.toBase := by
    erw [Iso.trans_hom, Category.assoc, hE']
    exact gbase
  have hsq := forgettingRepresentedAtlasSquare (X := V₁) (Y := V₀) (M := M)
    ρ t₀ m U.toBase V.toBase r hb D₀ D E (G ≪≫ E') hE hE'' (by
      intro P z
      change _ = E'.hom.app (op P) (g.app (op P) (D.pointOf z)) ≫ r
      erw [gv P z]
      exact points P ⟨z.fst, z.snd, z.iso⟩)
  refine hsq.elim fun a₀ h => h.elim fun k h => h.elim fun hcart h =>
    h.elim fun Q hQ => ?_
  let : IsLocallyNoetherian T.left := hT
  exact forgettingRelativeAtlasUnit Y n β hStable T η (X := V₁) (Y := V₀) ρ a₀ k hV₁ hV₀
    (M := M) t₀ t₁ ht₀ ht₁ (liftCompFst d (fst q q) t₁ (l₁ ≫ R') θR) m hm hm' hcart
    Q hQ.1 hQ.2.1 hQ.2.2 W hW j

end HodgeAtoms.Stack
