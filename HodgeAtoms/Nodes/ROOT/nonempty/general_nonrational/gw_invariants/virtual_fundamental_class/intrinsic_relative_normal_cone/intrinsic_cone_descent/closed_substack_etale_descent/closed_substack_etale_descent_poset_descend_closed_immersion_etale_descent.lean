module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Immersions
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Coverings
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_descend_fppf_local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
set_option hygiene false in
local notation "comm[" f ", " g "]" => twoFibreProductComm.{u, u + 1} f g
local notation "restrict(" W ", " f ", " z ")" =>
  ((W).toSchPseudofunctor.map (f).op.toLoc).toFunctor.obj (z)

/-- For an étale cover `R` of a scheme `T`, the scheme-stack maps `q i` induced by the
cover maps are representable and étale, and every point of `T` lifts to a point of the
representing algebraic space of `q i` against the identity, for some `i`. -/
private theorem schemeEtaleCover_jointPoints {T : Scheme.{u}}
    (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T) :
    (∀ i, IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.schemeStackMap (R.f i))) ∧
    (∀ x : T, ∃ (i : R.I₀)
      (A : SpaceRep (HodgeAtoms.schemeStackMap (R.f i))
        (Pseudofunctor.StrongTrans.id _))
      (y : Points A.space), Points.map A.toBase y = schemePoint T x) := by
  have hq : ∀ i, IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.schemeStackMap (R.f i)) := by
    intro i
    rw [HodgeAtoms.schemeStackMap_def]
    exact HodgeAtoms.Stack.schemeMap_isRepresentableWith (R.f i) (R.map_prop i)
  refine ⟨hq, ?_⟩
  intro x
  have hmem := (Scheme.presieve₀_mem_precoverage_iff (P := @Etale)
    R.toPreZeroHypercover).mp R.mem₀
  obtain ⟨i, z, hiz⟩ := hmem.1 x
  obtain ⟨A, -⟩ := (hq i).2.2 T (Pseudofunctor.StrongTrans.id _)
  let a : (schemeStack (R.X i)).toSchPseudofunctor.obj ⟨op (R.X i)⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (R.X i)) (op (R.X i))).symm
      (𝟙 (R.X i))
  let bobj : (schemeStack T).toSchPseudofunctor.obj ⟨op (R.X i)⟩ :=
    ((HodgeAtoms.schemeStackMap (R.f i)).app ⟨op (R.X i)⟩).toFunctor.obj a
  let c : CategoryTheory.Limits.CategoricalPullback
      ((HodgeAtoms.schemeStackMap (R.f i)).app ⟨op (R.X i)⟩).toFunctor
      ((Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor).app
        ⟨op (R.X i)⟩).toFunctor :=
    ⟨a, bobj, Iso.refl _⟩
  let s : A.space.obj (op (R.X i)) := A.pointOf c
  let φ : yoneda.obj (R.X i) ⟶ A.space := yonedaEquiv.symm s
  have hcomp : φ ≫ A.toBase = yoneda.map (R.f i) := by
    apply yonedaEquiv.injective
    rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_yoneda_map]
    have hφ : yonedaEquiv φ = s := yonedaEquiv.apply_symm_apply s
    rw [hφ, A.toBase_app]
    obtain ⟨e⟩ := (A.pointOf_eq_iff).mp (A.pointOf_objOf s)
    have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (R.X i))
        (A.objOf s).snd =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (R.X i)) c.snd :=
      Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
    rw [h1]
    have h2 := HodgeAtoms.Stack.schemeStackMap_app_obj_point (R.f i)
      (b := op (R.X i)) (ψ := 𝟙 (R.X i))
    simp only [Category.id_comp] at h2
    have h3 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (R.X i)) c.snd =
        R.f i := by
      have hc : c.snd = bobj := rfl
      rw [hc]
      exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (R.X i))) h2
    exact h3
  refine ⟨i, A, Points.map φ (schemePoint (R.X i) z), ?_⟩
  rw [← pointsMap_comp, hcomp, HodgeAtoms.Stack.schemePoint_map, hiz]

/-- A morphism `q : F ⟶ h_T` from an algebraic space to a scheme which is a closed
immersion in the presheaf sense after base change along every map of an étale cover of
`T` is a closed immersion in the presheaf sense. -/
theorem closedImmersion_of_etaleLocal_presheaf {T : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace F)
    {q : F ⟶ yoneda.obj T} (R : Scheme.Cover Scheme.etalePrecoverage T)
    (h : ∀ i, MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
      (CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i)))) :
    MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q := by
  haveI : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  haveI : MorphismProperty.RespectsIso
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
    MorphismProperty.relative_respectsIso _
  have hLoc : ∀ e : T, ∃ (V : Scheme.{u}) (v : V ⟶ T),
      IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ CategoryTheory.Limits.pullback q (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ CategoryTheory.Limits.pullback.snd q (yoneda.map v) =
            yoneda.map f := by
    intro e
    have hmem := (Scheme.presieve₀_mem_precoverage_iff (P := @Etale)
      R.toPreZeroHypercover).mp R.mem₀
    obtain ⟨i, z, hiz⟩ := hmem.1 e
    obtain ⟨W, hWaff, hzW, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (X := R.X i) (x := z) (U := ⊤) (by simp)
    haveI : Etale (R.f i) := R.map_prop i
    have hv0 : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        (CategoryTheory.Limits.pullback.snd
          (CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i))) (yoneda.map W.ι)) :=
      MorphismProperty.pullback_snd _ _ (h i)
    let Wrep := hv0.rep.pullback (𝟙 (yoneda.obj W.toScheme))
    let fW : Wrep ⟶ W.toScheme := hv0.rep.snd _
    have hfWclosed : AlgebraicGeometry.IsClosedImmersion fW := hv0.property_snd _
    have hfWfinite : IsFinite fW := by
      haveI := hfWclosed
      infer_instance
    let isoW : yoneda.obj Wrep ≅ CategoryTheory.Limits.pullback
        (CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i))) (yoneda.map W.ι) :=
      (hv0.rep.isPullback _).isoIsPullback _ _ IsPullback.of_id_fst
    have hisoW : isoW.hom ≫ CategoryTheory.Limits.pullback.snd
        (CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i))) (yoneda.map W.ι) =
        yoneda.map fW :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    let hsqpast := (IsPullback.of_hasPullback
      (CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i))) (yoneda.map W.ι)).paste_horiz
      (IsPullback.of_hasPullback q (yoneda.map (R.f i)))
    let φ := hsqpast.isoIsPullback _ _
      (IsPullback.of_hasPullback q (yoneda.map W.ι ≫ yoneda.map (R.f i)))
    have hφ : φ.hom ≫ CategoryTheory.Limits.pullback.snd q
        (yoneda.map W.ι ≫ yoneda.map (R.f i)) =
        CategoryTheory.Limits.pullback.snd
          (CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i))) (yoneda.map W.ι) :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    have hcompat : (isoW.trans φ).hom ≫ CategoryTheory.Limits.pullback.snd q
        (yoneda.map W.ι ≫ yoneda.map (R.f i)) = yoneda.map fW := by
      simp only [Iso.trans_hom, Category.assoc]
      rw [hφ]
      exact hisoW
    refine ⟨W.toScheme, W.ι ≫ R.f i, hWaff, inferInstance, ?_, ?_⟩
    · refine ⟨⟨z, hzW⟩, ?_⟩
      exact hiz
    · rw [CategoryTheory.Functor.map_comp]
      exact ⟨Wrep, fW, isoW.trans φ, hfWfinite, hcompat⟩
  obtain ⟨Z0, f0, e0, -, he0⟩ :=
    HodgeAtoms.Stack.FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      hF q hLoc
  have hpull : ∀ i, AlgebraicGeometry.IsClosedImmersion (CategoryTheory.Limits.pullback.snd f0 (R.f i)) := by
    intro i
    let hA : IsPullback (yoneda.map (CategoryTheory.Limits.pullback.fst f0 (R.f i)))
        (yoneda.map (CategoryTheory.Limits.pullback.snd f0 (R.f i)))
        (yoneda.map f0) (yoneda.map (R.f i)) :=
      (IsPullback.of_hasPullback _ _).map yoneda
    let iso1 : yoneda.obj (CategoryTheory.Limits.pullback f0 (R.f i)) ≅
        CategoryTheory.Limits.pullback (yoneda.map f0) (yoneda.map (R.f i)) :=
      hA.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
    have hiso1 : iso1.hom ≫ CategoryTheory.Limits.pullback.snd (yoneda.map f0)
        (yoneda.map (R.f i)) =
        yoneda.map (CategoryTheory.Limits.pullback.snd f0 (R.f i)) :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    let h2 : IsPullback
        (CategoryTheory.Limits.pullback.fst (yoneda.map f0) (yoneda.map (R.f i)) ≫ e0.hom)
        (CategoryTheory.Limits.pullback.snd (yoneda.map f0) (yoneda.map (R.f i)))
        q (yoneda.map (R.f i)) :=
      (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) e0 (Iso.refl _) (Iso.refl _)
        (by simp) (by simp)
        (by simp only [Iso.refl_hom, Category.comp_id]; exact he0.symm) (by simp)
    let iso2 : CategoryTheory.Limits.pullback (yoneda.map f0) (yoneda.map (R.f i)) ≅
        CategoryTheory.Limits.pullback q (yoneda.map (R.f i)) :=
      h2.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
    have hcompat2 : iso2.hom ≫ CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i)) =
        CategoryTheory.Limits.pullback.snd (yoneda.map f0) (yoneda.map (R.f i)) :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    let φe := iso1.trans iso2
    have hφe : φe.hom ≫ CategoryTheory.Limits.pullback.snd q (yoneda.map (R.f i)) =
        yoneda.map (CategoryTheory.Limits.pullback.snd f0 (R.f i)) := by
      simp only [φe, Iso.trans_hom, Category.assoc]
      rw [hcompat2]
      exact hiso1
    have hpres : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        (yoneda.map (CategoryTheory.Limits.pullback.snd f0 (R.f i))) := by
      rw [← hφe]
      exact MorphismProperty.RespectsIso.precomp _ φe.hom _ (h i)
    exact MorphismProperty.of_relative_map hpres
  haveI : MorphismProperty.IsLocalAtTarget (@AlgebraicGeometry.IsClosedImmersion) Scheme.fppfPrecoverage :=
    Stacks.Descent.isClosedImmersion_isLocalAtTarget_fppf
  have hfclosed : AlgebraicGeometry.IsClosedImmersion f0 :=
    MorphismProperty.IsLocalAtTarget.of_zeroHypercover
      (R.weaken Stacks.AlgebraicGeometry.Scheme.etalePrecoverage_le_fppfPrecoverage)
      (fun i => hpull i)
  have hrel : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map f0) :=
    MorphismProperty.relative_map hfclosed
  have hqeq : e0.inv ≫ yoneda.map f0 = q := by
    rw [← he0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← hqeq]
  exact MorphismProperty.RespectsIso.precomp _ e0.inv _ hrel

set_option maxRecDepth 2048 in
/-- Étale descent step for the closed-immersion condition on the descended inclusion:
given, for every scheme test, an étale cover on whose pieces the inclusion of the
étale-local closure of the chart images has an algebraic-space representation with
closed-immersion projection, the inclusion itself has such a representation over the
test scheme. -/
@[blueprint "closed_substack_etale_descent_poset_descend_closed_immersion_etale_descent"]
theorem closedSubstack_etale_descent_poset_descend_closed_immersion_etale_descent {S : Scheme.{u}}
    {X Z : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {I : Type u} (U : I → Scheme.{u}) (s : ∀ i, U i ⟶ S)
    (v : ∀ i, (schemeStack (U i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hvOver : ∀ i, v i ≫ p ≅ HodgeAtoms.schemeStackMap (s i))
    (hvEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hvSurj : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      (SmoothArtin.localClosure Scheme.etaleTopology
        (⟨fun T ↦ ⨆ i : I, (saturatedImage (v i)).prop T⟩ :
          X.toSchPseudofunctor.ObjectProperty)).prop ⟨op T⟩ x) :

    let Zᵢ := fun i ↦ twoFibreProductStack π (v i)
    let r := fun i ↦ fst[π, v i]
    let Compatible := { D : ∀ i, ClosedSubstack (Zᵢ i) //
      ∀ i j, inverseImage (fst[r i, r j]) (D i).objects =
        inverseImage (snd[r i, r j]) (D j).objects }
    let inclusion : ∀ {W : StackInGroupoids.{u}} (D : ClosedSubstack W),
        D.toStack.toSchPseudofunctor ⟶ W.toSchPseudofunctor := fun {W} D ↦
      let P : W.toSchPseudofunctor.ObjectProperty := D.objects
      letI : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
      P.ι
    let chartImage := fun (D : Compatible) ↦
      (⟨fun T ↦ ⨆ i : I, (saturatedImage (inclusion (D.val i) ≫ r i)).prop T⟩ :
        Z.toSchPseudofunctor.ObjectProperty)
    ∀ (D : Compatible),
      (∀ i : I, inverseImage (r i)
          (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)) =
        (D.val i).objects) →
      [(SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).IsClosedUnderMapObj] →
      (∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor),
        ∃ (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T),
          ∀ a : R.I₀, ∃ R' : SpaceRep
              (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).ι
              ((schemeStackMap (R.f a)).vcomp t),
            MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R'.toBase) →
      ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor),
        ∃ R' : SpaceRep (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).ι t,
          MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R'.toBase := by
  intro Zᵢ r Compatible inclusion chartImage D hA hPinst hlocal T t
  have hchartIso : (chartImage D).IsClosedUnderIsomorphisms := by
    refine ⟨fun X ↦ ⟨fun {x x'} e0 hx ↦ ?_⟩⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hx
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨w, ⟨e ≪≫ e0⟩⟩
  have hchartMap : (chartImage D).IsClosedUnderMapObj := by
    refine ⟨fun {X Y} {M} hM f ↦ ?_⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hM
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨((D.val j).toStack.toSchPseudofunctor.map f).toFunctor.obj w,
      ⟨(inclusion (D.val j) ≫ r j).naturalityObjIso f w ≪≫
        (Z.toSchPseudofunctor.map f).toFunctor.mapIso e⟩⟩
  haveI : (chartImage D).IsClosedUnderIsomorphisms := hchartIso
  haveI : (chartImage D).IsClosedUnderMapObj := hchartMap
  haveI : Z.toSchPseudofunctor.IsStack Scheme.fppfTopology := Z.isStack
  haveI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology :=
    Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
  obtain ⟨_, _hPmap, hPiso, _hPlocEtale, _hPcontains, _, _, _, _, _, _⟩ :=
    SmoothArtin.local_saturated_predicates Scheme.etaleTopology
      (fun S ↦ Z.isGroupoid S.unop) (chartImage D)
  set P : Z.toSchPseudofunctor.ObjectProperty :=
    SmoothArtin.localClosure Scheme.etaleTopology (chartImage D) with hPdef
  haveI : P.IsClosedUnderMapObj := hPinst
  haveI : P.IsClosedUnderIsomorphisms := hPiso
  have hisStack : P.fullsubcategory.IsStack Scheme.fppfTopology :=
    (SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S ↦ Z.isGroupoid S.unop) P).mpr
      (closedSubstack_etale_descent_poset_descend_fppf_local
        hX hZ p π U s v hvOver hvEtale hvSurj D)
  let F : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P, hisStack⟩
  let f : StackInGroupoids.Hom F Z := P.ι
  obtain ⟨R, hR⟩ := hlocal T t
  obtain ⟨hq, hjoint⟩ := schemeEtaleCover_jointPoints R
  obtain ⟨A⟩ := HodgeAtoms.Stack.spaceRep_descends_etale_local (F := F) (G := Z) f t R.X
    (fun i ↦ HodgeAtoms.schemeStackMap (R.f i)) hq hjoint
    (fun i ↦ (hR i).elim fun B _ ↦ ⟨B⟩)
  refine ⟨A, closedImmersion_of_etaleLocal_presheaf A.isAlgebraicSpace (q := A.toBase) R ?_⟩
  intro i
  have hi := hR i
  rw [HodgeAtoms.schemeStackMap_def] at hi
  obtain ⟨B, hB⟩ := hi
  obtain ⟨e, he⟩ := HodgeAtoms.Stack.qcqs_representation_base_change_iso
    F.isGroupoid Z.isGroupoid f t (R.f i) A B
  haveI : MorphismProperty.RespectsIso
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
    MorphismProperty.relative_respectsIso _
  rw [← he]
  exact MorphismProperty.RespectsIso.precomp _ e.hom _ hB

end HodgeAtoms.IntrinsicConeDescent
