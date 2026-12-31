module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_maps_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_closed_substack_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_fst_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_alg_point
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_alg_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_chart_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree_finite_eq_residue_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree_finite_eq_residue_reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree_finite_eq_residue_D_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree_finite_eq_residue_singleton
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceExistence
import Hironaka.Scheme.Smooth.GraphPoint

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma mono_fromSpecResidueField (B : Scheme.{u}) (b : B) :
    Mono (B.fromSpecResidueField b) := by
  have hdesc : Mono (Limits.Sigma.desc (fun y : ({b} : Set B) =>
      B.fromSpecResidueField y.val)) :=
    Stacks.AlgebraicGeometry.mono_sigmaDesc_fromSpecResidueField B {b}
  have hfac : Limits.Sigma.ι (fun y : ({b} : Set B) =>
        Spec (B.residueField y.val)) ⟨b, Set.mem_singleton _⟩ ≫
      Limits.Sigma.desc (fun y : ({b} : Set B) =>
        B.fromSpecResidueField y.val) =
      B.fromSpecResidueField b := Limits.Sigma.ι_comp_desc _ _
  have : IsIso (Limits.Sigma.ι (fun y : ({b} : Set B) =>
        Spec (B.residueField y.val)) ⟨b, Set.mem_singleton _⟩) := by
    refine ⟨Limits.Sigma.desc (fun y => eqToHom (by
      have hy : y.val = b := Set.mem_singleton_iff.mp y.property
      rw [hy])), Limits.Sigma.ι_comp_desc _ _, ?_⟩
    apply Limits.Sigma.hom_ext
    rintro ⟨y, hy⟩
    have hy' : y = b := Set.mem_singleton_iff.mp hy
    subst hy'
    simp
  rw [← hfac]
  exact mono_comp _ _

private lemma mono_of_openImmersion_presheaf
    {B : Scheme.{u}} {F : SchemePresheaf.{u}}
    (jB : yoneda.obj B ⟶ F) (hjB_open : (@IsOpenImmersion).presheaf jB) :
    Mono jB :=
  MorphismProperty.presheaf_mono_of_le
    (fun _ _ _ hf => by
      have : IsOpenImmersion _ := hf
      infer_instance) hjB_open

private lemma spaceRep_app_eq_of_pullback_iso
    (M₂ : AlgSpace.{u})
    {S : StackInGroupoids.{u}} {η : Scheme.{u}}
    (q : StackInGroupoids.Hom S (HodgeAtoms.Stack.ofAlgSpace M₂))
    (t : StackInGroupoids.Hom (schemeStack η) (HodgeAtoms.Stack.ofAlgSpace M₂))
    (R : SpaceRep q t) (F L : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    {φ₁ φ₂ : L ⟶ F}
    (hfst_r : (R.objOf (e.hom.app (op L) φ₁)).fst ≅ (R.objOf (e.hom.app (op L) φ₂)).fst)
    (hsnd_r : (R.objOf (e.hom.app (op L) φ₁)).snd = (R.objOf (e.hom.app (op L) φ₂)).snd) :
    φ₁ = φ₂ := by
  have hR_iso : Nonempty (R.objOf (e.hom.app (op L) φ₁) ≅ R.objOf (e.hom.app (op L) φ₂)) :=
    ⟨{ hom := ⟨hfst_r.hom, eqToHom hsnd_r, Discrete.hom_eq⟩
       inv := ⟨hfst_r.inv, eqToHom hsnd_r.symm, Discrete.hom_eq⟩
       hom_inv_id := CategoricalPullback.Hom.ext hfst_r.hom_inv_id (by
         change eqToHom hsnd_r ≫ eqToHom hsnd_r.symm = 𝟙 _
         simp only [eqToHom_trans, eqToHom_refl])
       inv_hom_id := CategoricalPullback.Hom.ext hfst_r.inv_hom_id (by
         change eqToHom hsnd_r.symm ≫ eqToHom hsnd_r = 𝟙 _
         simp only [eqToHom_trans, eqToHom_refl]) }⟩
  have hR_eq : e.hom.app (op L) φ₁ = e.hom.app (op L) φ₂ := by
    have hpt := (R.pointOf_eq_iff).mpr hR_iso
    rw [R.pointOf_objOf, R.pointOf_objOf] at hpt
    exact hpt
  have h := congrArg (e.inv.app (op L)) hR_eq
  have hid : ∀ φ : L ⟶ F, e.inv.app (op L) (e.hom.app (op L) φ) = φ := fun φ =>
    CategoryTheory.congr_fun (e.hom_inv_id_app (op L)) φ
  rw [hid φ₁, hid φ₂] at h
  exact h

private lemma spaceRep_ofObj_injective
    (M₂ : AlgSpace.{u})
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.obj)
    (hjB_mono : Mono jB)
    {S : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom S (HodgeAtoms.Stack.ofAlgSpace M₂))
    {η : Scheme.{u}} (b_η : η ⟶ B) [Mono b_η]
    (t : (schemeStack η).toSchPseudofunctor.StrongTrans
      (HodgeAtoms.Stack.ofAlgSpace M₂).toSchPseudofunctor)
    (ht : t = HodgeAtoms.Stack.ofPresheafHom (yoneda.map b_η ≫ jB))
    (R : SpaceRep q t)
    (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    {y₁ y₂ : F}
    (hpts : StackPoints.ofObj (X := S) (R.objOf (e.hom.app (op F) (𝟙 F))).fst y₁ =
            StackPoints.ofObj (X := S) (R.objOf (e.hom.app (op F) (𝟙 F))).fst y₂) :
    y₁ = y₂ := by
  let sF : S.toSchPseudofunctor.obj ⟨op F⟩ := (R.objOf (e.hom.app (op F) (𝟙 F))).fst
  let pF : F ⟶ η := yoneda.preimage (e.hom ≫ R.toBase)
  have hrel_gen : Relation.EqvGen (StackPoints.Rel (X := S))
      ⟨Spec (F.residueField y₁), ⟨F.residueField y₁, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (S.toSchPseudofunctor.map (F.fromSpecResidueField y₁).op.toLoc).toFunctor.obj sF⟩
      ⟨Spec (F.residueField y₂), ⟨F.residueField y₂, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (S.toSchPseudofunctor.map (F.fromSpecResidueField y₂).op.toLoc).toFunctor.obj sF⟩ := by
    rw [← StackPoints.mk_eq_mk, StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    exact hpts
  have hrel_equiv : ∀ {a b : StackFieldPoint S.toSchPseudofunctor},
      Relation.EqvGen (StackPoints.Rel (X := S)) a b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((S.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (S.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro a b h
    induction h with
    | rel _ _ hr => exact (StackPoints.rel_iff).mp hr
    | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    | symm _ _ _ ih =>
      obtain ⟨L, hL, i, j, ⟨α⟩⟩ := ih
      exact ⟨L, hL, j, i, ⟨α.symm⟩⟩
    | trans _ _ _ _ _ ih1 ih2 => exact StackPoints.rel_trans ih1 ih2
  obtain ⟨L, hL, i₁, i₂, ⟨α⟩⟩ := hrel_equiv hrel_gen
  let φ₁ : L ⟶ F := i₁ ≫ F.fromSpecResidueField y₁
  let φ₂ : L ⟶ F := i₂ ≫ F.fromSpecResidueField y₂
  have hcomp_iso : (S.toSchPseudofunctor.map φ₁.op.toLoc).toFunctor.obj sF ≅
      (S.toSchPseudofunctor.map φ₂.op.toLoc).toFunctor.obj sF :=
    (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp
      (F.fromSpecResidueField y₁).op.toLoc i₁.op.toLoc)).app sF ≪≫ α ≪≫
      (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp
        (F.fromSpecResidueField y₂).op.toLoc i₂.op.toLoc)).symm.app sF
  have hsnd_eq : ∀ (φ : L ⟶ F),
      (R.objOf (e.hom.app (op L) φ)).snd = schemePt (φ ≫ pF) := by
    intro φ
    rw [R.objOf_snd]
    apply schemePt_ext
    change (e.hom ≫ R.toBase).app (op L) φ = (yoneda.map pF).app (op L) φ
    rw [yoneda.map_preimage]
  have hfst_r : (R.objOf (e.hom.app (op L) φ₁)).fst ≅ (R.objOf (e.hom.app (op L) φ₂)).fst :=
    (R.objOf_fst_pullback_iso e φ₁).some ≪≫ hcomp_iso ≪≫
      (R.objOf_fst_pullback_iso e φ₂).some.symm
  have hM₂_iso : (t.app ⟨op L⟩).toFunctor.obj (schemePt (φ₁ ≫ pF)) ≅
      (t.app ⟨op L⟩).toFunctor.obj (schemePt (φ₂ ≫ pF)) :=
    eqToIso (congrArg (t.app ⟨op L⟩).toFunctor.obj (hsnd_eq φ₁).symm) ≪≫
      (R.objOf (e.hom.app (op L) φ₁)).iso.symm ≪≫
      (q.app ⟨op L⟩).toFunctor.mapIso hfst_r ≪≫
      (R.objOf (e.hom.app (op L) φ₂)).iso ≪≫
      eqToIso (congrArg (t.app ⟨op L⟩).toFunctor.obj (hsnd_eq φ₂))
  have hM₂_eq : jB.app (op L) ((φ₁ ≫ pF) ≫ b_η) = jB.app (op L) ((φ₂ ≫ pF) ≫ b_η) := by
    have ht_eq : ∀ (f : L ⟶ η), ((t.app ⟨op L⟩).toFunctor.obj (schemePt f)).down.as =
        jB.app (op L) (f ≫ b_η) := fun f => by rw [ht, schemePt_eq_mk (d := op L) f]; rfl
    rw [← ht_eq (φ₁ ≫ pF), ← ht_eq (φ₂ ≫ pF)]
    exact Discrete.eq_of_hom hM₂_iso.hom
  have hB_eq : (φ₁ ≫ pF) ≫ b_η = (φ₂ ≫ pF) ≫ b_η :=
    (mono_iff_injective (jB.app (op L))).1
      ((NatTrans.mono_iff_mono_app jB).1 hjB_mono (op L)) hM₂_eq
  have hpF_eq : φ₁ ≫ pF = φ₂ ≫ pF := (cancel_mono b_η).mp hB_eq
  have hsnd_r : (R.objOf (e.hom.app (op L) φ₁)).snd = (R.objOf (e.hom.app (op L) φ₂)).snd := by
    rw [hsnd_eq φ₁, hsnd_eq φ₂, hpF_eq]
  have hφ_eq : φ₁ = φ₂ :=
    spaceRep_app_eq_of_pullback_iso M₂ q t R F L e hfst_r hsnd_r
  obtain ⟨R_L, hFL, ⟨eL⟩⟩ := hL
  let _ : Field R_L := hFL.toField
  let l : L := eL.inv (IsLocalRing.closedPoint R_L)
  have := congrArg (fun f : L ⟶ F => f l) hφ_eq
  simpa only [φ₁, φ₂, Scheme.Hom.comp_apply, F.fromSpecResidueField_apply] using this

private lemma stackPointsMap_ofScheme_eq_of_iso {U : Scheme.{u}} {V_st Y : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom (schemeStack U) V_st)
    (ι : StackInGroupoids.Hom V_st Y)
    (t : StackInGroupoids.Hom (schemeStack U) Y)
    (h : (show (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from
      r.vcomp ι) ≅
      (show (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from t))
    (y : U) :
    stackPointsMap ι (StackPoints.ofScheme r y) = StackPoints.ofScheme t y := by
  let idU : StackInGroupoids.Hom (schemeStack U) (schemeStack U) :=
    𝟙 (schemeStack U).toSchPseudofunctor
  have hof : ∀ {Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom (schemeStack U) Z),
      StackPoints.ofScheme f y = stackPointsMap f (StackPoints.ofScheme idU y) := by
    intro Z f
    let L₀ : Scheme.{u} := Spec (U.residueField y)
    have hL₀ : IsSpecOfField L₀ := ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let u₀ : L₀ ⟶ U := U.fromSpecResidueField y
    let x₀ : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ULift.up (Discrete.mk (𝟙 U))
    rw [StackPoints.ofScheme_eq_ofObj f y, StackPoints.ofScheme_eq_ofObj idU y,
        StackPoints.ofObj_eq_quot_mk _ y, StackPoints.ofObj_eq_quot_mk _ y]
    have hmk := stackPointsMap_mk f L₀ hL₀
      (((schemeStack U).toSchPseudofunctor.map u₀.op.toLoc).toFunctor.obj x₀)
    refine Eq.trans ?_ hmk.symm
    have hnat := (Cat.Hom.toNatIso (f.naturality u₀.op.toLoc)).app x₀
    have hmain := StackPoints.mk_eq_of_pullback_iso (X := Z) hL₀ hL₀ hL₀ (𝟙 L₀) (𝟙 L₀)
      ((Z.toSchPseudofunctor.map (𝟙 L₀).op.toLoc).toFunctor.mapIso hnat.symm)
    exact (StackPoints.mk_eq_quot_mk _).symm.trans (hmain.trans (StackPoints.mk_eq_quot_mk _))
  rw [hof r, hof t]
  exact congrFun (stackPointsMap_comp_of_iso r ι t h) (StackPoints.ofScheme idU y)

private lemma stackPointsMap_eq_ofScheme_of_factor
    {D_st V_st S_st Y : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom D_st V_st)
    (ιD : StackInGroupoids.Hom D_st S_st)
    (ιV : StackInGroupoids.Hom V_st Y)
    (hιV : ∀ U : Scheme.{u}, Functor.FullyFaithful ((ιV.app ⟨op U⟩).toFunctor))
    (q : StackInGroupoids.Hom S_st Y)
    (hfactor : Nonempty ((show D_st.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from
        r.vcomp ιV) ≅
      (show D_st.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from ιD.vcomp q)))
    {κ : Type u} [Field κ]
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of κ))) Y)
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of κ))) V_st)
    (hrVfac : Nonempty ((show (schemeStack (Spec (CommRingCat.of κ))).toSchPseudofunctor ⟶
        Y.toSchPseudofunctor from rV.vcomp ιV) ≅
      (show (schemeStack (Spec (CommRingCat.of κ))).toSchPseudofunctor ⟶
        Y.toSchPseudofunctor from t)))
    (R : SpaceRep q t) (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (y : F) (ξ_y : StackPoints D_st)
    (hξ_img : stackPointsMap ιD ξ_y =
      StackPoints.ofObj (X := S_st) (R.objOf (e.hom.app (op F) (𝟙 F))).fst y) :
    stackPointsMap r ξ_y = StackPoints.ofScheme rV (IsLocalRing.closedPoint κ) := by
  apply stackPointsMap_injective_of_fullyFaithful ιV hιV
  rcases hfactor with ⟨hfac⟩
  rcases hrVfac with ⟨hVfac⟩
  let η : Scheme.{u} := Spec (CommRingCat.of κ)
  let pF : F ⟶ η := yoneda.preimage (e.hom ≫ R.toBase)
  let sF : S_st.toSchPseudofunctor.obj ⟨op F⟩ := (R.objOf (e.hom.app (op F) (𝟙 F))).fst
  have hLHS : stackPointsMap ιV (stackPointsMap r ξ_y) =
      stackPointsMap q (StackPoints.ofObj sF y) := by
    rw [← hξ_img]
    have h1 := congrFun (stackPointsMap_comp_of_iso r ιV (ιD.vcomp q) hfac) ξ_y
    have h2 := congrFun (stackPointsMap_comp_of_iso ιD q (ιD.vcomp q) (Iso.refl _)) ξ_y
    exact h1.trans h2.symm
  have hRHS : stackPointsMap ιV (StackPoints.ofScheme rV (IsLocalRing.closedPoint κ)) =
      StackPoints.ofScheme t (IsLocalRing.closedPoint κ) :=
    stackPointsMap_ofScheme_eq_of_iso rV ιV t hVfac (IsLocalRing.closedPoint κ)
  rw [hLHS, hRHS]
  let u_y : Spec (F.residueField y) ⟶ F := F.fromSpecResidueField y
  have hnat : R.space.map u_y.op (e.hom.app (op F) (𝟙 F)) =
      e.hom.app (op (Spec (F.residueField y))) u_y := by
    have h := CategoryTheory.congr_fun (e.hom.naturality u_y.op) (𝟙 F)
    change e.hom.app (op (Spec (F.residueField y))) (u_y ≫ 𝟙 F) =
      R.space.map u_y.op (e.hom.app (op F) (𝟙 F)) at h
    rw [Category.comp_id] at h
    exact h.symm
  let niso := (R.naturality u_y.op).app (ULift.up (Discrete.mk (e.hom.app (op F) (𝟙 F))))
  let iso : R.objOf (e.hom.app (op (Spec (F.residueField y))) u_y) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t u_y.op).obj
        (R.objOf (e.hom.app (op F) (𝟙 F))) :=
    eqToIso (congrArg R.objOf hnat.symm) ≪≫ niso
  have hq_iso : (q.app ⟨op (Spec (F.residueField y))⟩).toFunctor.obj
        ((S_st.toSchPseudofunctor.map u_y.op.toLoc).toFunctor.obj sF) ≅
      (t.app ⟨op (Spec (F.residueField y))⟩).toFunctor.obj (schemePt (u_y ≫ pF)) := by
    let fiso : (S_st.toSchPseudofunctor.map u_y.op.toLoc).toFunctor.obj sF ≅
        (R.objOf (e.hom.app (op (Spec (F.residueField y))) u_y)).fst :=
      { hom := iso.inv.fst, inv := iso.hom.fst,
        hom_inv_id := congrArg CategoricalPullback.Hom.fst iso.inv_hom_id,
        inv_hom_id := congrArg CategoricalPullback.Hom.fst iso.hom_inv_id }
    have hsnd : (R.objOf (e.hom.app (op (Spec (F.residueField y))) u_y)).snd =
        schemePt (u_y ≫ pF) := by
      rw [R.objOf_snd]
      apply schemePt_ext
      change (e.hom ≫ R.toBase).app (op (Spec (F.residueField y))) u_y =
        (yoneda.map pF).app (op (Spec (F.residueField y))) u_y
      rw [yoneda.map_preimage]
    exact (q.app ⟨op (Spec (F.residueField y))⟩).toFunctor.mapIso fiso ≪≫
      (R.objOf (e.hom.app (op (Spec (F.residueField y))) u_y)).iso ≪≫
      eqToIso (congrArg (t.app ⟨op (Spec (F.residueField y))⟩).toFunctor.obj hsnd)
  rw [StackPoints.ofObj_eq_quot_mk]
  have hq_mk := stackPointsMap_mk q (Spec (F.residueField y))
    (by exact ⟨F.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩)
    ((S_st.toSchPseudofunctor.map u_y.op.toLoc).toFunctor.obj sF)
  rw [hq_mk, StackPoints.ofScheme_eq_ofObj t (IsLocalRing.closedPoint κ)]
  have ht_mk := StackPoints.ofObj_eq_quot_mk
    ((t.app ⟨op η⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 η)))) (IsLocalRing.closedPoint κ)
  rw [ht_mk]
  apply Quot.sound
  let y₀ : η := IsLocalRing.closedPoint κ
  have hpt_sub : pF y = y₀ := Subsingleton.elim _ _
  let j_y : Spec (F.residueField y) ⟶ Spec (η.residueField y₀) :=
    Spec.map (pF.residueFieldMap y) ≫
      eqToHom (congrArg (fun z => Spec (η.residueField z)) hpt_sub)
  have hj_eq : u_y ≫ pF = j_y ≫ η.fromSpecResidueField y₀ := by
    dsimp only [j_y]
    rw [Category.assoc]
    have h1 := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField pF y).symm
    have h2 : eqToHom (congrArg (fun z => Spec (η.residueField z)) hpt_sub) ≫
        η.fromSpecResidueField y₀ = η.fromSpecResidueField (pF y) := by
      have h : ∀ (a b : η) (hab : a = b),
          eqToHom (congrArg (fun z => Spec (η.residueField z)) hab) ≫
            η.fromSpecResidueField b = η.fromSpecResidueField a := by
        rintro a _ rfl; simp
      exact h (pF y) y₀ hpt_sub
    rw [h2, ← h1]
  have hmap_id : (Y.toSchPseudofunctor.map
        (𝟙 (Spec (F.residueField y))).op.toLoc).toFunctor.obj
        ((q.app _).toFunctor.obj
          ((S_st.toSchPseudofunctor.map u_y.op.toLoc).toFunctor.obj sF)) ≅
      (q.app _).toFunctor.obj
        ((S_st.toSchPseudofunctor.map u_y.op.toLoc).toFunctor.obj sF) :=
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId _)).app _
  have ht_nat : (t.app ⟨op (Spec (F.residueField y))⟩).toFunctor.obj (schemePt (u_y ≫ pF)) ≅
      (Y.toSchPseudofunctor.map j_y.op.toLoc).toFunctor.obj
        ((Y.toSchPseudofunctor.map (η.fromSpecResidueField y₀).op.toLoc).toFunctor.obj
          ((t.app ⟨op η⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 η))))) := by
    have h1 : schemePt (u_y ≫ pF) =
        ((schemeStack η).toSchPseudofunctor.map j_y.op.toLoc).toFunctor.obj
          (schemePt (η.fromSpecResidueField y₀)) := by
      have hL := schemePt_eq_mk (T := η)
        (d := op (Spec (η.residueField y₀))) (η.fromSpecResidueField y₀)
      have hR := schemePt_eq_mk (T := η)
        (d := op (Spec (F.residueField y))) (j_y ≫ η.fromSpecResidueField y₀)
      have htmp : schemePt (j_y ≫ η.fromSpecResidueField y₀) =
          ((schemeStack η).toSchPseudofunctor.map j_y.op.toLoc).toFunctor.obj
            (schemePt (η.fromSpecResidueField y₀)) :=
        hR.trans (congrArg
          (fun x => ((schemeStack η).toSchPseudofunctor.map j_y.op.toLoc).toFunctor.obj x) hL.symm)
      exact (congrArg (fun f : Spec (F.residueField y) ⟶ η => schemePt f) hj_eq).trans htmp
    have h2 : schemePt (η.fromSpecResidueField y₀) =
        ((schemeStack η).toSchPseudofunctor.map (η.fromSpecResidueField y₀).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 η))) :=
      (schemePt_ext (Category.comp_id _).symm).trans
        ((schemePt_map (T := η) (η.fromSpecResidueField y₀).op (𝟙 η)).symm.trans
          (congrArg
            (fun x => ((schemeStack η).toSchPseudofunctor.map
              (η.fromSpecResidueField y₀).op.toLoc).toFunctor.obj x)
            (schemePt_eq_mk (T := η) (d := op η) (𝟙 η))))
    exact eqToIso (congrArg (t.app ⟨op (Spec (F.residueField y))⟩).toFunctor.obj h1) ≪≫
      (Cat.Hom.toNatIso (t.naturality j_y.op.toLoc)).app (schemePt (η.fromSpecResidueField y₀)) ≪≫
      (Y.toSchPseudofunctor.map j_y.op.toLoc).toFunctor.mapIso
        (eqToIso (congrArg (t.app ⟨op (Spec (η.residueField y₀))⟩).toFunctor.obj h2) ≪≫
          (Cat.Hom.toNatIso (t.naturality (η.fromSpecResidueField y₀).op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 η))))
  refine ⟨Spec (F.residueField y),
    ⟨F.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, j_y, ?_⟩
  exact ⟨hmap_id ≪≫ hq_iso ≪≫ ht_nat⟩

private lemma closure_singleton_eq_univ_of_isInducing
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Topology.IsInducing f) {a : α} {b : β}
    (hfab : f a = b) (hb : closure ({b} : Set β) = Set.univ) :
    closure (Set.singleton a) = Set.univ := by
  have h := hf.closure_eq_preimage_closure_image ({a} : Set α)
  rw [Set.image_singleton, hfab, hb, Set.preimage_univ] at h
  exact h

private lemma closure_ofScheme_genericPoint_eq_univ
    (M₂ : AlgSpace.{u})
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.obj)
    [IsIntegral B] (hjB_dense : DenseRange (Points.map jB))
    (V₀ : ClosedSubstack (HodgeAtoms.Stack.ofAlgSpace M₂))
    (rV : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of ↥(B.residueField (genericPoint B)))))
      V₀.toStack)
    (hrVfac :
      letI : V₀.objects.IsClosedUnderMapObj := V₀.isClosedUnderMapObj
      Nonempty (((show (schemeStack
            (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
          V₀.toStack.toSchPseudofunctor from rV) ≫
        (show V₀.toStack.toSchPseudofunctor ⟶
          (HodgeAtoms.Stack.ofAlgSpace M₂).toSchPseudofunctor from
          V₀.objects.ι)) ≅
        (show (schemeStack
            (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
          (HodgeAtoms.Stack.ofAlgSpace M₂).toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)))) :
    closure (Set.singleton (StackPoints.ofScheme rV
      (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B))))) = Set.univ := by
  let _ : V₀.objects.IsClosedUnderMapObj := V₀.isClosedUnderMapObj
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (HodgeAtoms.Stack.ofAlgSpace M₂)) :=
    dmFiniteTypeProperStacks.pointsTopology (HodgeAtoms.Stack.ofAlgSpace M₂)
  let _ : TopologicalSpace (Points M₂.obj) := Points.instTopologicalSpace M₂.obj
  let η : Scheme.{u} := Spec (CommRingCat.of ↥(B.residueField (genericPoint B)))
  let y₀ : η := IsLocalRing.closedPoint ↥(B.residueField (genericPoint B))
  let t : (schemeStack η).Hom (HodgeAtoms.Stack.ofAlgSpace M₂) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  let toStackPts : Points M₂.obj → StackPoints (HodgeAtoms.Stack.ofAlgSpace M₂) :=
    algSpaceToStackPoint M₂
  have hto_surj : Function.Surjective toStackPts := by
    intro z
    induction z using Quot.ind with
    | _ a => exact ⟨Points.mk ⟨a.S, a.isSpecOfField, a.x.down.as⟩, algSpaceToStackPoint_mk M₂ _⟩
  have hto_ofScheme : ∀ (U : Scheme.{u}) (u : yoneda.obj U ⟶ M₂.obj) (y : U),
      toStackPts (Points.map u (schemePoint U y)) =
        StackPoints.ofScheme
          (show (schemeStack U).Hom (HodgeAtoms.Stack.ofAlgSpace M₂) from
            HodgeAtoms.Stack.ofPresheafHom u)
          y := by
    intro U u y
    let L₀ : Scheme.{u} := Spec (U.residueField y)
    have hL₀ : IsSpecOfField L₀ := ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩
    rw [schemePoint_eq, Points.map_mk]
    have hlm : toStackPts (Points.mk ⟨L₀, hL₀, u.app (op L₀) (U.fromSpecResidueField y)⟩) =
        Quot.mk _ ⟨L₀, hL₀, ULift.up (Discrete.mk (u.app (op L₀) (U.fromSpecResidueField y)))⟩ :=
      algSpaceToStackPoint_mk M₂ _
    rw [hlm, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    have hmain := StackPoints.mk_eq_of_pullback_iso (X := HodgeAtoms.Stack.ofAlgSpace M₂)
      (x := ULift.up (Discrete.mk (u.app (op L₀) (U.fromSpecResidueField y))))
      (y := ((HodgeAtoms.Stack.ofAlgSpace M₂).toSchPseudofunctor.map
        (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (u.app (op U) (𝟙 U)))))
      hL₀ hL₀ hL₀ (𝟙 L₀) (𝟙 L₀) (eqToIso (by
        have h : u.app (op L₀) (U.fromSpecResidueField y) =
            M₂.obj.map (U.fromSpecResidueField y).op (u.app (op U) (𝟙 U)) := by
          have h0 := CategoryTheory.congr_fun (u.naturality (U.fromSpecResidueField y).op) (𝟙 U)
          change u.app (op L₀) (U.fromSpecResidueField y ≫ 𝟙 U) =
            M₂.obj.map (U.fromSpecResidueField y).op (u.app (op U) (𝟙 U)) at h0
          rwa [Category.comp_id] at h0
        exact congrArg (fun z => (ULift.up (Discrete.mk (M₂.obj.map (𝟙 L₀).op z)) :
          (HodgeAtoms.Stack.ofAlgSpace M₂).toSchPseudofunctor.obj ⟨op L₀⟩)) h))
    exact (StackPoints.mk_eq_quot_mk _).symm.trans (hmain.trans (StackPoints.mk_eq_quot_mk _))
  have hto_cont : Continuous toStackPts := by
    rw [continuous_iSup_dom]
    intro U
    rw [continuous_iSup_dom]
    intro u
    rw [continuous_coinduced_dom]
    have hfun : toStackPts ∘ (fun y : U => Points.map u (schemePoint U y)) =
        StackPoints.ofScheme
          (show (schemeStack U).Hom (HodgeAtoms.Stack.ofAlgSpace M₂) from
            HodgeAtoms.Stack.ofPresheafHom u) :=
      funext (hto_ofScheme U u)
    rw [hfun]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng
        (i := (show (schemeStack U).Hom (HodgeAtoms.Stack.ofAlgSpace M₂) from
          HodgeAtoms.Stack.ofPresheafHom u))
        continuous_coinduced_rng)
  have hgenM₂_pts : closure ({Points.map jB (schemePoint B (genericPoint B))} :
      Set (Points M₂.obj)) = Set.univ :=
    isGenericPoint_def.mp (genericChartImage jB hjB_dense)
  have hto_pt : toStackPts (Points.map jB (schemePoint B (genericPoint B))) =
      StackPoints.ofScheme t y₀ := by
    rw [hto_ofScheme, StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    let L₀ : Scheme.{u} := Spec (η.residueField y₀)
    let L_B : Scheme.{u} := Spec (B.residueField (genericPoint B))
    have hL₀ : IsSpecOfField L₀ := ⟨η.residueField y₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hLB : IsSpecOfField L_B :=
      ⟨B.residueField (genericPoint B), Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hmain := StackPoints.mk_eq_of_pullback_iso (X := HodgeAtoms.Stack.ofAlgSpace M₂)
      (x := ((HodgeAtoms.Stack.ofAlgSpace M₂).toSchPseudofunctor.map
        (B.fromSpecResidueField (genericPoint B)).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (jB.app (op B) (𝟙 B)))))
      (y := ((HodgeAtoms.Stack.ofAlgSpace M₂).toSchPseudofunctor.map
        (η.fromSpecResidueField y₀).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk
            ((yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op η) (𝟙 η)))))
      hLB hL₀ hL₀ (η.fromSpecResidueField y₀) (𝟙 L₀)
      (eqToIso (by
        have h1 : (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op η) (𝟙 η) =
            jB.app (op η) (B.fromSpecResidueField (genericPoint B)) := by
          change jB.app (op η) (𝟙 η ≫ B.fromSpecResidueField (genericPoint B)) = _
          rw [Category.id_comp]
        have h2 : M₂.obj.map (B.fromSpecResidueField (genericPoint B)).op
            (jB.app (op B) (𝟙 B)) =
            jB.app (op η) (B.fromSpecResidueField (genericPoint B)) := by
          have h := CategoryTheory.congr_fun
            (jB.naturality (B.fromSpecResidueField (genericPoint B)).op) (𝟙 B)
          change jB.app (op η) (B.fromSpecResidueField (genericPoint B) ≫ 𝟙 B) = _ at h
          rw [Category.comp_id] at h
          exact h.symm
        change ULift.up (Discrete.mk
            (M₂.obj.map (η.fromSpecResidueField y₀).op
              (M₂.obj.map (B.fromSpecResidueField (genericPoint B)).op
                (jB.app (op B) (𝟙 B))))) =
          ULift.up (Discrete.mk
            (M₂.obj.map (𝟙 L₀).op
              (M₂.obj.map (η.fromSpecResidueField y₀).op
                ((yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op η) (𝟙 η)))))
        rw [h1, h2, op_id, M₂.obj.map_id]
        rfl))
    exact (StackPoints.mk_eq_quot_mk _).symm.trans (hmain.trans (StackPoints.mk_eq_quot_mk _))
  have hgenM₂ : closure ({StackPoints.ofScheme t y₀} :
      Set (StackPoints (HodgeAtoms.Stack.ofAlgSpace M₂))) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    calc Set.univ
        = toStackPts '' Set.univ := (Set.image_univ_of_surjective hto_surj).symm
      _ = toStackPts '' closure {Points.map jB (schemePoint B (genericPoint B))} := by
            rw [hgenM₂_pts]
      _ ⊆ closure (toStackPts '' {Points.map jB (schemePoint B (genericPoint B))}) :=
            image_closure_subset_closure_image hto_cont
      _ = closure {StackPoints.ofScheme t y₀} := by
            rw [Set.image_singleton, hto_pt]
  rcases hrVfac with ⟨hVfac⟩
  let ιV : StackInGroupoids.Hom V₀.toStack (HodgeAtoms.Stack.ofAlgSpace M₂) := V₀.objects.ι
  have hmap_eq : stackPointsMap ιV = V₀.pointsMap := by
    funext p
    induction p using Quot.ind with
    | _ a =>
      obtain ⟨S, hS, x⟩ := a
      rw [stackPointsMap_mk ιV S hS x]
      rfl
  have hpt_img : V₀.pointsMap (StackPoints.ofScheme rV y₀) = StackPoints.ofScheme t y₀ := by
    rw [← hmap_eq]
    exact stackPointsMap_ofScheme_eq_of_iso rV ιV t hVfac y₀
  exact closure_singleton_eq_univ_of_isInducing
    (ClosedSubstack.pointsMap_embedding V₀).isInducing hpt_img hgenM₂

private lemma exists_lift_fromSpecResidueField_of_isClosedImmersion
    {T F : Scheme.{u}} (ιT : T ⟶ F) [AlgebraicGeometry.IsClosedImmersion ιT] (t₀ : T) :
    ∃ v : Spec (F.residueField (ιT t₀)) ⟶ T, v ≫ ιT = F.fromSpecResidueField (ιT t₀) := by
  have hsurj_stalk : Function.Surjective (ιT.residueFieldMap t₀).hom := by
    have : SurjectiveOnStalks ιT := inferInstance
    intro a
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨s, hs⟩ := this.stalkMap_surjective t₀ r
    refine ⟨IsLocalRing.residue _ s, ?_⟩
    exact (IsLocalRing.ResidueField.map_residue (ιT.stalkMap t₀).hom s).trans
      (congrArg (IsLocalRing.residue _) hs)
  have : IsIso (ιT.residueFieldMap t₀) :=
    AlgebraicGeometry.isIso_residueFieldMap_of_surjective ιT t₀ hsurj_stalk
  refine ⟨Spec.map (inv (ιT.residueFieldMap t₀)) ≫ T.fromSpecResidueField t₀, ?_⟩
  rw [Category.assoc]
  have h1 := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField ιT t₀).symm
  calc Spec.map (inv (ιT.residueFieldMap t₀)) ≫ T.fromSpecResidueField t₀ ≫ ιT
      = Spec.map (inv (ιT.residueFieldMap t₀)) ≫
          Spec.map (ιT.residueFieldMap t₀) ≫ F.fromSpecResidueField (ιT t₀) := by
        rw [h1]
    _ = Spec.map (ιT.residueFieldMap t₀ ≫ inv (ιT.residueFieldMap t₀)) ≫
          F.fromSpecResidueField (ιT t₀) := by
        rw [← Category.assoc, ← Spec.map_comp]
    _ = F.fromSpecResidueField (ιT t₀) := by
        simp

private lemma finiteEqResidue_closedSubscheme_range_eq_singleton
    {K : Type u} [Field K]
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (S₀ : StackOver (Spec (CommRingCat.of K)))
    (hS₀ : IsDeligneMumford S₀.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S₀ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S₀)
    (qStack : StackOver.Hom S₀ (StackOver.ofAlgSpace M₂))
    (t : (schemeStack (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor)
    (ht : t = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))
    (R : SpaceRep qStack.left t)
    (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (D : IntegralClosedSubstack S₀)
    (V₀ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂))
    (r : StackOver.Hom (D.W.toStackOver S₀) (V₀.W.toStackOver (StackOver.ofAlgSpace M₂)))
    (hr : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S₀ D)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M₂) V₀) r)
    (hfactor : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V₀.W.toStack.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
        (show D.W.toStack.toSchPseudofunctor ⟶ S₀.X.toSchPseudofunctor from
          (D.W.inclusionOver S₀).left) ≫
          (show S₀.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from qStack.left)))
    (x : F)
    (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S₀.X)
      (StackPoints.ofObj (X := S₀.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x)
      (Set.range D.W.pointsMap))
    (rV : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of ↥(B.residueField (genericPoint B)))))
      V₀.W.toStack)
    (hrVfac : Nonempty (((show (schemeStack
            (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from rV) ≫
        (show V₀.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
          (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
        (show (schemeStack
            (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from t)))
    (hdim : D.dimension = V₀.dimension)
    (T : Scheme.{u}) (ιT : T ⟶ F) [AlgebraicGeometry.IsClosedImmersion ιT]
    (hmem : ∀ (Z : Scheme.{u}) (u : Z ⟶ F),
      (∃ v : Z ⟶ T, v ≫ ιT = u) ↔
        D.W.objects.prop ⟨op Z⟩
          ((S₀.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
            (R.objOf (e.hom.app (op F) (𝟙 F))).fst)) :
    Set.range ιT = {x} := by
  classical
  let _ : D.W.objects.IsClosedUnderMapObj := D.W.isClosedUnderMapObj
  let _ : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points S₀.X) :=
    dmFiniteTypeProperStacks.pointsTopology S₀.X
  let sF : S₀.X.toSchPseudofunctor.obj ⟨op F⟩ := (R.objOf (e.hom.app (op F) (𝟙 F))).fst
  ext y
  constructor
  · intro hy
    obtain ⟨t₀, rfl⟩ := hy
    have hy_mem : D.W.objects.prop ⟨op (Spec (F.residueField (ιT t₀)))⟩
        ((S₀.X.toSchPseudofunctor.map
          (F.fromSpecResidueField (ιT t₀)).op.toLoc).toFunctor.obj sF) :=
      (hmem (Spec (F.residueField (ιT t₀))) (F.fromSpecResidueField (ιT t₀))).mp
        (exists_lift_fromSpecResidueField_of_isClosedImmersion ιT t₀)
    let ξ_y : StackPoints D.W.toStack :=
      Quot.mk _ ⟨Spec (F.residueField (ιT t₀)),
        ⟨F.residueField (ιT t₀), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ⟨_, hy_mem⟩⟩
    let ιD : StackInGroupoids.Hom D.W.toStack S₀.X :=
      (D.W.inclusionOver S₀).left
    have hξ_img : stackPointsMap ιD ξ_y = StackPoints.ofObj sF (ιT t₀) :=
      stackPointsMap_mk ιD _ _ _
    have hξ_r : stackPointsMap r.left ξ_y =
        StackPoints.ofScheme rV (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B))) :=
      stackPointsMap_eq_ofScheme_of_factor r.left ιD
        (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left
        (fun _ => {
          preimage := fun f => ObjectProperty.homMk f
          map_preimage := fun _ => rfl
          preimage_map := fun _ => rfl })
        qStack.left hfactor t rV (ht ▸ hrVfac) R F e (ιT t₀) ξ_y hξ_img
    have hgenV : closure (Set.singleton (StackPoints.ofScheme rV
        (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B))))) = Set.univ :=
      closure_ofScheme_genericPoint_eq_univ M₂.left B jB hjB_dense V₀.W rV (ht ▸ hrVfac)
    have hξ_gen : closure ({ξ_y} : Set (StackPoints D.W.toStack)) = Set.univ :=
      genericFibre_basisWeight_coarseDegreeResidueDegree_finiteEqResidue_D_genericPoint
        D V₀ r hr hdim rV hgenV ξ_y hξ_r
    have hcont_ι : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology S₀.X) (stackPointsMap ιD) := by
      obtain ⟨f, hfcont, hf⟩ := stackPoints_map_continuous ιD
      have hfeq : f = stackPointsMap ιD := by
        funext z
        induction z using Quot.ind with
        | _ a =>
          exact (hf a).trans (stackPointsMap_mk ιD a.S a.isSpecOfField a.x).symm
      rwa [hfeq] at hfcont
    have hrange_eq : Set.range (stackPointsMap ιD) = Set.range D.W.pointsMap := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        induction w using Quot.ind with
        | _ a => exact ⟨Quot.mk _ a, (stackPointsMap_mk ιD a.S a.isSpecOfField a.x).symm⟩
      · rintro ⟨w, rfl⟩
        induction w using Quot.ind with
        | _ a => exact ⟨Quot.mk _ a, stackPointsMap_mk ιD a.S a.isSpecOfField a.x⟩
    have hy_cl : closure {StackPoints.ofObj sF (ιT t₀)} =
        closure (Set.range D.W.pointsMap) := by
      rw [← hξ_img, ← hrange_eq]
      apply le_antisymm
      · exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self ξ_y))
      · calc closure (Set.range (stackPointsMap ιD))
            = closure (stackPointsMap ιD '' closure ({ξ_y} : Set (dmFiniteTypeProperStacks.points D.W.toStack))) := by
              have hgen_cast : closure ({ξ_y} : Set (dmFiniteTypeProperStacks.points D.W.toStack)) = Set.univ := hξ_gen
              rw [hgen_cast, Set.image_univ]
          _ ⊆ closure (closure (stackPointsMap ιD '' {ξ_y})) :=
              closure_mono (image_closure_subset_closure_image hcont_ι)
          _ = closure {stackPointsMap ιD ξ_y} := by
              rw [closure_closure]
              exact congrArg closure (Set.image_singleton (f := stackPointsMap ιD) (a := ξ_y))
    have hpts_eq : StackPoints.ofObj sF (ιT t₀) = StackPoints.ofObj sF x :=
      rationalCycleBasisT0 S₀ hS₀
        (StackPoints.ofObj sF x) (StackPoints.ofObj sF (ιT t₀))
        (hy_cl.trans ((congrArg closure hx.symm).trans closure_closure))
    have : Mono (B.fromSpecResidueField (genericPoint B)) :=
      mono_fromSpecResidueField B (genericPoint B)
    exact spaceRep_ofObj_injective M₂.left B jB (mono_of_openImmersion_presheaf jB hjB_open)
      qStack.left (B.fromSpecResidueField (genericPoint B)) t ht R F e hpts_eq
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    have hx_in : StackPoints.ofObj sF x ∈ Set.range D.W.pointsMap := by
      have h1 : StackPoints.ofObj sF x ∈ closure {StackPoints.ofObj sF x} :=
        subset_closure (Set.mem_singleton _)
      change closure {StackPoints.ofObj sF x} = Set.range D.W.pointsMap at hx
      rwa [hx] at h1
    obtain ⟨ξ, hξ⟩ := hx_in
    induction ξ using Quot.ind with
    | _ b =>
      have hx_prop : D.W.objects.prop ⟨op (Spec (F.residueField x))⟩
          ((S₀.X.toSchPseudofunctor.map
            (F.fromSpecResidueField x).op.toLoc).toFunctor.obj sF) := by
        apply ClosedSubstack.mem_of_points_eq D.W
          ⟨Spec (F.residueField x),
            ⟨F.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (S₀.X.toSchPseudofunctor.map
              (F.fromSpecResidueField x).op.toLoc).toFunctor.obj sF⟩
          ⟨b.S, b.isSpecOfField, b.x.obj⟩
          hξ.symm
          b.x.property
      obtain ⟨v, hv⟩ := (hmem (Spec (F.residueField x)) (F.fromSpecResidueField x)).mpr
        hx_prop
      exact Exists.intro (v (IsLocalRing.closedPoint (F.residueField x)))
        ((congrArg (fun k : Spec (F.residueField x) ⟶ F =>
          k (IsLocalRing.closedPoint (F.residueField x))) hv).trans
          (Scheme.fromSpecResidueField_apply x _))

private lemma finiteEqResidue_degree_of_base_eq
    {S Y : StackInGroupoids.{u}} {κ : Type u} [Field κ]
    (q : StackInGroupoids.Hom S Y)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of κ))) Y)
    (Q : SpaceRep q t) (T F : Scheme.{u}) (eT : yoneda.obj T ≅ Q.space)
    (ιT : T ⟶ F) (pF : F ⟶ Spec (CommRingCat.of κ)) (x : F)
    (hbase_eq : yoneda.preimage (eT.hom ≫ Q.toBase) = ιT ≫ pF)
    (hfin : IsFinite (ιT ≫ pF))
    (hrank : (ιT ≫ pF).finrank (IsLocalRing.closedPoint κ) = pF.residueDegree x) :
    finitePointFiberDegree q t = pF.residueDegree x := by
  have hQfin : IsFinite (yoneda.preimage (eT.hom ≫ Q.toBase)) := by
    rw [hbase_eq]
    exact hfin
  have hstep := finitePointFiberDegree_eq_of_finiteSpaceRep q t Q T eT hQfin
  rw [hbase_eq] at hstep
  exact hstep.trans hrank

/-- For the reduced-image factorisation `r : D ⟶ V₀` with `D` and `V₀` of the
same dimension, the finite point fibre degree of `r` at the generic field
point of `V₀` over the residue field of the generic point of `B` is the
residue degree of a codimension-one point `x` of the generic fibre projecting
to the generic point of `D`: the represented generic fibre restricted to `D`
is the residue field at `x`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree_finite_eq_residue"]
theorem genericFibre_basisWeight_coarseDegreeResidueDegree_finiteEqResidue {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (hq : IsProperMorphismDMStacks
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩ hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack))
    (D : {D : IntegralClosedSubstack νM₁.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V₀ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂))
    (r : StackOver.Hom (D.1.W.toStackOver νM₁.source)
      (V₀.W.toStackOver (StackOver.ofAlgSpace M₂)))
    (hr : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM₁.source D.1)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M₂) V₀) r)
    (hfactor : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V₀.W.toStack.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
        (show D.1.W.toStack.toSchPseudofunctor ⟶ νM₁.source.X.toSchPseudofunctor from
          (D.1.W.inclusionOver νM₁.source).left) ≫
          (show νM₁.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            ((show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack)).left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V₀.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
        {y | ∃ a : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₀.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (x : {x : F // Order.coheight x = 1})
    (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
      (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
      (Set.range D.1.W.pointsMap))
    (rV : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of ↥(B.residueField (genericPoint B)))))
      V₀.W.toStack)
    (hrVfac : Nonempty (((show (schemeStack
            (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from rV) ≫
        (show V₀.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
          (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
        (show (schemeStack
            (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))))
    (hdim : D.1.dimension = V₀.dimension) :
    finitePointFiberDegree r.left rV =
      (yoneda.preimage (e.hom ≫ R.toBase)).residueDegree x.1 := by
  classical
  let _ : D.1.W.objects.IsClosedUnderMapObj := D.1.W.isClosedUnderMapObj
  let _ : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.1.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points νM₁.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology νM₁.source.X
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let qStack : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₂) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from iν ≫ gStack
  let η : Scheme.{u} := Spec (CommRingCat.of ↥(B.residueField (genericPoint B)))
  let t : (schemeStack η).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  let pF : F ⟶ η := yoneda.preimage (e.hom ≫ R.toBase)
  have : IsProper pF := hF_proper
  -- Step 1: Compare `finitePointFiberDegree r.left rV` with the fibre degree of `D ⟶ M₂` at `t`.
  have hdeg_eq : finitePointFiberDegree r.left rV =
      finitePointFiberDegree
        (Pseudofunctor.StrongTrans.vcomp
          (show D.1.W.toStack.Hom νM₁.source.X from D.1.W.objects.ι)
          (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left)) t := by
    rw [finitePointFiberDegree_closedSubstack_inclusion V₀.W r rV]
    exact finitePointFiberDegree_isomorphic_maps_points hfactor hrVfac
  -- Step 2: Pull back `D.1.W` along `sF : F ⟶ νM₁.source` to get a closed subscheme `ιT : T ⟶ F`
  -- representing the fibre of `D.1.W ⟶ M₂` over `t`.
  obtain ⟨T, ιT, hci, Q, eT, hbase, hmem⟩ :=
    finiteEqResidue_closedSubstack_pullback D.1.W
      (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t R F e
  let _ : AlgebraicGeometry.IsClosedImmersion ιT := hci
  -- Step 3: `T` is reduced (generic fibre of an integral closed substack over an algebraic space).
  let _ : AlgebraicGeometry.IsReduced T :=
    finiteEqResidue_isReduced M₂ B jB hjB_open D.1 qStack Q T eT
  -- Step 4: The underlying set of `ιT` is the singleton `{x.1}`.
  have hrange : Set.range ιT = {x.1} :=
    finiteEqResidue_closedSubscheme_range_eq_singleton M₂ B jB hjB_open hjB_dense
      νM₁.source
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩
      qStack t rfl R F e D.1 V₀ r hr hfactor x.1 hx rV hrVfac hdim T ιT hmem
  -- Step 5: `{x.1}` is closed in `F` since it is the range of the closed immersion `ιT`.
  have hx_closed : IsClosed ({x.1} : Set F) := by
    rw [← hrange]
    exact ιT.isClosedEmbedding.isClosed_range
  -- Step 6: Apply the singleton reduced closed subscheme degree formula.
  obtain ⟨hfin, hrank⟩ :=
    finiteEqResidue_isFinite_and_finrank_eq_residueDegree pF hx_closed ιT hrange
  have hbase_eq : yoneda.preimage (eT.hom ≫ Q.toBase) = ιT ≫ pF := by
    apply yoneda.map_injective
    simp only [yoneda.map_preimage, hbase, pF, Functor.map_comp]
    rfl
  exact hdeg_eq.trans (finiteEqResidue_degree_of_base_eq
    (S := D.1.W.toStack)
    (Pseudofunctor.StrongTrans.vcomp
      (show D.1.W.toStack.Hom νM₁.source.X from D.1.W.objects.ι)
      (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left))
    t Q T F eT ιT pF x.1 hbase_eq hfin hrank)

end HodgeAtoms.Stack
