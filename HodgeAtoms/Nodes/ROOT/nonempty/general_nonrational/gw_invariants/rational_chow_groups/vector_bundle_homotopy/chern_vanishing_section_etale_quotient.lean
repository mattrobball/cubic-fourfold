module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_map_val_app.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.ShortExactQuasicoherent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.BigOperators.Fin
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.frame_open_cover
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_global_sections_pointwise_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import TauCeti.AlgebraicGeometry.Scheme.Opens
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentAffineChartOverLocality
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseShrink
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeOfIntRank
import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitVectGlueCocycle
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Opposite

private theorem sectionPivot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {n : ℕ} (s : Fin (n + 1) → M)
    (hs : Function.Bijective (fun a : Fin (n + 1) → R => ∑ i, a i • s i))
    (c : Fin (n + 1) → R) (k : Fin (n + 1)) (hk : IsUnit (c k)) :
    Function.Bijective (fun a : R × (Fin n → R) =>
      a.1 • (∑ i, c i • s i) + ∑ i, a.2 i • s (k.succAbove i)) := by
  let b (a : R × (Fin n → R)) := a.1 • s k + ∑ i, a.2 i • s (k.succAbove i)
  have hb : Function.Bijective b := by
    apply (Function.Bijective.of_comp_iff b
      (Fin.insertNthEquiv (fun _ => R) k).symm.bijective).mp
    have he : b ∘ (Fin.insertNthEquiv (fun _ => R) k).symm =
        (fun a : Fin (n + 1) → R => ∑ i, a i • s i) := by
      funext a
      rw [Fin.sum_univ_succAbove _ k]
      rfl
    exact he.symm ▸ hs
  let d (a : R × (Fin n → R)) : R × (Fin n → R) :=
    (a.1 * c k, fun i => a.1 * c (k.succAbove i) + a.2 i)
  have hd : Function.Bijective d := by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b'⟩ h
      have hxy : x = y := hk.mul_left_inj.mp (congrArg Prod.fst h)
      subst y
      have : a = b' := funext fun i =>
        add_left_cancel (show x * c (k.succAbove i) + a i = x * c (k.succAbove i) + b' i
          from congrFun (congrArg Prod.snd h) i)
      rw [this]
    · rintro ⟨x, a⟩
      obtain ⟨y, hy⟩ := hk.unit.mulRight.surjective x
      refine ⟨(y, fun i => a i - y * c (k.succAbove i)), Prod.ext ?_ ?_⟩
      · exact hy
      · exact funext fun i => add_sub_cancel _ _
  have he : (fun a : R × (Fin n → R) =>
      a.1 • (∑ i, c i • s i) + ∑ i, a.2 i • s (k.succAbove i)) = b ∘ d := by
    funext a
    rw [Fin.sum_univ_succAbove (fun i => c i • s i) k]
    simp only [Function.comp_apply, b, d, smul_add, Finset.smul_sum, smul_smul,
      add_smul, Finset.sum_add_distrib, add_assoc]
  rw [he]
  exact hb.comp hd

private theorem sectionQuotientBasis {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (v : M) (t : Fin n → M)
    (hb : Function.Bijective (fun a : R × (Fin n → R) =>
      a.1 • v + ∑ i, a.2 i • t i))
    (g : M →ₗ[R] N) (hg : Function.Surjective g)
    (he : Function.Exact (fun x : R => x • v) g) :
    Function.Bijective (fun a : Fin n → R => ∑ i, a i • g (t i)) := by
  let L := Fintype.linearCombination R t
  have hL (a : Fin n → R) : g (L a) = ∑ i, a i • g (t i) := by
    simp only [L, Fintype.linearCombination_apply, map_sum, map_smul]
  constructor
  · intro a b h
    dsimp only at h
    have hz : g (L a - L b) = 0 := by rw [map_sub, hL, hL, h, sub_self]
    obtain ⟨x, hx⟩ := (he _).mp hz
    have h' : (x, b) = ((0 : R), a) := by
      apply hb.1
      change x • v + L b = (0 : R) • v + L a
      rw [zero_smul, zero_add]
      exact (eq_sub_iff_add_eq.mp hx)
    exact (congrArg Prod.snd h').symm
  · intro y
    obtain ⟨m, rfl⟩ := hg y
    obtain ⟨⟨x, a⟩, rfl⟩ := hb.2 m
    refine ⟨a, ?_⟩
    change _ = g (x • v + L a)
    rw [map_add, he.apply_apply_eq_zero x, zero_add, hL]

section Site
variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {A M N : SheafOfModules.{u} R}

set_option backward.isDefEq.respectTransparency false in
private theorem sectionFrameRetraction (ξ : M.sections) (X : C)
    {n : ℕ} (t : Fin n → M.val.obj (op X))
    (ht : ∀ (Y : C) (i : Y ⟶ X), Function.Bijective
      (fun a : R.obj.obj (op Y) × (Fin n → R.obj.obj (op Y)) =>
        a.1 • ξ.eval (op Y) + ∑ k, a.2 k • (show M.val.obj (op Y) from M.val.map i.op (t k)))) :
    ∃ r : M.over X ⟶ (SheafOfModules.unit R).over X,
      (SheafOfModules.overFunctor R X).map (M.unitHomEquiv.symm ξ) ≫ r = 𝟙 _ := by
  let L (Y : C) (i : Y ⟶ X) :=
    (LinearMap.toSpanSingleton (R.obj.obj (op Y)) (M.val.obj (op Y)) (ξ.eval (op Y))).coprod
      (Fintype.linearCombination (R.obj.obj (op Y)) fun k => (show M.val.obj (op Y) from M.val.map i.op (t k)))
  let E (Y : C) (i : Y ⟶ X) := LinearEquiv.ofBijective (L Y i) (ht Y i)
  let π (Y : C) (i : Y ⟶ X) :=
    (LinearMap.fst (R.obj.obj (op Y)) (R.obj.obj (op Y)) (Fin n → R.obj.obj (op Y))).comp
      (E Y i).symm.toLinearMap
  have hπ (Y : C) (i : Y ⟶ X) (x : R.obj.obj (op Y)) (a : Fin n → R.obj.obj (op Y)) :
      π Y i (x • ξ.eval (op Y) + ∑ k, a k • (show M.val.obj (op Y) from M.val.map i.op (t k))) = x :=
    congrArg Prod.fst ((E Y i).symm_apply_apply (x, a))
  have hnat (Y Z : C) (i : Y ⟶ X) (j : Z ⟶ X) (f : Z ⟶ Y) (hf : f ≫ i = j)
      (m : M.val.obj (op Y)) :
      π Z j (M.val.map f.op m) = R.obj.map f.op (π Y i m) := by
    obtain ⟨⟨x, a⟩, rfl⟩ := (ht Y i).2 m
    dsimp only
    erw [hπ]
    have hh (k : Fin n) : M.val.map f.op ((show M.val.obj (op Y) from M.val.map i.op (t k))) = (show M.val.obj (op Z) from M.val.map j.op (t k)) := by
      subst j
      exact (M.val.map_comp_apply i.op f.op (t k)).symm
    have hm : M.val.map f.op (x • ξ.eval (op Y) + ∑ k, a k • (show M.val.obj (op Y) from M.val.map i.op (t k))) =
        R.obj.map f.op x • ξ.eval (op Z) +
          ∑ k, R.obj.map f.op (a k) • (show M.val.obj (op Z) from M.val.map j.op (t k)) := by
      let res : M.val.obj (op Y) →+ M.val.obj (op Z) := (M.val.map f.op).hom.toAddMonoidHom
      change res (_ + ∑ k, a k • (show M.val.obj (op Y) from M.val.map i.op (t k))) = _
      rw [map_add, map_sum res]
      exact congrArg₂ (· + ·)
        ((M.val.map_smul f.op x _).trans (congrArg (fun z : M.val.obj (op Z) => R.obj.map f.op x • z)
          (PresheafOfModules.sections_property ξ f.op)))
        (Finset.sum_congr rfl fun k _ => (M.val.map_smul f.op (a k) _).trans
          (congrArg (fun z : M.val.obj (op Z) => R.obj.map f.op (a k) • z) (hh k)))
    erw [hm]
    exact hπ Z j _ (fun k => R.obj.map f.op (a k))
  let r : M.over X ⟶ (SheafOfModules.unit R).over X :=
    ⟨{ app W := ModuleCat.ofHom (π W.unop.left W.unop.hom)
       naturality := by
         intro U V f
         ext m
         exact hnat _ _ _ _ f.unop.left (Over.w f.unop) m }⟩
  refine ⟨r, SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let y : R.obj.obj (op W.unop.left) := x
  change π W.unop.left W.unop.hom ((M.unitHomEquiv.symm ξ).val.app _ y) = y
  rw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
  simpa only [zero_smul, Finset.sum_const_zero, add_zero] using
    hπ W.unop.left W.unop.hom y (fun _ => 0)

private theorem sectionFrameSurjective [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (e : A ≅ SheafOfModules.unit R) (ξ : M.sections) (g : M ⟶ N)
    (w : (e.hom ≫ M.unitHomEquiv.symm ξ) ≫ g = 0)
    (h : (ShortComplex.mk (e.hom ≫ M.unitHomEquiv.symm ξ) g w).ShortExact)
    (X : C) [HasSheafify (J.over X) AddCommGrpCat.{u}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {n : ℕ} (t : Fin n → M.val.obj (op X))
    (ht : ∀ (Y : C) (i : Y ⟶ X), Function.Bijective
      (fun a : R.obj.obj (op Y) × (Fin n → R.obj.obj (op Y)) =>
        a.1 • ξ.eval (op Y) + ∑ k, a.2 k • (show M.val.obj (op Y) from M.val.map i.op (t k)))) :
    ∀ (Y : C) (_ : Y ⟶ X), Function.Surjective (g.val.app (op Y)) := by
  let P := SheafOfModules.overFunctor.{u} R X
  let : P.Additive := ⟨by intros; ext W; rfl⟩
  let : PreservesFiniteLimits P :=
    Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits X
  let : PreservesFiniteColimits P :=
    Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits X
  obtain ⟨r, hr⟩ := sectionFrameRetraction ξ X t ht
  have hr' : P.map (e.hom ≫ M.unitHomEquiv.symm ξ) ≫ (r ≫ P.map e.inv) = 𝟙 _ := by
    change P.map (M.unitHomEquiv.symm ξ) ≫ r = 𝟙 _ at hr
    rw [P.map_comp, Category.assoc, ← Category.assoc _ r, hr, Category.id_comp,
      ← P.map_comp, e.hom_inv_id, P.map_id]
  have hp := h.map_of_exact P
  let s := ShortComplex.Splitting.ofExactOfRetraction _ hp.exact
    (r ≫ P.map e.inv) hr' hp.epi_g
  intro Y i y
  let W := op (Over.mk i)
  refine ⟨s.s.val.app W y, ?_⟩
  exact congrArg (fun k : N.over X ⟶ N.over X => k.val.app W y) s.s_g

private theorem sectionExactMultiples [Balanced (SheafOfModules.{u} R)]
    (e : A ≅ SheafOfModules.unit R) (ξ : M.sections) (g : M ⟶ N)
    (w : (e.hom ≫ M.unitHomEquiv.symm ξ) ≫ g = 0)
    (h : (ShortComplex.mk (e.hom ≫ M.unitHomEquiv.symm ξ) g w).ShortExact)
    (Z : C) : Function.Exact (fun x : R.obj.obj (op Z) => x • ξ.eval (op Z))
      (g.val.app (op Z)) := by
  intro y
  refine (Stacks.SheafOfModules.exact_val_app_of_shortExact h (op Z) y).trans ?_
  have hf (x : A.val.obj (op Z)) : (e.hom ≫ M.unitHomEquiv.symm ξ).val.app (op Z) x =
      (show R.obj.obj (op Z) from e.hom.val.app (op Z) x) • ξ.eval (op Z) :=
    TauCeti.SheafOfModules.unitHomEquiv_symm_val_app ξ (op Z) (e.hom.val.app (op Z) x)
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.hom.val.app (op Z) x, (hf x).symm.trans hx⟩
  · rintro ⟨r, hr⟩
    refine ⟨e.inv.val.app (op Z) r, (hf _).trans ?_⟩
    have h' : (show R.obj.obj (op Z) from e.hom.val.app (op Z) (e.inv.val.app (op Z) r)) = r :=
      congrArg (fun f : SheafOfModules.unit R ⟶ SheafOfModules.unit R => f.val.app (op Z) r)
        e.inv_hom_id
    exact (congrArg (fun x : R.obj.obj (op Z) => x • ξ.eval (op Z)) h').trans hr

end Site

set_option backward.isDefEq.respectTransparency false in
private theorem sectionPivotOnSlice {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{u} R} (ξ : M.sections)
    {X W : C} (j : W ⟶ X) {n : ℕ} (s : Fin (n + 1) → M.val.obj (op X))
    (hs : ∀ (Y : C) (i : Y ⟶ X), Function.Bijective
      (fun a : Fin (n + 1) → R.obj.obj (op Y) =>
        ∑ k, a k • (show M.val.obj (op Y) from M.val.map i.op (s k))))
    (c : Fin (n + 1) → R.obj.obj (op X)) (hc : ξ.eval (op X) = ∑ k, c k • s k)
    (k : Fin (n + 1)) (hk : IsUnit (R.obj.map j.op (c k))) :
    ∃ t : Fin n → M.val.obj (op W), ∀ (Y : C) (i : Y ⟶ W), Function.Bijective
      (fun a : R.obj.obj (op Y) × (Fin n → R.obj.obj (op Y)) =>
        a.1 • ξ.eval (op Y) + ∑ l, a.2 l • (show M.val.obj (op Y) from M.val.map i.op (t l))) := by
  refine ⟨fun l => M.val.map j.op (s (k.succAbove l)), fun Y i => ?_⟩
  let p := i ≫ j
  let d : Fin (n + 1) → R.obj.obj (op Y) := fun l => R.obj.map p.op (c l)
  let b : Fin (n + 1) → M.val.obj (op Y) := fun l => M.val.map p.op (s l)
  have hd : IsUnit (d k) := by
    change IsUnit (R.obj.map (j.op ≫ i.op) (c k))
    rw [R.obj.map_comp]
    exact hk.map (R.obj.map i.op).hom
  have he : ξ.eval (op Y) = ∑ l, d l • b l := by
    let res : M.val.obj (op X) →+ M.val.obj (op Y) := (M.val.map p.op).hom.toAddMonoidHom
    have hres : res (ξ.eval (op X)) = ξ.eval (op Y) := PresheafOfModules.sections_property ξ p.op
    rw [← hres, hc, map_sum]
    exact Finset.sum_congr rfl fun l _ => M.val.map_smul p.op (c l) (s l)
  have hb (l : Fin n) : (show M.val.obj (op Y) from
      M.val.map i.op (M.val.map j.op (s (k.succAbove l)))) = b (k.succAbove l) :=
    (M.val.map_comp_apply j.op i.op _).symm
  simp only [he, hb]
  exact sectionPivot b (hs Y p) d k hd

section Chart
attribute [local instance] CategoryTheory.uliftCategory
variable {Y : StackInGroupoids.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem sectionFrameToEtale (F : StackFiniteLocallyFreeModule Y)
    {n : ℕ} (X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier X))
    (hs : Function.Bijective (fun a : Fin n → globalFunctions X.V.obj => ∑ i, a i • s i)) :
    Function.Bijective (fun a : Fin n → (structureSheaf Y.toSchPseudofunctor).obj.obj (op X) =>
      ∑ i, a i • stackFiniteLocallyFree_toEtaleSection F (op X) (s i)) := by
  let η := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  have : IsIso η := isIso_toSheafify _ (structurePresheaf_isSheaf Y)
  let ρ : globalFunctions X.V.obj → (structureSheaf Y.toSchPseudofunctor).obj.obj (op X) :=
    (η.app (op X)).hom
  have hρ : Function.Bijective ρ := ConcreteCategory.bijective_of_isIso (η.app (op X))
  let φ := AddMonoidHom.mk' (stackFiniteLocallyFree_toEtaleSection F (op X))
    (stackFiniteLocallyFree_toEtaleSection_add F (op X))
  have hφ : Function.Bijective φ := stackFiniteLocallyFree_toEtaleSection_bijective F (op X)
  apply (Function.Bijective.of_comp_iff _
    (Function.Bijective.piMap (ι := Fin n) (f := fun _ => ρ) (fun _ => hρ))).mp
  have he (a : Fin n → globalFunctions X.V.obj) :
      (∑ i, ρ (a i) • stackFiniteLocallyFree_toEtaleSection F (op X) (s i)) =
        φ (∑ i, a i • s i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (stackFiniteLocallyFree_toEtaleSection_smul F (op X) (a i) (s i)).symm
  change Function.Bijective (fun a : Fin n → globalFunctions X.V.obj =>
    ∑ i, ρ (a i) • stackFiniteLocallyFree_toEtaleSection F (op X) (s i))
  simp only [he]
  exact hφ.comp hs

set_option backward.isDefEq.respectTransparency false in
private theorem sectionFrameOnChart (F : StackFiniteLocallyFreeModule Y) (r : ℕ)
    (hF : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) (p : U) :
    let G := zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha
    let M := stackFiniteLocallyFree_toEtale F
    ∃ (V : U.Opens) (_ : p ∈ V) (s : Fin r → M.val.obj (op (G.obj V))),
      ∀ (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (i : Z ⟶ G.obj V),
        Function.Bijective (fun b : Fin r → (structureSheaf Y.toSchPseudofunctor).obj.obj (op Z) =>
          ∑ k, b k • (show M.val.obj (op Z) from M.val.map i.op (s k))) := by
  intro G M
  obtain ⟨𝒰, h𝒰⟩ := frame_open_cover (F.pullback (schemePointObject a)) r
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ r).mpr (hF _))
  obtain ⟨j, q, hq⟩ := 𝒰.exists_eq p
  obtain ⟨I, hI, hcard, e⟩ := h𝒰 j
  let := Fintype.ofFinite I
  obtain ⟨t, ht⟩ := sections_from_frame F r U a ha (𝒰.X j) (𝒰.f j) (𝒰.map_prop j) I hI
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hcard)) e
  let V := (𝒰.f j).opensRange
  let X := atlasOpenChart U a ha (𝒰.X j) (𝒰.f j) (𝒰.map_prop j)
  have hV : G.obj V = atlasOpenChart U a ha V V.ι inferInstance :=
    zariskiRestrictionSiteFunctor_obj_atlasOpenChart U a ha V
  let m : G.obj V ⟶ X := eqToHom hV ≫
    atlasOpenChartHom U a ha (𝒰.f j).isoOpensRange.inv (𝒰.f j).isoOpensRange_inv_comp
  let b : Fin r → M.val.obj (op X) := fun k => stackFiniteLocallyFree_toEtaleSection F (op X) (t k)
  refine ⟨V, ⟨q, hq⟩, fun k => M.val.map m.op (b k), fun Z i => ?_⟩
  let f := i ≫ m
  let v := fun k => etaleGlobalSectionsRestrict F.carrier f (t k)
  have hv := etaleGlobalSections_combination_bijective F Z v
    (fun z => ht ((NatTrans.mapElements f.φ.hom).obj z) _ (etaleSiteHomToCoGroth f z))
  have he (k : Fin r) : (show M.val.obj (op Z) from M.val.map i.op (M.val.map m.op (b k))) =
      stackFiniteLocallyFree_toEtaleSection F (op Z) (v k) :=
    (M.val.map_comp_apply m.op i.op (b k)).symm.trans
      (stackFiniteLocallyFree_toEtaleSection_naturality F f.op (t k)).symm
  simp only [he]
  exact sectionFrameToEtale F Z v hv

end Chart

set_option backward.isDefEq.respectTransparency false in
private theorem sectionAdaptedFrame {B : Scheme.{u}} (Y : StackOver B)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (n : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = n + 1)
    (hlf : (stackFiniteLocallyFree_toEtale F).IsLocallyFree)
    (ξ : (stackFiniteLocallyFree_toEtale F).sections)
    (hξ : IsNowhereVanishing ⟨Y, hY⟩ ⟨stackFiniteLocallyFree_toEtale F, hlf⟩ ξ)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Y.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) (p : U) :
    let G := zariskiRestrictionSiteFunctor Y.X.toSchPseudofunctor U a ha
    let M := stackFiniteLocallyFree_toEtale F
    let R := structureSheaf Y.X.toSchPseudofunctor
    ∃ (W : U.Opens) (_ : p ∈ W) (t : Fin n → M.val.obj (op (G.obj W))),
      ∀ (Z : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (i : Z ⟶ G.obj W),
        Function.Bijective (fun b : R.obj.obj (op Z) × (Fin n → R.obj.obj (op Z)) =>
          b.1 • ξ.eval (op Z) + ∑ k, b.2 k • (show M.val.obj (op Z) from M.val.map i.op (t k))) := by
  intro G M R
  obtain ⟨V, hpV, s, hs⟩ := sectionFrameOnChart F (n + 1) hF U a ha p
  let X := G.obj V
  obtain ⟨b, hb⟩ := (hs X (𝟙 X)).2 (ξ.eval (op X))
  let ρ : U.ringCatSheaf.obj.obj (op V) →+* R.obj.obj (op X) :=
    zariskiRestrictionRingHom Y.X.toSchPseudofunctor U a ha (op V)
  have hρ : Function.Bijective ρ := zariskiRestrictionRingHom_bijective U a ha V
  choose c hc using fun l => hρ.2 (b l)
  have hb' : ξ.eval (op X) = ∑ k, ρ (c k) • s k := by
    refine hb.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [hc]
    exact congrArg (fun m : M.val.obj (op X) => b k • m)
      (ConcreteCategory.congr_hom (M.val.map_id (op X)) (s k))
  let D := (zariskiRestriction Y.X.toSchPseudofunctor U a ha).obj M
  let t : Fin (n + 1) → D.val.obj (op V) := s
  let j := homOfLE (le_top : V ≤ ⊤)
  have he : D.val.map j.op (ξ.eval (op (G.obj ⊤))) = ∑ k, c k • t k := by
    refine (zariskiRestriction_res U a ha M j _).trans ?_
    refine (PresheafOfModules.sections_property ξ (G.map j).op).trans ?_
    exact hb'.trans (Finset.sum_congr rfl fun k _ => (zariskiRestriction_smul U a ha M V (c k) (t k)).symm)
  obtain ⟨k, hk⟩ := hξ.exists_unit_germ U a ha p V hpV c t he
  let W := U.basicOpen (show Γ(U, V) from c k)
  let i : W ⟶ V := homOfLE (U.basicOpen_le _)
  refine ⟨W, (U.mem_basicOpen _ p hpV).mpr hk, ?_⟩
  apply sectionPivotOnSlice ξ (G.map i) s hs (fun l => ρ (c l)) hb' k
  have hu : IsUnit (U.ringCatSheaf.obj.map i.op (c k)) :=
    U.isUnit_res_of_le_basicOpen (show Γ(U, V) from c k) le_rfl
  have hn : R.obj.map (G.map i).op (ρ (c k)) =
      zariskiRestrictionRingHom Y.X.toSchPseudofunctor U a ha (op W)
        (U.ringCatSheaf.obj.map i.op (c k)) :=
    zariskiRestrictionRingHom_naturality Y.X.toSchPseudofunctor U a ha i.op (c k)
  rw [hn]
  exact hu.map _

private theorem sectionBasisSmall {U : Scheme.{u}} (N : SheafOfModules.{u + 1} U.ringCatSheaf)
    (n : ℕ) (W : U → U.Opens) (hW : ∀ p, p ∈ W p)
    (s : ∀ p, Fin n → N.val.obj (op (W p)))
    (hs : ∀ (p : U) (V : U.Opens) (i : V ⟶ W p),
      Function.Bijective (fun a : Fin n → U.ringCatSheaf.obj.obj (op V) =>
        ∑ k, a k • (show N.val.obj (op V) from N.val.map i.op (s p k)))) :
    ∀ V : U.Opensᵒᵖ, Small.{u} (N.val.obj V) := by
  intro V
  let D (p : U) := V.unop ⊓ W p
  let j (p : U) : D p ⟶ V.unop := homOfLE inf_le_left
  have hD : Sieve.ofArrows D j ∈ Opens.grothendieckTopology U V.unop :=
    fun p hp => ⟨D p, j p, Sieve.ofArrows_mk D j p, hp, hW p⟩
  have : ∀ p : U, Small.{u} (N.val.obj (op (D p))) := fun p =>
    small_of_surjective (hs p (D p) (homOfLE inf_le_right)).2
  let restrict : N.val.obj V → ∀ p, N.val.obj (op (D p)) :=
    fun x p => N.val.map (j p).op x
  exact small_of_injective (f := restrict) fun x y h =>
    Stacks.SheafOfModules.eq_of_forall_ofArrows N D j hD x y (congrFun h)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionBasisShrink {U : Scheme.{u}} (N : SheafOfModules.{u + 1} U.ringCatSheaf)
    [∀ V, Small.{u} (N.val.obj V)] (n : ℕ) (W : U.Opens)
    (s : Fin n → N.val.obj (op W))
    (hs : ∀ (V : U.Opens) (i : V ⟶ W),
      Function.Bijective (fun a : Fin n → U.ringCatSheaf.obj.obj (op V) =>
        ∑ k, a k • (show N.val.obj (op V) from N.val.map i.op (s k)))) :
    Nonempty (SheafOfModules.free (R := U.ringCatSheaf.over W) (ULift.{u} (Fin n)) ≅
      (Stacks.SheafOfModules.shrinkSame.{u, u + 1} N).over W) := by
  let P := Stacks.SheafOfModules.shrinkSame.{u, u + 1} N
  let ρ (V : U.Opensᵒᵖ) := RingHom.id (U.ringCatSheaf.obj.obj V)
  let E (V : U.Opens) : P.val.obj (op V) ≃ₗ[U.ringCatSheaf.obj.obj (op V)] N.val.obj (op V) :=
    { toEquiv := Stacks.PresheafOfModules.shrinkEquiv.{u} (R₀ := U.ringCatSheaf.obj) ρ N.val (op V)
      map_add' := Stacks.PresheafOfModules.shrinkEquiv_add.{u} (R₀ := U.ringCatSheaf.obj) ρ N.val (op V)
      map_smul' := Stacks.PresheafOfModules.shrinkEquiv_smul.{u} (R₀ := U.ringCatSheaf.obj) ρ N.val (op V) }
  let t (k : ULift.{u} (Fin n)) := (E W).symm (s k.down)
  suffices h : ∀ ⦃V : U.Opens⦄ (i : V ⟶ W),
      Function.Bijective (Stacks.SheafOfModules.combSections P t i) by
    obtain ⟨e⟩ := Stacks.SheafOfModules.nonempty_over_iso_free_of_combSections_bijective
      (X := U.carrier) P t h
    exact ⟨e.symm⟩
  intro V i
  have ht (k : ULift.{u} (Fin n)) : E V (P.val.map i.op (t k)) =
      N.val.map i.op (s k.down) := by
    have h : E V (P.val.map i.op (t k)) = N.val.map i.op (E W (t k)) :=
      Stacks.PresheafOfModules.shrinkEquiv_map.{u} (R₀ := U.ringCatSheaf.obj)
        ρ (fun _ _ => rfl) N.val i.op (t k)
    rw [h, show E W (t k) = s k.down from (E W).apply_symm_apply _]
  let R := U.ringCatSheaf.obj.obj (op V)
  let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
  let L (a : Fin n → R) := ∑ k, a k • (show N.val.obj (op V) from N.val.map i.op (s k))
  have hL : Function.Bijective L := hs V i
  have he : (E V) ∘ Stacks.SheafOfModules.combSections P t i =
      L ∘ (e.arrowCongr (Equiv.refl R)) := by
    funext a
    change E V (∑ k, a k • (show P.val.obj (op V) from P.val.map i.op (t k))) =
      ∑ k, a (ULift.up k) • (show N.val.obj (op V) from N.val.map i.op (s k))
    rw [map_sum, ← e.sum_comp (fun k => a (ULift.up k) •
      (show N.val.obj (op V) from N.val.map i.op (s k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ht]
    rfl
  apply (Function.Bijective.of_comp_iff' (E V).bijective _).mp
  rw [he]
  exact hL.comp (e.arrowCongr (Equiv.refl R)).bijective

private theorem sectionBasisBundle {U : Scheme.{u}} (N : SheafOfModules.{u + 1} U.ringCatSheaf)
    (n : ℕ) (W : U → U.Opens) (hW : ∀ p, p ∈ W p)
    (s : ∀ p, Fin n → N.val.obj (op (W p)))
    (hs : ∀ (p : U) (V : U.Opens) (i : V ⟶ W p),
      Function.Bijective (fun a : Fin n → U.ringCatSheaf.obj.obj (op V) =>
        ∑ k, a k • (show N.val.obj (op V) from N.val.map i.op (s p k)))) :
    ∃ E : FiniteLocallyFreeSheaf U, (∀ p, E.rank p = n) ∧
      Nonempty (Stacks.SheafOfModules.uliftFunctor.{u, u, u, u, u + 1}.obj E.obj ≅ N) := by
  have : ∀ V, Small.{u} (N.val.obj V) := sectionBasisSmall N n W hW s hs
  let P : U.Modules := Stacks.SheafOfModules.shrinkSame.{u, u + 1} N
  have hcov : (Opens.grothendieckTopology U).CoversTop W :=
    (Opens.coversTop_iff U W).mpr (eq_top_iff.mpr fun p _ =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hW p⟩)
  let e (p : U) : SheafOfModules.free (R := U.ringCatSheaf.over (W p)) (ULift.{u} (Fin n)) ≅
      P.over (W p) := (sectionBasisShrink N n (W p) (s p) (hs p)).some
  let q : P.LocalGeneratorsData.{u} :=
    { I := U
      X := W
      coversTop := hcov
      generators p := Stacks.SheafOfModules.GeneratingSections.ofIsoFree (e p) }
  have hπ (p : U) : IsIso (q.generators p).π := by
    change IsIso (Stacks.SheafOfModules.GeneratingSections.ofIsoFree (e p)).π
    rw [Stacks.SheafOfModules.GeneratingSections.ofIsoFree_π]
    exact Iso.isIso_hom (e p)
  have hP : Scheme.Modules.isFiniteLocallyFree U P :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (R := U.sheaf) P).mpr
      ⟨q, ⟨hπ⟩, ⟨fun _ => ⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩⟩⟩
  let E : FiniteLocallyFreeSheaf U := ⟨P, hP⟩
  refine ⟨E, fun p => ?_, ⟨Stacks.SheafOfModules.uliftShrinkIso.{u, u + 1} N⟩⟩
  have := hπ p
  exact (E.rank_apply_eq_natCard (hW p) (q.generators p)).trans
    ((Nat.card_ulift (Fin n)).trans (Nat.card_fin n))

set_option backward.isDefEq.respectTransparency false in
private theorem sectionChartQuotient {Y : StackInGroupoids.{u}}
    {A M N : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    (e : A ≅ SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor))
    (ξ : M.sections) (g : M ⟶ N)
    (w : (e.hom ≫ M.unitHomEquiv.symm ξ) ≫ g = 0)
    (h : (ShortComplex.mk (e.hom ≫ M.unitHomEquiv.symm ξ) g w).ShortExact)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (n : ℕ) (W : U → U.Opens) (hW : ∀ p, p ∈ W p) :
    let G := zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha
    let R := zariskiRestriction Y.toSchPseudofunctor U a ha
    let O := structureSheaf Y.toSchPseudofunctor
    ∀ (t : ∀ p, Fin n → M.val.obj (op (G.obj (W p)))),
      (∀ (p : U) (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (i : Z ⟶ G.obj (W p)),
        Function.Bijective (fun b : O.obj.obj (op Z) × (Fin n → O.obj.obj (op Z)) =>
          b.1 • ξ.eval (op Z) + ∑ k, b.2 k • (show M.val.obj (op Z) from M.val.map i.op (t p k)))) →
      (∃ E : FiniteLocallyFreeSheaf U, (∀ p, E.rank p = n) ∧
        Nonempty (Stacks.SheafOfModules.uliftFunctor.{u, u, u, u, u + 1}.obj E.obj ≅ R.obj N)) ∧
      Epi (R.map g) := by
  intro G R O t ht
  have hsur (p : U) (V : U.Opens) (i : V ⟶ W p) :
      Function.Surjective (g.val.app (op (G.obj V))) :=
    sectionFrameSurjective e ξ g w h (G.obj (W p)) (t p) (ht p) (G.obj V) (G.map i)
  constructor
  · let s : ∀ p, Fin n → (R.obj N).val.obj (op (W p)) :=
      fun p k => g.val.app (op (G.obj (W p))) (t p k)
    refine sectionBasisBundle (R.obj N) n W hW s ?_
    intro p V i
    let Z := G.obj V
    let v : Fin n → M.val.obj (op Z) := fun k => M.val.map (G.map i).op (t p k)
    have hb := sectionQuotientBasis (ξ.eval (op Z)) v (ht p Z (G.map i))
      (g.val.app (op Z)).hom (hsur p V i) (sectionExactMultiples e ξ g w h Z)
    let ρ : U.ringCatSheaf.obj.obj (op V) →+* O.obj.obj (op Z) :=
      zariskiRestrictionRingHom Y.toSchPseudofunctor U a ha (op V)
    have hρ : Function.Bijective ρ := zariskiRestrictionRingHom_bijective U a ha V
    have hv (k : Fin n) : (show (R.obj N).val.obj (op V) from (R.obj N).val.map i.op (s p k)) =
        g.val.app (op Z) (v k) :=
      (zariskiRestriction_res U a ha N i (s p k)).trans
        (PresheafOfModules.naturality_apply g.val (G.map i).op (t p k)).symm
    have hfun : (fun b : Fin n → U.ringCatSheaf.obj.obj (op V) =>
        ∑ k, b k • (show (R.obj N).val.obj (op V) from (R.obj N).val.map i.op (s p k))) =
        (fun b : Fin n → U.ringCatSheaf.obj.obj (op V) =>
          ∑ k, ρ (b k) • (g.val.app (op Z)).hom (v k)) := by
      funext b
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (zariskiRestriction_smul U a ha N V (b k) ((R.obj N).val.map i.op (s p k))).trans
        (congrArg (fun m : N.val.obj (op Z) => ρ (b k) • m) (hv k))
    rw [hfun]
    exact hb.comp (Function.Bijective.piMap (ι := Fin n) (f := fun _ => ρ) (fun _ => hρ))
  · apply Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective
    constructor
    intro V y p hp
    let D := V ⊓ W p
    let j : D ⟶ V := homOfLE inf_le_left
    refine ⟨D, j, ?_, hp, hW p⟩
    obtain ⟨x, hx⟩ := hsur p D (homOfLE inf_le_right) ((R.obj N).val.map j.op y)
    exact ⟨x, (zariskiRestriction_map_val_app Y.toSchPseudofunctor U a ha g (op D) x).trans hx⟩

/-- The quotient of the small étale restriction of `F` by the trivial line subbundle spanned by
the nowhere-vanishing section `ξ`: a sheaf `G` on the small étale site making
`𝒪_Y → F → G` short exact, where the first map is the morphism induced by `ξ` (transported
along an isomorphism from the small étale restriction of the trivial rank-one module to the
unit structure sheaf, under the identification of maps out of the unit structure sheaf with
sections), whose Zariski restriction to every étale chart `U → Y` is the cokernel of the
restricted `ξ`-induced map and is finite locally free of constant rank `r - 1` on `U`. -/
@[blueprint "chern_vanishing_section_etale_quotient"]
theorem chernVanishingSectionEtaleQuotient
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hlf : (stackFiniteLocallyFree_toEtale F).IsLocallyFree)
    (ξ : (stackFiniteLocallyFree_toEtale F).sections)
    (hξ : IsNowhereVanishing ⟨Y, hY⟩ ⟨stackFiniteLocallyFree_toEtale F, hlf⟩ ξ)
    (hr : 1 ≤ r) :
    ∃ (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X) ⟶
        stackFiniteLocallyFree_toEtale F)
      (g : stackFiniteLocallyFree_toEtale F ⟶ G)
      (w : f ≫ g = 0),
      (∃ e : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X) ≅
          SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor),
        f = e.hom ≫
          (SheafOfModules.unitHomEquiv (stackFiniteLocallyFree_toEtale F)).symm ξ) ∧
      (ShortComplex.mk f g w).ShortExact ∧
      ∀ (U : Scheme.{u})
        (u : (schemeStack U).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor)
        (hu : IsRepresentableWith (HoldsViaSome @Etale) u),
        ∃ (GU : FiniteLocallyFreeSheaf U),
          (∀ p : U, GU.rank p = r - 1) ∧
          Nonempty (Stacks.SheafOfModules.uliftFunctor.{u, u, u, u, u + 1}.obj GU.obj ≅
            (zariskiRestriction Y.X.toSchPseudofunctor U u hu).obj G) ∧
          ∃ (wU : (zariskiRestriction Y.X.toSchPseudofunctor U u hu).map f ≫
              (zariskiRestriction Y.X.toSchPseudofunctor U u hu).map g = 0),
            (ShortComplex.mk
              ((zariskiRestriction Y.X.toSchPseudofunctor U u hu).map f)
              ((zariskiRestriction Y.X.toSchPseudofunctor U u hu).map g) wU).ShortExact ∧
            Nonempty (IsColimit (CokernelCofork.ofπ
              ((zariskiRestriction Y.X.toSchPseudofunctor U u hu).map g) wU)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r.pred, (Nat.succ_pred_eq_of_pos hr).symm⟩
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Y.X)
  let f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X) ⟶
      stackFiniteLocallyFree_toEtale F :=
    e.hom ≫ (SheafOfModules.unitHomEquiv (stackFiniteLocallyFree_toEtale F)).symm ξ
  have frames := sectionAdaptedFrame Y hY F n hF hlf ξ hξ
  have hfmono : Mono f := by
    obtain ⟨T, a, ha, hsur⟩ := hY.1.exists_etale_atlas
    choose W hW t ht using frames T a ha
    let D (p : ULift.{u + 1} T) : Scheme.{u} := W p.down
    have hcov := atlas_open_charts_coversTop hY.1 T a ha hsur (ULift.{u + 1} T)
      D (fun p => (W p.down).ι) (fun _ => inferInstance)
      (fun p => ⟨ULift.up p, ⟨p, hW p⟩, (W p).ι_apply _⟩)
    have hm : Mono ((SheafOfModules.unitHomEquiv (stackFiniteLocallyFree_toEtale F)).symm ξ) := by
      constructor
      intro Z b c h
      apply Stacks.SheafOfModules.hom_ext_of_coversTop hcov
      intro p
      let X := (zariskiRestrictionSiteFunctor Y.X.toSchPseudofunctor T a ha).obj (W p.down)
      let P := SheafOfModules.overFunctor.{u + 1} (structureSheaf Y.X.toSchPseudofunctor) X
      obtain ⟨r, hr⟩ := sectionFrameRetraction ξ X (t p.down) (ht p.down)
      rw [← zariskiRestrictionSiteFunctor_obj_atlasOpenChart T a ha (W p.down)]
      have : Mono (P.map ((stackFiniteLocallyFree_toEtale F).unitHomEquiv.symm ξ)) :=
        mono_of_mono_fac hr
      apply (cancel_mono (P.map ((stackFiniteLocallyFree_toEtale F).unitHomEquiv.symm ξ))).mp
      exact (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (P.map_comp _ _))
    exact mono_comp e.hom _
  have : Mono f := hfmono
  refine ⟨cokernel f, f, cokernel.π f, cokernel.condition f, ⟨e, rfl⟩, ?_, ?_⟩
  · exact TauCeti.cokernelSequence_shortExact f
  · intro U u hu
    let R := zariskiRestriction Y.X.toSchPseudofunctor U u hu
    have wU : R.map f ≫ R.map (cokernel.π f) = 0 := by
      apply SheafOfModules.Hom.ext
      apply PresheafOfModules.hom_ext
      intro W
      ext x
      change (R.map (cokernel.π f)).val.app W ((R.map f).val.app W x) = 0
      dsimp only [R]
      set_option backward.isDefEq.respectTransparency false in
        rw [zariskiRestriction_map_val_app, zariskiRestriction_map_val_app]
      exact Stacks.SheafOfModules.val_app_apply_eq_zero f (cokernel.π f)
        (cokernel.condition f) _ x
    let : HasSheafify (Opens.grothendieckTopology U) AddCommGrpCat.{u + 1} :=
      Stacks.Root.SheafOfModules.hasSheafify_opens.{u + 1, u} U
    let : (Opens.grothendieckTopology U).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
      Stacks.Root.SheafOfModules.wEqualsLocallyBijective_opens.{u + 1, u} U
    choose W hW t ht using frames U u hu
    have h := TauCeti.cokernelSequence_shortExact f
    obtain ⟨⟨GU, hrank, hiso⟩, hepi⟩ := sectionChartQuotient (Y := Y.X) e ξ (cokernel.π f)
      (cokernel.condition f) h U u hu n W hW t ht
    let S := ShortComplex.mk (R.map f) (R.map (cokernel.π f)) wU
    have : Epi S.g := hepi
    have hexact : S.ShortExact := by
      refine Stacks.SheafOfModules.shortExact_of_sectionwise_of_epi S ?_ ?_
      · intro V x y hxy
        apply Stacks.SheafOfModules.injective_f_val_app_of_shortExact h
          (op (zariskiRestrictionObj Y.X.toSchPseudofunctor U u hu V.unop))
        exact (zariskiRestriction_map_val_app Y.X.toSchPseudofunctor U u hu f V x).symm.trans
          (hxy.trans (zariskiRestriction_map_val_app Y.X.toSchPseudofunctor U u hu f V y))
      · intro V x
        have hx := Stacks.SheafOfModules.exact_val_app_of_shortExact h
          (op (zariskiRestrictionObj Y.X.toSchPseudofunctor U u hu V.unop)) x
        have hg := zariskiRestriction_map_val_app Y.X.toSchPseudofunctor U u hu (cokernel.π f) V x
        refine (iff_of_eq (congrArg (· = 0) hg)).trans (hx.trans ?_)
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨a, (zariskiRestriction_map_val_app Y.X.toSchPseudofunctor U u hu f V a).trans ha⟩
        · rintro ⟨a, ha⟩
          exact ⟨a, (zariskiRestriction_map_val_app Y.X.toSchPseudofunctor U u hu f V a).symm.trans ha⟩
    refine ⟨GU, hrank, hiso, wU, hexact, ?_⟩
    exact (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).mp
      ⟨hexact.exact, hexact.epi_g⟩

end HodgeAtoms.Stack
