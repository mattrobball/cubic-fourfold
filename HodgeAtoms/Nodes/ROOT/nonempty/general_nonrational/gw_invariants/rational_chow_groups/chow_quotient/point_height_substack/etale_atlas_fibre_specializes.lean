module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_finite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Metrizable.Basic

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- One-step strict generization in the fibre of a representable étale morphism from a scheme to a
Deligne–Mumford stack. -/
private theorem etaleAtlas_exists_strict_generization_in_fibre {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) {U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    {u' u : U} (hsp : u' ⤳ u) (hne_u : u' ≠ u)
    (heq_u : StackPoints.ofScheme t u' = StackPoints.ofScheme t u) :
    ∃ u'' : U, u'' ⤳ u' ∧ u'' ≠ u' ∧
      StackPoints.ofScheme t u'' = StackPoints.ofScheme t u := by
  classical
  obtain ⟨W, a, b, w, r, ha, hb, haw, hbw, ⟨ma⟩, ⟨mb⟩⟩ :=
    pointedEtaleChartRefinement t t ht ht u u' heq_u.symm
  have : Etale a := ha
  have : Etale b := hb
  have hgen : GeneralizingMap a := Flat.generalizingMap a
  obtain ⟨w', hw', haw'⟩ := hgen (haw.symm ▸ hsp)
  have hbw'_sp : b w' ⤳ u' := hbw ▸ hw'.map b.continuous
  have hbw'_ne : b w' ≠ u' := by
    intro hbw'_eq
    have hw'_eq : w' = w := by
      have hdisc : _root_.IsDiscrete (b ⁻¹' {u'}) := b.isDiscrete_preimage_singleton u'
      have hmem' : w' ∈ b ⁻¹' {u'} := hbw'_eq
      have hmem : w ∈ b ⁻¹' {u'} := hbw
      have hsp_sub : (⟨w', hmem'⟩ : b ⁻¹' {u'}) ⤳ ⟨w, hmem⟩ :=
        Topology.IsInducing.subtypeVal.specializes_iff.mp hw'
      have : DiscreteTopology (b ⁻¹' {u'}) := hdisc.to_subtype
      exact congrArg Subtype.val (specializes_iff_eq.mp hsp_sub)
    exact hne_u (haw'.symm.trans ((congrArg a hw'_eq).trans haw))
  have hpt_eq : ∀ y : W, StackPoints.ofScheme t (a y) = StackPoints.ofScheme t (b y) := by
    intro y
    have : IsGroupoid (X.toSchPseudofunctor.obj (.mk (op W))) := ht.2.1 W
    let ea := asIso ((ma.app (.mk (op W))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
    let eb := asIso ((mb.app (.mk (op W))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
    have h1 : StackPoints.ofScheme r y = StackPoints.ofScheme t (a y) :=
      (coarseGenericPoint_eq_of_iso _ _ ea y).trans (StackPoints.ofScheme_precomp t a y)
    have h2 : StackPoints.ofScheme r y = StackPoints.ofScheme t (b y) :=
      (coarseGenericPoint_eq_of_iso _ _ eb y).trans (StackPoints.ofScheme_precomp t b y)
    exact h1.symm.trans h2
  exact ⟨b w', hbw'_sp, hbw'_ne, (hpt_eq w').symm.trans (by rw [haw', heq_u])⟩

/-- Two points of an étale scheme atlas of a separated Deligne–Mumford stack of finite
type over a scheme that have the same image in the stack and of which one
specializes to the other are equal. -/
@[blueprint "dm_etale_atlas_fibre_specializes"]
theorem etaleAtlas_eq_of_specializes_of_map_eq {B : Scheme.{u}}
    (Z : StackOver B)
    (_hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) Z.X)
    (_ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (x' x : U) (_hx : x' ⤳ x)
    (_he : StackPoints.ofScheme t x' = StackPoints.ofScheme t x) : x' = x := by
  classical
  by_contra hne
  let P : U × U → Prop := fun p =>
    p.2 ⤳ p.1 ∧ p.2 ≠ p.1 ∧
      StackPoints.ofScheme t p.1 = StackPoints.ofScheme t x ∧
      StackPoints.ofScheme t p.2 = StackPoints.ofScheme t x
  let hnext : ∀ p : { q : U × U // P q }, { q : U × U // P q } := fun p =>
    let ⟨⟨u, u'⟩, hsp, hne', hu, hu'⟩ := p
    let h := etaleAtlas_exists_strict_generization_in_fibre _hZ.1 t _ht hsp hne' (hu'.trans hu.symm)
    ⟨(u', h.choose), h.choose_spec.1, h.choose_spec.2.1, hu', h.choose_spec.2.2.trans hu⟩
  let p₀ : { q : U × U // P q } := ⟨(x, x'), _hx, hne, rfl, _he⟩
  let iter : ℕ → { q : U × U // P q } := fun n => Nat.rec p₀ (fun _ prev => hnext prev) n
  have hiter_fst : ∀ n, (iter (n + 1)).1.1 = (iter n).1.2 := fun n => by
    change (hnext (iter n)).1.1 = (iter n).1.2
    rcases iter n with ⟨⟨u, u'⟩, _⟩
    rfl
  let seq : ℕ → U := fun n => (iter n).1.1
  have hsp : ∀ n, seq (n + 1) ⤳ seq n := fun n => by
    change (iter (n + 1)).1.1 ⤳ (iter n).1.1
    rw [hiter_fst n]
    exact (iter n).2.1
  have hne_s : ∀ n, seq (n + 1) ≠ seq n := fun n => by
    change (iter (n + 1)).1.1 ≠ (iter n).1.1
    rw [hiter_fst n]
    exact (iter n).2.2.1
  have heq_s : ∀ n, StackPoints.ofScheme t (seq n) = StackPoints.ofScheme t x :=
    fun n => (iter n).2.2.2.1
  have hle : ∀ {m n : ℕ}, m ≤ n → seq n ⤳ seq m := by
    intro m n hmn
    induction hmn with
    | refl => exact specializes_rfl
    | step _ ih => exact (hsp _).trans ih
  have hinj : Function.Injective seq := by
    intro m n hmn
    by_contra hmn_ne
    rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
    · exact hne_s m ((hsp m).antisymm (hmn ▸ hle hlt)).eq
    · exact hne_s n ((hsp n).antisymm (hmn.symm ▸ hle hgt)).eq
  let i := U.affineCover.idx x
  let j := U.affineCover.f i
  have : IsOpenImmersion j := U.affineCover.map_prop i
  let W := j.opensRange
  have hxW : x ∈ W := U.affineCover.covers x
  have hWc : IsCompact (W : Set U) := isCompact_range j.continuous
  have hWfin := etaleAtlas_fibre_inter_finite Z _hZ t _ht W hWc (StackPoints.ofScheme t x)
  have hmem : ∀ n, seq n ∈ ({ u : U | u ∈ W ∧ StackPoints.ofScheme t u = StackPoints.ofScheme t x }) :=
    fun n => ⟨(hle (Nat.zero_le n)).mem_open W.2 hxW, heq_s n⟩
  exact Set.infinite_of_injective_forall_mem hinj hmem hWfin

end HodgeAtoms.Stack
