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

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Two comparable points in a representable étale chart of a separated Deligne–Mumford stack
cannot have the same image, whether or not the chart is surjective. -/
@[blueprint "etale_chart_fibre_specializes"]
theorem etaleChart_eq_of_specializes_of_map_eq {B : Scheme.{u}} [QuasiSeparatedSpace B]
    (Z : StackOver B)
    (_hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) Z.X)
    (_ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (x' x : U) (_hx : x' ⤳ x)
    (_he : StackPoints.ofScheme t x' = StackPoints.ofScheme t x) : x' = x := by
  classical
  by_contra hne
  -- One common pointed étale refinement of the pair (x, x') serves the whole argument.
  obtain ⟨V, a, b, w, r, ha, hb, haw, hbw, ⟨ma⟩, ⟨mb⟩⟩ :=
    pointedEtaleChartRefinement t t _ht _ht x x' _he.symm
  have : Etale a := ha
  have : Etale b := hb
  have hgen : GeneralizingMap a := Flat.generalizingMap a
  have hpt_eq : ∀ y : V, StackPoints.ofScheme t (a y) = StackPoints.ofScheme t (b y) := by
    intro y
    have : IsGroupoid (Z.X.toSchPseudofunctor.obj (.mk (op V))) := _ht.2.1 V
    let ea := asIso ((ma.app (.mk (op V))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))
    let eb := asIso ((mb.app (.mk (op V))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))
    have h1 : StackPoints.ofScheme r y = StackPoints.ofScheme t (a y) :=
      (coarseGenericPoint_eq_of_iso _ _ ea y).trans (StackPoints.ofScheme_precomp t a y)
    have h2 : StackPoints.ofScheme r y = StackPoints.ofScheme t (b y) :=
      (coarseGenericPoint_eq_of_iso _ _ eb y).trans (StackPoints.ofScheme_precomp t b y)
    exact h1.symm.trans h2
  -- Iteration state: `v` with `b v ⤳ a v` strictly, and `a v` over the image of `x`.
  let P : V → Prop := fun v =>
    b v ⤳ a v ∧ b v ≠ a v ∧ StackPoints.ofScheme t (a v) = StackPoints.ofScheme t x
  have q0 : P w := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : x' ⤳ x := _hx
      rw [← hbw, ← haw] at h1
      exact h1
    · intro hcon
      rw [hbw, haw] at hcon
      exact hne hcon
    · rw [haw]
  -- One strict generization step, from the lift `v' ⤳ v` with `a v' = b v`.
  have hstepOf : ∀ (v v' : V), v' ⤳ v → a v' = b v → P v → P v' := by
    intro v v' hv'sp hv'a qv
    refine ⟨?_, ?_, ?_⟩
    · rw [hv'a]
      exact hv'sp.map b.continuous
    · intro hcon
      apply qv.2.1
      have hb' : b v' = b v := hcon.trans hv'a
      have hdisc : _root_.IsDiscrete (b ⁻¹' {b v}) := b.isDiscrete_preimage_singleton (b v)
      have hmem' : v' ∈ (b ⁻¹' {b v} : Set V) := hb'
      have hmem : v ∈ (b ⁻¹' {b v} : Set V) := rfl
      have hsp_sub : (⟨v', hmem'⟩ : b ⁻¹' {b v}) ⤳ (⟨v, hmem⟩ : b ⁻¹' {b v}) :=
        Topology.IsInducing.subtypeVal.specializes_iff.mp hv'sp
      have : DiscreteTopology (b ⁻¹' {b v}) := hdisc.to_subtype
      have hv'eq : v' = v := congrArg Subtype.val (specializes_iff_eq.mp hsp_sub)
      rw [hv'eq] at hv'a
      exact hv'a.symm
    · rw [hv'a, ← hpt_eq v]
      exact qv.2.2
  have hstep : ∀ (v : V) (qv : P v), P ((hgen qv.1).choose) := fun v qv =>
    hstepOf v ((hgen qv.1).choose) (hgen qv.1).choose_spec.1
      (hgen qv.1).choose_spec.2 qv
  let hnext : { v : V // P v } → { v : V // P v } := fun p =>
    ⟨(hgen p.2.1).choose, hstep p.1 p.2⟩
  let iter : ℕ → { v : V // P v } := fun n => Nat.rec ⟨w, q0⟩ (fun _ prev => hnext prev) n
  have hstep_eq : ∀ n, a (iter (n + 1)).1 = b (iter n).1 := by
    intro n
    change a (hnext (iter n)).1 = b (iter n).1
    exact (hgen (iter n).2.1).choose_spec.2
  let seq : ℕ → U := fun n => a (iter n).1
  have hsp : ∀ n, seq (n + 1) ⤳ seq n := fun n => by
    show a (iter (n + 1)).1 ⤳ a (iter n).1
    rw [hstep_eq n]
    exact (iter n).2.1
  have hne_s : ∀ n, seq (n + 1) ≠ seq n := fun n hcon =>
    (iter n).2.2.1 ((hstep_eq n).symm.trans hcon)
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
  -- Every sequence member is a generization of `x`, hence lies in any open neighbourhood of `x`;
  -- on a quasi-compact one the fibre over the image of `x` is finite. Contradiction.
  let i := U.affineCover.idx x
  let j := U.affineCover.f i
  have : IsOpenImmersion j := U.affineCover.map_prop i
  let W₀ := j.opensRange
  have hxW₀ : x ∈ W₀ := U.affineCover.covers x
  have hW₀c : IsCompact (W₀ : Set U) := isCompact_range j.continuous
  have hW₀fin := etaleAtlas_fibre_inter_finite Z _hZ t _ht W₀ hW₀c (StackPoints.ofScheme t x)
  have hseq0 : seq 0 = x := haw
  have hxW₀' : seq 0 ∈ W₀ := hseq0 ▸ hxW₀
  have hmem : ∀ n, seq n ∈ {u : U | u ∈ W₀ ∧ StackPoints.ofScheme t u = StackPoints.ofScheme t x} :=
    fun n => ⟨(hle (Nat.zero_le n)).mem_open W₀.2 hxW₀', (iter n).2.2.2⟩
  exact Set.infinite_of_injective_forall_mem hinj hmem hW₀fin

end HodgeAtoms.Stack
