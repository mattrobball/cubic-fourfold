module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_padding
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.list_congr
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => Fin 1 →₀ ℤ


/-- Restrict a comparison list to the image of an embedding. -/
theorem bigJFixed_cap_preimage {I : Type*} (e : I ↪ I) (L : List I) :
    ∃ l : List I, l.Nodup ∧ ∀ i, i ∈ l ↔ e i ∈ L := by
  classical
  induction L with
  | nil => exact ⟨[],List.nodup_nil,by simp⟩
  | cons i L ih =>
    obtain ⟨l,_,h⟩ := ih
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hi
      exact ⟨(a::l).dedup,List.nodup_dedup _,by simp [h]⟩
    · refine ⟨l.dedup,List.nodup_dedup _,fun j => ?_⟩
      have hj : e j ≠ i := fun eq => hi ⟨j,eq⟩
      simp [hj,h]

/-- Compare ordinary and extended Euler words, retaining all image weights
of the comparison list, even those outside the chosen initial support. -/
theorem bigJFixed_cap_padding (e : Idx ↪ Idx) (he : e 0 = 0)
    (supp L : List Idx) (hL : L.Nodup) (h0 : 0 ∉ L) (hsub : supp.map e ⊆ L) :
    ∃ l : List Idx, l.Nodup ∧ 0 ∉ l ∧ supp ⊆ l ∧
    ∀ (X : AffineEquivariantDMStack ℂ 1) {Z : StackInGroupoids.{0}}
      (π : StackInGroupoids.Hom (stackActionQuotient Tgrp X.stack X.action).X Z)
      (B : Idx → StackFiniteLocallyFreeModule Z) (r : Idx → ℕ)
      (_ : ∀ i x t, ((B i).pullback x).rank t = r i),
    let C := Function.extend e B (fun _ => stackFiniteLocallyFree_zero _)
    let s := Function.extend e r (fun _ => 0)
    let χ := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ i x t, ((C i).pullback x).rank t = s i) ∧
    (L.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (C i)) (s i) (χ i))).prod =
    (l.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (B i)) (r i) (χ (e i)))).prod := by
  obtain ⟨l,hl,hm⟩ := bigJFixed_cap_preimage e L
  refine ⟨l,hl,fun h => h0 (he ▸ (hm 0).mp h),
    fun i hi => (hm i).mpr (hsub (List.mem_map.mpr ⟨i,hi,rfl⟩)),?_⟩
  intro X Z π B r hr C s χ
  have hc (i : Idx) (x) (t : x.base) : ((C i).pullback x).rank t = s i := by
    unfold C s
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := hi
      rw [e.injective.extend_apply,e.injective.extend_apply]
      exact hr a x t
    · rw [Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi]
      exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
  refine ⟨hc,?_⟩
  have hs : l.map e ⊆ L := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact (hm a).mp ha
  have zero (i : Idx) (hi : i ∈ L) (hn : i ∉ l.map e) : s i = 0 := by
    apply Function.extend_apply'
    rintro ⟨a,rfl⟩
    exact hn (List.mem_map.mpr ⟨a,(hm a).mpr hi,rfl⟩)
  let op := fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
    (stackFiniteLocallyFree_pullback π (C i)) (s i) (χ i))
  have eq : (L.map op).prod = ((l.map e).map op).prod := by
    refine List.prod_map_congr_of_eq_on_inter_comm hL (hl.map e.injective) (fun i hi hn => ?_)
      (fun i hi hn => absurd (hs hi) hn) (fun _ _ _ => rfl) (fun a _ b _ => ?_)
    · unfold op
      rw [zero i hi hn]
      exact localizedEquivariantChowCap_characterWeightEulerFactor_zero X _ _
        (fun x t => (stackFiniteLocallyFree_pullback_rank π _ _ (hc i) x t).trans (zero i hi hn))
    · exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
        (stackFiniteLocallyFree_pullback_rank π _ _ (hc a))
        (stackFiniteLocallyFree_pullback_rank π _ _ (hc b)) _ _ _ _
  apply eq.trans
  simp only [List.map_map, Function.comp_def, op, C, s, e.injective.extend_apply]

end HodgeAtoms
