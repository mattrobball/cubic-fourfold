module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_lift
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api

public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => Fin 1 →₀ ℤ

/-- Extend a central family by zero to the whole character group.  Its Euler
operator agrees with the suffix operator on every common support. -/
theorem bigJFixed_central_padding {W : Finset ℤ} (hw : 0 ∉ W)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (X : AffineEquivariantDMStack ℂ 1) {Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (stackActionQuotient Tgrp X.stack X.action).X Y)
    (B : W → StackFiniteLocallyFreeModule Y) (r : W → ℕ)
    (hr : ∀ a x t, ((B a).pullback x).rank t = r a)
    (l : List W) (hl : l.Nodup) (hall : l.toFinset = Finset.univ) :
    let κ := fun a : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ))
    let C := Function.extend κ B (fun _ => stackFiniteLocallyFree_zero _)
    let s := Function.extend κ r (fun _ => 0)
    let A := localizedEquivariantChowCap X (l.map fun a => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (B a)) (r a) (a.val • χ)).prod
    0 ∉ l.map κ ∧ (∀ i x t, ((C i).pullback x).rank t = s i) ∧
      (∀ i ∉ l.map κ, s i = 0) ∧
      ∀ L : List Idx, L.Nodup → l.map κ ⊆ L →
        (L.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
          (stackFiniteLocallyFree_pullback π (C i)) (s i)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)))).prod = A := by
  intro κ C s A
  obtain ⟨hinj,hn,hval⟩ := bigJFixed_central_character hw χ hχ
  change Function.Injective κ at hinj
  change ∀ a, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-(κ a)) = a.val • χ at hval
  have h0 : 0 ∉ l.map κ := by
    intro h
    obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    exact hn a ha
  have hc (i : Idx) (x) (t : x.base) : ((C i).pullback x).rank t = s i := by
    unfold C s
    by_cases hi : ∃ a, κ a = i
    · obtain ⟨a,rfl⟩ := hi
      rw [hinj.extend_apply,hinj.extend_apply]
      exact hr a x t
    · rw [Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi]
      exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
  have hs (i : Idx) (hi : i ∉ l.map κ) : s i = 0 := by
    apply Function.extend_apply'
    rintro ⟨a,rfl⟩
    exact hi (List.mem_map.mpr ⟨a,List.mem_toFinset.mp (hall.symm ▸ Finset.mem_univ a),rfl⟩)
  refine ⟨h0,hc,hs,?_⟩
  let op := fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
    (stackFiniteLocallyFree_pullback π (C i)) (s i)
    (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)))
  have eq : ((l.map κ).map op).prod = A := by
    unfold A
    rw [← localizedEquivariantChowCap_prod_list, ← List.prod_eq_foldr, List.map_map, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, op, C, s, hinj.extend_apply, hval]
  intro L hL hsub
  exact (bigJFixed_weight_product_support X (fun i => stackFiniteLocallyFree_pullback π (C i))
      s (fun i => stackFiniteLocallyFree_pullback_rank π _ _ (hc i))
      (hl.map hinj) hL hsub hs).trans eq
end HodgeAtoms
