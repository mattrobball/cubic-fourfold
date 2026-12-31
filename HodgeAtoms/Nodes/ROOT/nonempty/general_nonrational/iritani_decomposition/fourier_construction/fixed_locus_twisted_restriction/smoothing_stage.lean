module
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.atlas_weight_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_padding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_sum_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.padded_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_sum
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

local notation "Idx" => (Fin 1 →₀ ℤ)

/-- Extending a smoothing character by zero preserves both its rank and its twisted line. -/
theorem bigJFixed_smoothing_stage (X : AffineEquivariantDMStack ℂ 1)
    {Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X Y)
    (V U : StackFiniteLocallyFreeModule (Quo[X]).X)
    (B : StackFiniteLocallyFreeModule Y) (hr : ∀ x t, (B.pullback x).rank t = 1)
    (κ : Idx) (hk : κ ≠ 0) :
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let S := fun i : Idx => if i = κ then B else stackFiniteLocallyFree_zero Y
    let s := fun i : Idx => if i = κ then 1 else 0
    let T := stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor V U)
    Nonempty ((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q B)
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (wt κ)))).carrier ≅
          T.carrier) →
    0 ∉ [κ] ∧ (∀ i x t, ((S i).pullback x).rank t = s i) ∧ (∀ i ∉ [κ], s i = 0) ∧
    ∀ L : List Idx, L.Nodup → κ ∈ L → (L.map s).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S i)), wt].carrier ≅
        T.carrier) := by
  classical
  intro wt S s T he
  have hrank (i : Idx) (x) (t : x.base) : ((S i).pullback x).rank t = s i := by
    by_cases hi : i = κ
    · simpa only [S, s, ite_eq_left hi] using hr x t
    · simp only [S, s, ite_eq_right hi]
      exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
  have hout (i : Idx) (hi : i ∉ [κ]) : s i = 0 :=
    ite_eq_right (fun e => hi (List.mem_singleton.mpr e))
  refine ⟨by simpa using Ne.symm hk, hrank, hout, ?_⟩
  intro L hL hκ
  have hs : [κ] ⊆ L := fun _ hi => (List.mem_singleton.mp hi).symm ▸ hκ
  constructor
  · rw [← List.sum_toFinset _ hL, Finset.sum_eq_single_of_mem κ (List.mem_toFinset.mpr hκ)
      (fun i _ hi => ite_eq_right hi)]
    exact ite_eq_left rfl
  let J := fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q (S i))
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (wt i)))
  have hz (i : Idx) (hi : i ∉ [κ]) : IsZero (J i).carrier := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply stackFiniteLocallyFree_id_eq_zero_of_rank_zero
    apply stackFiniteLocallyFree_tensor_rank_one
    · exact stackFiniteLocallyFree_pullback_rank q _ _ (fun x t => (hrank i x t).trans (hout i hi))
    · exact stackFiniteLocallyFree_pullback_rank _ _ 1 (fun y s => torusCharacterLine_rank (wt i) y s)
  have e : (J κ).carrier ⊞ (stackFiniteLocallyFree_zero (Quo[X]).X).carrier ≅ (J κ).carrier := by
    refine ⟨biprod.fst,biprod.inl,?_,biprod.inl_fst⟩
    apply biprod.hom_ext
    · simp
    · exact (stackFiniteLocallyFree_zero_isZero_carrier _).eq_of_tgt _ _
  refine ⟨(bigJFixed_padded_fold J [κ] L (by simp) hL hs hz).some ≪≫
    biprodCarrierIso (J κ) (stackFiniteLocallyFree_zero _) ≪≫ e ≪≫ ?_⟩
  simpa only [J, S, ite_true] using he.some
end HodgeAtoms
