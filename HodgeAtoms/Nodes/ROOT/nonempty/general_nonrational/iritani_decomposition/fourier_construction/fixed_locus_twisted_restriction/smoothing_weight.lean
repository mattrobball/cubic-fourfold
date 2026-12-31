module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_iso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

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

/-- The smoothing weight has the dual ordinary tensor as its only nonzero
summand, and reconstructs the dual of the two marked lines after twisting. -/
theorem bigJFixed_smoothing_weight (X : AffineEquivariantDMStack ℂ 1)
    {Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom (Quo[X]).X Y)
    (V U : StackFiniteLocallyFreeModule (Quo[X]).X)
    (D B : StackFiniteLocallyFreeModule Y)
    (hD : ∀ x t, (D.pullback x).rank t = 1) (hB : ∀ x t, (B.pullback x).rank t = 1)
    (κ : Idx) (hk : κ ≠ 0) :
    let χ := Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
    Nonempty (V.carrier ≅ (stackFiniteLocallyFree_pullback q D).carrier) →
    Nonempty (U.carrier ≅ (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q B)
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm χ))).carrier) →
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let S := fun i : Idx => if i = κ then stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor D B) else stackFiniteLocallyFree_zero Y
    let s := fun i : Idx => if i = κ then 1 else 0
    let T := stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor V U)
    0 ∉ [κ] ∧ (∀ i x t, ((S i).pullback x).rank t = s i) ∧ (∀ i ∉ [κ], s i = 0) ∧
    ∀ L : List Idx, L.Nodup → κ ∈ L → (L.map s).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S i)), wt].carrier ≅
        T.carrier) := by
  intro χ eV eU
  have hr := stackFiniteLocallyFree_dual_rank _ 1 (stackFiniteLocallyFree_tensor_rank_one D B 1 hD hB)
  refine bigJFixed_smoothing_stage X q V U _ hr κ hk ?_
  have hn : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-κ) =
      -χ := by
    apply Finsupp.ext
    rintro ⟨j⟩
    unfold χ
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding j) =
      (-Finsupp.embDomain _ _) (Equiv.ulift.symm.toEmbedding j)
    rw [Finsupp.neg_apply, Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self,
      Finsupp.neg_apply]
  have h := bigJFixed_smoothing_iso X q V U D B χ eV eU
  rw [← hn] at h
  exact h
end HodgeAtoms
