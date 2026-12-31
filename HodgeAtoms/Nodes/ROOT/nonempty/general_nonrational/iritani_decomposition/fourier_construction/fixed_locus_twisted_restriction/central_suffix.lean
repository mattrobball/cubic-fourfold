module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_padding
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

/-- Apply the suffix correction on the common character list to both
terms of the central index and cancel its denominator. -/
theorem bigJFixed_central_suffix {W : Finset ℤ} (hw : 0 ∉ W)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (H : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hH : IsSeparatedDMFiniteType (Base(H)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    (E G : W → StackFiniteLocallyFreeModule (Base(H)).X) (a b : W → ℕ)
    (hE : ∀ α x t, ((E α).pullback x).rank t = a α)
    (hG : ∀ α x t, ((G α).pullback x).rank t = b α)
    (l : List W) (hl : l.Nodup) (hall : l.toFinset = Finset.univ) :
    let κ := fun α : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(α.val • χ))
    let C₀ := Function.extend κ E (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend κ G (fun _ => stackFiniteLocallyFree_zero _)
    let s₀ := Function.extend κ a (fun _ => 0)
    let s₁ := Function.extend κ b (fun _ => 0)
    let X := trivialEquivariantDMStack H hH 1
    let π := (trivialActionQuotientProjection Tgrp H desc hd).left
    let p := fun (list : List Idx) (B : Idx → StackFiniteLocallyFreeModule (Base(H)).X) (r : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
        (stackFiniteLocallyFree_pullback π (B i)) (r i)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)))).prod
    let A := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (E α)) (a α) (α.val • χ)).prod
    let C := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (G α)) (b α) (α.val • χ)).prod
    0 ∉ l.map κ ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = s₁ i) ∧ (∀ i x t, ((C₀ i).pullback x).rank t = s₀ i) ∧
    (∀ i ∉ l.map κ, s₁ i = 0) ∧ (∀ i ∉ l.map κ, s₀ i = 0) ∧
    ∀ (L : List Idx), L.Nodup → 0 ∉ L → l.map κ ⊆ L →
    ∀ q y, p L C₀ s₀ q = p L C₁ s₁ y → Function.Injective A ∧ A q = C y := by
  have aux (X : AffineEquivariantDMStack ℂ 1)
      (π : StackInGroupoids.Hom (stackActionQuotient Tgrp X.stack X.action).X (Base(H)).X) :
    let κ := fun α : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(α.val • χ))
    let C₀ := Function.extend κ E (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend κ G (fun _ => stackFiniteLocallyFree_zero _)
    let s₀ := Function.extend κ a (fun _ => 0)
    let s₁ := Function.extend κ b (fun _ => 0)
    let p := fun (list : List Idx) (B : Idx → StackFiniteLocallyFreeModule (Base(H)).X) (r : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
        (stackFiniteLocallyFree_pullback π (B i)) (r i)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)))).prod
    let A := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (E α)) (a α) (α.val • χ)).prod
    let C := localizedEquivariantChowCap X (l.map fun α => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π (G α)) (b α) (α.val • χ)).prod
    (∀ (L : List Idx), 0 ∉ L → ∀ (B : Idx → StackFiniteLocallyFreeModule (Base(H)).X)
        (r : Idx → ℕ), (∀ α x t, ((B α).pullback x).rank t = r α) → Function.Bijective (p L B r)) →
    0 ∉ l.map κ ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = s₁ i) ∧ (∀ i x t, ((C₀ i).pullback x).rank t = s₀ i) ∧
    (∀ i ∉ l.map κ, s₁ i = 0) ∧ (∀ i ∉ l.map κ, s₀ i = 0) ∧
    ∀ (L : List Idx), L.Nodup → 0 ∉ L → l.map κ ⊆ L →
    ∀ q y, p L C₀ s₀ q = p L C₁ s₁ y → Function.Injective A ∧ A q = C y := by
    refine fun unit => ?_
    have e := bigJFixed_central_padding hw χ hχ X π E a hE l hl hall
    have g := bigJFixed_central_padding hw χ hχ X π G b hG l hl hall
    refine ⟨e.1,g.2.1,e.2.1,g.2.2.1,e.2.2.1,fun L hn hz hs q y eq => ?_⟩
    have h₀ := e.2.2.2 L hn hs
    have h₁ := g.2.2.2 L hn hs
    have bij := unit L hz _ _ e.2.1
    exact ⟨fun {v w} h => bij.1 ((DFunLike.congr_fun h₀ v).trans
      (h.trans (DFunLike.congr_fun h₀.symm w))),(DFunLike.congr_fun h₀.symm q).trans (eq.trans (DFunLike.congr_fun h₁ y))⟩
  exact aux (trivialEquivariantDMStack H hH 1)
    (trivialActionQuotientProjection Tgrp H desc hd).left
    (bigJFixed_weight_product_unit H hH hd)
end HodgeAtoms
