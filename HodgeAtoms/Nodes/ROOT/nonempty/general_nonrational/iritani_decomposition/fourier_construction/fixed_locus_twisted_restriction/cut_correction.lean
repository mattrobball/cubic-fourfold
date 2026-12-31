module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_lift
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B
set_option cleanup.letToHave false
/-- On the cut slice the same lift solves the two Euler equations and
the central word commutes with both pulled-back arm denominators. -/
theorem bigJFixed_cut_correction (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    {δ : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) δ)
    (K D : FppfSliceStack S) (p : StackInGroupoids.Hom (Base(H)).X (Base(K)).X)
    (q : StackInGroupoids.Hom (Base(H)).X (Base(D)).X)
    (B₁ B₀ : Wts(K)) (C₁ C₀ : Wts(D)) (r₁ r₀ s₁ s₀ : Idx → ℕ)
    (hb₁ : ∀ i x t, ((B₁ i).pullback x).rank t = r₁ i)
    (hb₀ : ∀ i x t, ((B₀ i).pullback x).rank t = r₀ i)
    (hc₁ : ∀ i x t, ((C₁ i).pullback x).rank t = s₁ i)
    (hc₀ : ∀ i x t, ((C₀ i).pullback x).rank t = s₀ i)
    (L : List Idx) (hL : 0 ∉ L)
    (hr₁ : ∀ i ∉ L, r₁ i = 0) (hr₀ : ∀ i ∉ L, r₀ i = 0)
    (hs₁ : ∀ i ∉ L, s₁ i = 0) (hs₀ : ∀ i ∉ L, s₀ i = 0) :
    let X := trivialEquivariantDMStack H hH 1
    let π : StackInGroupoids.Hom (stackActionQuotient Tgrp X.stack X.action).X (Base(H)).X :=
      (trivialActionQuotientProjection Tgrp H δ hd).left
    let pk := fun (B : Wts(K)) i => PB(p,B i)
    let pd := fun (C : Wts(D)) i => PB(q,C i)
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let eu := fun (l : List Idx) (B : Wts(H)) (r : Idx → ℕ) =>
      (l.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (PB(π,B i)) (r i) (χ i))).prod
    let W₁ := fun i => stackFiniteLocallyFree_biprod (pk B₁ i) (pd C₁ i)
    let W₀ := fun i => stackFiniteLocallyFree_biprod (pk B₀ i) (pd C₀ i)
    (∀ β : Module.End (Localization (equivariantChowDenominators.{0} 1)) (LocalizedEquivariantChow X),
      (∀ {J : Type} (V : J → StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
        (r : J → ℕ) (_ : ∀ i z t, ((V i).pullback z).rank t = r i) (char₀ : J → ULift.{0} (Fin 1) →₀ ℤ)
        (l : List J), Commute β (l.map fun i => localizedEquivariantChowCap X
          (characterWeightEulerFactor X (V i) (r i) (char₀ i))).prod) →
      ∀ l, Commute β (eu l (pk B₀) r₀) ∧ Commute β (eu l (pk B₁) r₁)) ∧
    (∀ i x t, ((W₁ i).pullback x).rank t = r₁ i + s₁ i) ∧
    (∀ i x t, ((W₀ i).pullback x).rank t = r₀ i + s₀ i) ∧
    ∀ k : ℤ, ∃ z : rationalChowGroup (Base(H)).X k →+ LocalizedEquivariantChow X,
    ∀ (l : List Idx), l.Nodup → 0 ∉ l → L ⊆ l → ∀ V,
    let y := localizedHomogeneousChowClass X k (trivialEquivariantChowLift 1 H hH hd k V)
    eu l W₀ (r₀+s₀) (z V) = eu l W₁ (r₁+s₁) y ∧
    (eu l (pk B₀) r₀ * eu l (pd C₀) s₀) (z V) = (eu l (pk B₁) r₁ * eu l (pd C₁) s₁) y := by
  intro X π pk pd χ eu W₁ W₀
  have a := fun i => stackFiniteLocallyFree_pullback_rank p _ _ (hb₁ i)
  have b := fun i => stackFiniteLocallyFree_pullback_rank p _ _ (hb₀ i)
  have c := fun i => stackFiniteLocallyFree_pullback_rank q _ _ (hc₁ i)
  have e := fun i => stackFiniteLocallyFree_pullback_rank q _ _ (hc₀ i)
  refine ⟨?_,bigJFixed_split_lift H hH hd (pk B₁) (pk B₀) (pd C₁) (pd C₀)
    r₁ r₀ s₁ s₀ a b c e L hL hr₁ hr₀ hs₁ hs₀⟩
  intro β comm l
  exact ⟨comm (fun i => PB(π,pk B₀ i)) r₀ (fun i => stackFiniteLocallyFree_pullback_rank π _ _ (b i)) χ l,
    comm (fun i => PB(π,pk B₁ i)) r₁ (fun i => stackFiniteLocallyFree_pullback_rank π _ _ (a i)) χ l⟩
end HodgeAtoms
