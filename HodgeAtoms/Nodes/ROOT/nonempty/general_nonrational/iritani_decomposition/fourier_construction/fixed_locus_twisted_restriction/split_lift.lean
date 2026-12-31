module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_lift
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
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
/-- One additive correction solves both the combined and the factored
Euler equations on every common enlargement of the support. -/
theorem bigJFixed_split_lift (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    {δ : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) δ)
    (B₁ B₀ C₁ C₀ : Wts(H)) (r₁ r₀ s₁ s₀ : Idx → ℕ)
    (hb₁ : ∀ i x t, ((B₁ i).pullback x).rank t = r₁ i)
    (hb₀ : ∀ i x t, ((B₀ i).pullback x).rank t = r₀ i)
    (hc₁ : ∀ i x t, ((C₁ i).pullback x).rank t = s₁ i)
    (hc₀ : ∀ i x t, ((C₀ i).pullback x).rank t = s₀ i)
    (L : List Idx) (hL : 0 ∉ L)
    (hr₁ : ∀ i ∉ L, r₁ i = 0) (hr₀ : ∀ i ∉ L, r₀ i = 0)
    (hs₁ : ∀ i ∉ L, s₁ i = 0) (hs₀ : ∀ i ∉ L, s₀ i = 0) :
    let X := trivialEquivariantDMStack H hH 1
    let π := (trivialActionQuotientProjection Tgrp H δ hd).left
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let eu := fun (l : List Idx) (B : Wts(H)) (r : Idx → ℕ) =>
      (l.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (PB(π,B i)) (r i) (χ i))).prod
    let W₁ := fun i => stackFiniteLocallyFree_biprod (B₁ i) (C₁ i)
    let W₀ := fun i => stackFiniteLocallyFree_biprod (B₀ i) (C₀ i)
    (∀ i x t, ((W₁ i).pullback x).rank t = r₁ i + s₁ i) ∧
    (∀ i x t, ((W₀ i).pullback x).rank t = r₀ i + s₀ i) ∧
    ∀ k : ℤ, ∃ z : rationalChowGroup (Base(H)).X k →+ LocalizedEquivariantChow X,
    ∀ (l : List Idx), l.Nodup → 0 ∉ l → L ⊆ l → ∀ V,
    let y := localizedHomogeneousChowClass X k (trivialEquivariantChowLift 1 H hH hd k V)
    eu l W₀ (r₀+s₀) (z V) = eu l W₁ (r₁+s₁) y ∧
    (eu l B₀ r₀ * eu l C₀ s₀) (z V) = (eu l B₁ r₁ * eu l C₁ s₁) y := by
  intro X π χ eu W₁ W₀
  have h₁ := fun i => stackFiniteLocallyFree_biprod_rank _ _ _ _ (hb₁ i) (hc₁ i)
  have h₀ := fun i => stackFiniteLocallyFree_biprod_rank _ _ _ _ (hb₀ i) (hc₀ i)
  refine ⟨h₁,h₀,?_⟩
  intro k
  let t : equivariantChowTotalModule X →+ LocalizedEquivariantChow X :=
    { toFun := LocalizedEquivariantChow.tmul X 1
      map_zero' := LocalizedEquivariantChow.tmul_zero X 1
      map_add' := LocalizedEquivariantChow.tmul_add X 1 }
  let D := DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) k
  let f := trivialEquivariantChowLift 1 H hH hd k
  obtain ⟨z,hz,_⟩ := bigJFixed_corrected_lift H hH hd W₁ W₀ (r₁+s₁) (r₀+s₀) h₁ h₀ L hL
    (fun i hi => by rw [Pi.add_apply,hr₁ i hi,hs₁ i hi,Nat.zero_add])
    (fun i hi => by rw [Pi.add_apply,hr₀ i hi,hs₀ i hi,Nat.zero_add])
    (t.comp (D.toAddMonoidHom.comp f.toAddMonoidHom))
  refine ⟨z,?_⟩
  intro l hn nz sub V y
  have eq : eu l W₀ (r₀+s₀) (z V) = eu l W₁ (r₁+s₁) y :=
    (hz l hn nz sub V).trans (congrArg (eu l W₁ (r₁+s₁)) (localizedHomogeneousChowClass_eq X k (f V)).symm)
  refine ⟨eq,?_⟩
  have a : eu l W₀ (r₀+s₀) = eu l B₀ r₀ * eu l C₀ s₀ :=
    bigJFixed_split_product X π B₀ C₀ r₀ s₀ hb₀ hc₀ χ l
  have b : eu l W₁ (r₁+s₁) = eu l B₁ r₁ * eu l C₁ s₁ :=
    bigJFixed_split_product X π B₁ C₁ r₁ s₁ hb₁ hc₁ χ l
  rw [← a,← b,eq]
end HodgeAtoms
