module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_stages
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_euler
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_caps

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators r))
  (LocalizedEquivariantChow X)
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated


/-- The occupied node and smoothing caps are the ordered products of the
individual weight contributions. -/
theorem bigJFixed_simultaneous_caps (X : AffineEquivariantDMStack k r) {Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (Quo[X]).X Y) {I : Type} (L : List I)
    (χ : I → ULift (Fin r) →₀ ℤ)
    {m q : ℕ} (u : Fin q ↪ Fin m)
    (N S : Fin q → I → StackFiniteLocallyFreeModule Y)
    (n s : Fin q → I → ℕ)
    (rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i) :
    let p := fun (V : I → StackFiniteLocallyFreeModule Y) (ρ : I → ℕ) =>
      (L.map fun i => Eu[X, π, V i, ρ i, χ i]).prod
    ∀ (V : Fin (m + 1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) (e : Fin m → ℕ)
      (w : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1) →
    (∀ j x, ∀ t : x.base, ((U (u j)).pullback x).rank t = 1) →
    (∀ j x, ∀ t : x.base, ((R (u j)).pullback x).rank t = e (u j)) →
    (∀ j, (w (u j) : EndCap[X]) = localizedEquivariantChernCap X (U (u j)) 1) →
    (∀ j, (L.map (n j)).sum = e (u j) ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback π (N j i)), χ].carrier ≅
        (R (u j)).carrier)) →
    (∀ j, (L.map (s j)).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback π (S j i)), χ].carrier ≅
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V (u j).castSucc) (U (u j)))).carrier)) →
    let free := (Finset.univ.map u)ᶜ
    let ψ := fun i => localizedEquivariantChernCap X (V i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let δ := fun i => if i ∈ free then (1 : EndCap[X]) else -ψ i.castSucc - (w i : EndCap[X])
    let A := (List.ofFn E).prod
    let D := (List.ofFn δ).prod
    A = (List.ofFn fun j => p (N j) (n j)).prod ∧
    D = (List.ofFn fun j => p (S j) (s j)).prod := by
  intro p V U R e w hv hu hr he hN hS free ψ E δ A D
  have ord := bigJFixed_ordered_caps X u V U R e w hv hu hr he
  have eE (j : Fin q) : localizedEquivariantChernCap X (R (u j)) (e (u j)) = p (N j) (n j) := by
    obtain ⟨hs,⟨iso⟩⟩ := hN j
    exact (bigJFixed_weights_cap X L χ (fun i => stackFiniteLocallyFree_pullback π (N j i)) (n j)
      (fun i => stackFiniteLocallyFree_pullback_rank π _ _ (rN j i)) (R (u j)) (e (u j)) (hr j) hs iso).symm
  have eS (j : Fin q) : -ψ (u j).castSucc - (w (u j) : EndCap[X]) = p (S j) (s j) := by
    obtain ⟨hs,⟨iso⟩⟩ := hS j
    have hsm := stackFiniteLocallyFree_dual_rank _ 1
      (stackFiniteLocallyFree_tensor_rank_one _ _ 1 (hv (u j).castSucc) (hu j))
    rw [he j]
    exact (bigJFixed_smoothing_cap X (V (u j).castSucc) (U (u j)) _ (hv _) (hu j) hsm (Iso.refl _)).symm.trans
      (bigJFixed_weights_cap X L χ (fun i => stackFiniteLocallyFree_pullback π (S j i)) (s j)
        (fun i => stackFiniteLocallyFree_pullback_rank π _ _ (rS j i)) _ 1 hsm hs iso).symm
  have hn : A = (List.ofFn fun j => p (N j) (n j)).prod :=
    ord.1.trans (congrArg (fun f : Fin q → EndCap[X] => (List.ofFn f).prod) (funext eE))
  have hs : D = (List.ofFn fun j => p (S j) (s j)).prod :=
    ord.2.trans (congrArg (fun f : Fin q → EndCap[X] => (List.ofFn f).prod) (funext eS))
  exact ⟨hn,hs⟩

/-- The simultaneous moving triangle compares the glued stage (0) with
the full product (1). The cap products retain the original slot order. -/
theorem bigJFixed_moving_simultaneous (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (gp : GeometricPoint (OnBase F).X) (L : List (Fin r →₀ ℤ)) (_hL : 0 ∉ L)
    {m q : ℕ} (u : Fin q ↪ Fin m)
    (W₁ W₀ : Fin 2 → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (w₁ w₀ : Fin 2 → (Fin r →₀ ℤ) → ℕ)
    (N S : Fin q → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (n s : Fin q → (Fin r →₀ ℤ) → ℕ)
    (rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (tri : ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ)
      (P Q : DifferentialStackModules (OnBase F).X)
      (A E : DerivedCategory (DifferentialStackModules (OnBase F).X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (W₁ 1 i) ≅ (C.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ 1 i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (W₁ 0 i) ≅ (D.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ 0 i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf ((List.ofFn fun j => N j i).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero (OnBase F).X)) ≅ P.dual) ∧ Nonempty (EtaleOf ((List.ofFn fun j => S j i).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero (OnBase F).X)) ≅ Q.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules (OnBase F).X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj Q ⟶ E) (f : E ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj Q)⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _) :
    let X := trivialEquivariantDMStack F hF r
    let π := (trivialActionQuotientProjection Tgrp F desc hd).left
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{0} (Fin r)) (-i)
    let p := fun (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ) =>
      (L.map fun i => Eu[X, π, V i, ρ i, χ i]).prod
    ∀ (V : Fin (m + 1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) (e : Fin m → ℕ)
      (w : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1) →
    (∀ j x, ∀ t : x.base, ((U (u j)).pullback x).rank t = 1) →
    (∀ j x, ∀ t : x.base, ((R (u j)).pullback x).rank t = e (u j)) →
    (∀ j, (w (u j) : EndCap[X]) = localizedEquivariantChernCap X (U (u j)) 1) →
    (∀ j, (L.map (n j)).sum = e (u j) ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback π (N j i)), χ].carrier ≅
        (R (u j)).carrier)) →
    (∀ j, (L.map (s j)).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback π (S j i)), χ].carrier ≅
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V (u j).castSucc) (U (u j)))).carrier)) →
    let free := (Finset.univ.map u)ᶜ
    let ψ := fun i => localizedEquivariantChernCap X (V i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let δ := fun i => if i ∈ free then (1 : EndCap[X]) else -ψ i.castSucc - (w i : EndCap[X])
    let A := (List.ofFn E).prod
    let D := (List.ofFn δ).prod
    let a₀ := p (W₀ 1) (w₀ 1)
    let a₁ := p (W₁ 1) (w₁ 1)
    let g₀ := p (W₀ 0) (w₀ 0)
    let g₁ := p (W₁ 0) (w₁ 0)
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A) := by
  intro X π χ p V U R e w hv hu hr he hN hS free ψ E δ A D a₀ a₁ g₀ g₁
  have eB := bigJFixed_sum_euler X π L χ N n rN
  have eC := bigJFixed_sum_euler X π L χ S s rS
  have key := bigJFixed_matching_weights X (Y := OnBase F) hF.1 gp π L χ
    (W₁ 1) (W₀ 1) (W₁ 0) (W₀ 0) _ _ _ _ _ _ _ _
    (rW₁ 1) (rW₀ 1) (rW₁ 0) (rW₀ 0) eB.1 eC.1 tri
  have caps := bigJFixed_simultaneous_caps X π L χ u N S n s rN rS V U R e w hv hu hr he hN hS
  exact (congrArg₂ (fun d a : EndCap[X] =>
    a₀ * d * g₁ = g₀ * a * a₁ ∧ Commute d g₀ ∧ Commute a₀ (g₀ * a))
    (caps.2.trans eC.2.symm) (caps.1.trans eB.2.symm)).mpr key

end HodgeAtoms
