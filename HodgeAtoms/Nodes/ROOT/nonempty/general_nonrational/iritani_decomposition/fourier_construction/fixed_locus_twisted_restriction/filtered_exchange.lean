module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_simultaneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.filtered_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.filtered_cut.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_weights_path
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

/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

/-- The simultaneous node evaluation and the ordered smoothing triangles
give the Euler exchange for any two-term model of the glued complex. -/
theorem bigJFixed_filtered_exchange (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (gp : GeometricPoint (OnBase F).X) (L : List (Fin r →₀ ℤ))
    {m q : ℕ} (u : Fin q ↪ Fin m)
    (W₁ W₀ : Fin 2 → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (w₁ w₀ : Fin 2 → (Fin r →₀ ℤ) → ℕ)
    (N S : Fin q → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (n s : Fin q → (Fin r →₀ ℤ) → ℕ)
    (rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (K : Fin 2 → (Fin r →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase F).X) ℤ)
    (hK : ∀ j, ∀ i ∈ L, Two[K j i, W₁ j i, W₀ j i])
    (tri : ∀ i ∈ L, BigJAssembly.FilteredCut (OnBase F).X
      ((List.ofFn fun j => N j i).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _))
      (fun j => S j i)
      (K 0 i) (K 1 i))
    (D₁ D₀ : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (d₁ d₀ : (Fin r →₀ ℤ) → ℕ)
    (rD₁ : ∀ i x, ∀ t : x.base, ((D₁ i).pullback x).rank t = d₁ i)
    (rD₀ : ∀ i x, ∀ t : x.base, ((D₀ i).pullback x).rank t = d₀ i)
    (alt : ∀ i ∈ L, ∃ K' : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
      Two[K', D₁ i, D₀ i] ∧ Nonempty (DerivedCategory.Q.obj K' ≅ DerivedCategory.Q.obj (K 0 i))) :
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
    let g₀ := p D₀ d₀
    let g₁ := p D₁ d₁
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A) := by
  intro X π χ p V U R e w hv hu hr he hN hS free ψ E δ A D a₀ a₁ g₀ g₁
  have eB := bigJFixed_sum_euler X π L χ N n rN
  have caps := bigJFixed_simultaneous_caps X π L χ u N S n s rN rS V U R e w hv hu hr he hN hS
  refine (congrArg₂ (fun d a : EndCap[X] =>
    a₀ * d * g₁ = g₀ * a * a₁ ∧ Commute d g₀ ∧ Commute a₀ (g₀ * a))
    caps.2 (caps.1.trans eB.2.symm)).mpr ?_
  refine bigJFixed_matching_weights_path X (Y := OnBase F) hF.1 gp π L χ
    (W₁ 1) (W₀ 1) D₁ D₀ _ S _ _ d₁ d₀ _ s (rW₁ 1) (rW₀ 1) rD₁ rD₀ eB.1 rS ?_
  intro i hi
  obtain ⟨P,Q,hP,hQ,eN,eS,ht⟩ := (BigJAssembly.filteredCut_iff ..).mp (tri i hi)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hK 1 i hi
  obtain ⟨C,⟨g₁,g₂,g₃,g₄,g₅,g₆⟩,⟨eC⟩⟩ := alt i hi
  exact ⟨K 1 i,C,P,Q,_,_,Iso.refl _,eC.symm,h₁,h₂,g₁,g₂,hP,hQ,h₃,h₄,g₃,g₄,
    h₅,h₆,g₅,g₆,eN,eS,ht⟩

end HodgeAtoms
