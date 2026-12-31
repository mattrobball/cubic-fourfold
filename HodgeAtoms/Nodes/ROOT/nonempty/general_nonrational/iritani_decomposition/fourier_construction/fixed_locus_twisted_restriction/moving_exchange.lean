module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_ordered
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.two_term
import TauCeti.Algebra.BigOperators.Group.List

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

/-- Two families of two-term complexes with isomorphic objects in the derived category have the same
ratio of Euler caps, over any list of characters. -/
theorem bigJFixed_weights_compare {B : Scheme.{0}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X) {I : Type} (L : List I) (χ : I → ULift (Fin r) →₀ ℤ)
    (C₁ C₀ D₁ D₀ : I → StackFiniteLocallyFreeModule Y.X) (c₁ c₀ d₁ d₀ : I → ℕ)
    (rC₁ : ∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = c₁ i)
    (rC₀ : ∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = c₀ i)
    (rD₁ : ∀ i x, ∀ t : x.base, ((D₁ i).pullback x).rank t = d₁ i)
    (rD₀ : ∀ i x, ∀ t : x.base, ((D₀ i).pullback x).rank t = d₀ i)
    (h : ∀ i ∈ L, ∃ C D : CochainComplex (DifferentialStackModules Y.X) ℤ,
      Two[C, C₁ i, C₀ i] ∧ Two[D, D₁ i, D₀ i] ∧
      Nonempty (DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D)) :
    let p := fun (V : I → StackFiniteLocallyFreeModule Y.X) (ρ : I → ℕ) =>
      (L.map fun i => Eu[X, π, V i, ρ i, χ i]).prod
    p C₀ c₀ * p D₁ d₁ = p D₀ d₀ * p C₁ c₁ ∧ Commute (p C₀ c₀) (p D₀ d₀) := by
  intro p
  have hc {V W : I → StackFiniteLocallyFreeModule Y.X} {v t : I → ℕ}
      (hv : ∀ i x, ∀ a : x.base, ((V i).pullback x).rank a = v i)
      (ht : ∀ i x, ∀ a : x.base, ((W i).pullback x).rank a = t i) (i j : I) :
      Commute (Eu[X, π, V i, v i, χ i]) (Eu[X, π, W j, t j, χ j]) :=
    commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
      (stackFiniteLocallyFree_pullback_rank π (V i) (v i) (hv i))
      (stackFiniteLocallyFree_pullback_rank π (W j) (t j) (ht j)) _ _ _ _
  have splitProd {R : Type 1} [Monoid R] (f g : I → R) (hg : ∀ i j, Commute (g i) (f j)) :
      (L.map f).prod * (L.map g).prod = (L.map fun i => f i * g i).prod :=
    (List.prod_map_mul_of_pairwise_commute (List.pairwise_of_forall hg)).symm
  constructor
  · dsimp only [p]
    rw [splitProd _ _ (hc rD₁ rC₀), splitProd _ _ (hc rC₁ rD₀)]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    obtain ⟨C, D, ⟨_, _, hc₁, hc₀, ⟨ec₁⟩, ⟨ec₀⟩⟩, ⟨_, _, hd₁, hd₀, ⟨ed₁⟩, ⟨ed₀⟩⟩, ⟨e⟩⟩ := h i hi
    exact weightFactorCap_twoTerm_negOne X hY gp π C D e hc₁ hc₀ hd₁ hd₀
      (C₁ i) (C₀ i) (D₁ i) (D₀ i) _ _ _ _ (rC₁ i) (rC₀ i) (rD₁ i) (rD₀ i) ec₁ ec₀ ed₁ ed₀ (χ i)
  · refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    exact hc rC₀ rD₀ i j

/-- Successive node cuts in any order, with the glued complex replaced by any two-term complex
isomorphic to it in the derived category. This includes the case of no cut at all. -/
theorem bigJFixed_moving_exchange (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (gp : GeometricPoint (OnBase F).X) (L : List (Fin r →₀ ℤ)) (hL : 0 ∉ L)
    {m q : ℕ} (u : Fin q ↪ Fin m)
    (W₁ W₀ : Fin (q + 1) → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (w₁ w₀ : Fin (q + 1) → (Fin r →₀ ℤ) → ℕ)
    (N S : Fin q → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (n s : Fin q → (Fin r →₀ ℤ) → ℕ)
    (rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (K : Fin (q + 1) → (Fin r →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase F).X) ℤ)
    (hK : ∀ j, ∀ i ∈ L, Two[K j i, W₁ j i, W₀ j i])
    (tri : ∀ j, ∀ i ∈ L, ∃ P S' : DifferentialStackModules (OnBase F).X, FLF[P] ∧ FLF[S'] ∧
      Nonempty (EtaleOf (N j i) ≅ P.dual) ∧ Nonempty (EtaleOf (S j i) ≅ S'.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules (OnBase F).X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ DerivedCategory.Q.obj (K j.succ i))
      (b : DerivedCategory.Q.obj (K j.succ i) ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj S' ⟶ DerivedCategory.Q.obj (K j.castSucc i))
      (f : DerivedCategory.Q.obj (K j.castSucc i) ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj S')⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _)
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
    let a₀ := p (W₀ (Fin.last q)) (w₀ (Fin.last q))
    let a₁ := p (W₁ (Fin.last q)) (w₁ (Fin.last q))
    let g₀ := p D₀ d₀
    let g₁ := p D₁ d₁
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A) := by
  intro X π χ p V U R e w hv hu hr he hN hS free ψ E δ A D a₀ a₁ g₀ g₁
  cases q with
  | zero =>
    have hf : ∀ i, i ∈ free := fun i => by simp [free]
    have hA : A = 1 := List.prod_eq_one fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ite_eq_left (hf i)
    have hD : D = 1 := List.prod_eq_one fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ite_eq_left (hf i)
    have key := bigJFixed_weights_compare X (Y := OnBase F) hF.1 gp π L χ (W₁ 0) (W₀ 0) D₁ D₀
      (w₁ 0) (w₀ 0) d₁ d₀ (rW₁ 0) (rW₀ 0) rD₁ rD₀ fun i hi => by
        obtain ⟨K', h, ⟨e⟩⟩ := alt i hi
        exact ⟨K 0 i, K', hK 0 i hi, h, ⟨e.symm⟩⟩
    rw [hA, hD, mul_one, mul_one]
    exact ⟨key.1, Commute.one_left _, key.2⟩
  | succ q =>
    have stage : ∀ (j : Fin (q + 2)), ∀ i ∈ L,
        ∃ K' : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
          Two[K', Fin.cons (α := fun _ => (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
              D₁ (fun j => W₁ j.succ) j i,
            Fin.cons (α := fun _ => (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
              D₀ (fun j => W₀ j.succ) j i] ∧
          Nonempty (DerivedCategory.Q.obj (K j i) ≅ DerivedCategory.Q.obj K') := by
      intro j i hi
      refine Fin.cases ?_ (fun j => ?_) j
      · obtain ⟨K', h, ⟨e⟩⟩ := alt i hi
        exact ⟨K', h, ⟨e.symm⟩⟩
      · exact ⟨K j.succ i, hK j.succ i hi, ⟨Iso.refl _⟩⟩
    refine bigJFixed_moving_ordered F hF hd gp L hL u
      (Fin.cons D₁ fun j => W₁ j.succ) (Fin.cons D₀ fun j => W₀ j.succ)
      (Fin.cons d₁ fun j => w₁ j.succ) (Fin.cons d₀ fun j => w₀ j.succ) N S n s
      (Fin.cases rD₁ fun j => rW₁ j.succ) (Fin.cases rD₀ fun j => rW₀ j.succ) rN rS
      (fun j i hi => ?_) V U R e w hv hu hr he hN hS
    obtain ⟨P, S', hP, hS', eN, eS, ht⟩ := tri j i hi
    obtain ⟨C, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, ⟨eC⟩⟩ := stage j.succ i hi
    obtain ⟨C', ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩, ⟨eC'⟩⟩ := stage j.castSucc i hi
    exact ⟨C, C', P, S', _, _, eC, eC', h₁, h₂, g₁, g₂, hP, hS', h₃, h₄, g₃, g₄,
      h₅, h₆, g₅, g₆, eN, eS, ht⟩

end HodgeAtoms
