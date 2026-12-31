module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_stages
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_iterated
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

/-- Choose the values of `V` at the occupied slots, followed by its last value. -/
theorem bigJFixed_occupied_slot_values {α : Type*} {m q : ℕ} (u : Fin q ↪ Fin m) (V : Fin (m + 1) → α)
    (P : α → Prop) (h : ∀ i, P (V i)) :
    ∃ V' : Fin (q + 1) → α, (∀ j : Fin q, V' j.castSucc = V (u j).castSucc) ∧ ∀ i, P (V' i) := by
  refine ⟨Fin.snoc (α := fun _ => α) (fun j => V (u j).castSucc) (V (Fin.last m)),
    fun j => Fin.snoc_castSucc (α := fun _ => α) _ _ j, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    exact h _
  · rw [Fin.snoc_castSucc]
    exact h _

/-- Successive node cuts in any order. The embedding `u` lists the occupied slots in the order in
which they are cut, so stage `0` is the glued complex and stage `q` the fully cut one. The node and
smoothing caps in the conclusion are multiplied in the original order of the slots, with the
identity at every free slot. -/
theorem bigJFixed_moving_ordered (F : FppfSliceStack (Spec (CommRingCat.of k)))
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
    (tri : ∀ j, ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ)
      (P Q : DifferentialStackModules (OnBase F).X)
      (A E : DerivedCategory (DifferentialStackModules (OnBase F).X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (W₁ j.succ i) ≅ (C.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ j.succ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (W₁ j.castSucc i) ≅ (D.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ j.castSucc i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N j i) ≅ P.dual) ∧ Nonempty (EtaleOf (S j i) ≅ Q.dual) ∧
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
    let a₀ := p (W₀ (Fin.last q)) (w₀ (Fin.last q))
    let a₁ := p (W₁ (Fin.last q)) (w₁ (Fin.last q))
    let g₀ := p (W₀ 0) (w₀ 0)
    let g₁ := p (W₁ 0) (w₁ 0)
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A) := by
  intro X π χ p V U R e w hv hu hr he hN hS free ψ E δ A D a₀ a₁ g₀ g₁
  refine (bigJFixed_occupied_slot_values u V (fun v => ∀ x, ∀ t : x.base, (v.pullback x).rank t = 1) hv).elim
    fun V' h => ?_
  have hV' := h.1
  have key := bigJFixed_moving_iterated F hF hd gp L hL (∅ : Finset (Fin q)) W₁ W₀ w₁ w₀ N S n s
    rW₁ rW₀ rN rS (fun j h => absurd h (Finset.notMem_empty j)) (fun j _ => tri j) V'
    (fun j => U (u j)) (fun j => R (u j)) (fun j => e (u j)) (fun j => w (u j)) h.2
    (fun j _ => hu j) (fun j _ => hr j) (fun j _ => he j) (fun j _ => hN j)
    (fun j _ => by rw [hV' j]; exact hS j)
  obtain ⟨hA, hD⟩ := bigJFixed_ordered_caps X u V U R e w hv hu hr he
  simp only [Finset.notMem_empty, ↓reduceIte, hV'] at key
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun z => a₀ * z * g₁) hD).trans
      (key.1.trans (congrArg (fun z => g₀ * z * a₁) hA).symm)
  · exact (congrArg (fun z => Commute z g₀) hD).mpr key.2.1
  · exact (congrArg (fun z => Commute a₀ (g₀ * z)) hA).mpr key.2.2

end HodgeAtoms
