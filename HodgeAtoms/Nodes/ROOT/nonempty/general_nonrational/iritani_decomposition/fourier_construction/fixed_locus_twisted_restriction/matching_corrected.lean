module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_caps
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
import Mathlib.RingTheory.Nilpotent.Basic
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type u} [Field k] {r : ℕ}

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

open CategoryTheory.Pretriangulated

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators r))
  (LocalizedEquivariantChow X)

/-- Compute a pushed, corrected matching class from its weight triangles.
Only the central cotangents at occupied slots need to be nilpotent.
The Euler products of node bundles are identified by grouping either
by flag or by character. -/
theorem bigJFixed_matching_corrected {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    {I : Type*} (L : List I) (χ : I → ULift.{u} (Fin r) →₀ ℤ)
    (C₁ C₀ D₁ D₀ N S : I → StackFiniteLocallyFreeModule Y.X) (c₁ c₀ d₁ d₀ n s : I → ℕ)
    (rC₁ : ∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = c₁ i)
    (rC₀ : ∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = c₀ i)
    (rD₁ : ∀ i x, ∀ t : x.base, ((D₁ i).pullback x).rank t = d₁ i)
    (rD₀ : ∀ i x, ∀ t : x.base, ((D₀ i).pullback x).rank t = d₀ i)
    (rN : ∀ i x, ∀ t : x.base, ((N i).pullback x).rank t = n i)
    (rS : ∀ i x, ∀ t : x.base, ((S i).pullback x).rank t = s i)
    (h : ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (P Q : DifferentialStackModules Y.X) (A E : DerivedCategory (DifferentialStackModules Y.X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (C₁ i) ≅ (C.X (-1)).dual) ∧ Nonempty (EtaleOf (C₀ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (D₁ i) ≅ (D.X (-1)).dual) ∧ Nonempty (EtaleOf (D₀ i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N i) ≅ P.dual) ∧ Nonempty (EtaleOf (S i) ≅ Q.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules Y.X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj Q ⟶ E) (f : E ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj Q)⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _) :
    let w := fun (V : I → StackFiniteLocallyFreeModule Y.X) (ρ : I → ℕ) (i : I) =>
      Eu[X, π, V i, ρ i, χ i]
    let p := fun V ρ => (L.map (w V ρ)).prod
    ∀ {Z H : Type*} [AddCommGroup Z] [AddCommMonoid H]
      (push : LocalizedEquivariantChow X →+ Z) (test : Z →+ H) (x : Z)
      (y z : LocalizedEquivariantChow X),
    (∀ w, x = push w ↔ push (p D₀ d₀ w) = push (p D₁ d₁ y)) →
    Function.Injective ⇑(p C₀ c₀) → p C₀ c₀ z = p C₁ c₁ y →
    ∀ {m : ℕ} (free : Finset (Fin m)) (k₀ : Fin m → ℕ) (j : ℕ)
      (V : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X)
      (e : Fin m → ℕ) (u' : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((U i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) →
    let ψ := fun i => localizedEquivariantChernCap X (V i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let δ := fun i => if i ∈ free then (1 : EndCap[X]) else -ψ i.castSucc - (u' i : EndCap[X])
    let F := (List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k₀ i else 1).prod
    (∀ i ∉ free, IsNilpotent (ψ i.castSucc)) →
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    p N n = (List.ofFn E).prod → p S s = (List.ofFn δ).prod →
    ∀ cap : Z →+ Z, (∀ w, cap (push w) = push ((F * ψ (Fin.last m) ^ j) w)) →
    test (cap x) =
      ∑ᶠ t : Fin m → ℕ, test (push (((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : EndCap[X]) else 0)
          else (-1 : EndCap[X]) ^ (t i + 1) * E i *
            (↑(u' i ^ (-(t i : ℤ) - 1)) : EndCap[X])).prod) z)) := by
  intro w p Z H _ _ push test x y z hx hi hz m free k₀ j V U R e u' hv hu hr ψ E δ F hn he hN hS cap hcap
  have hψ (i l) : Commute (ψ i) (ψ l) :=
    commute_localizedEquivariantChernCap X _ _ (hv i) (hv l) _ _
  have hU (i) (a : i ∉ free) (l) : Commute (u' i : EndCap[X]) (ψ l) := by
    rw [he i a]
    exact commute_localizedEquivariantChernCap X _ _ (hu i a) (hv l) _ _
  have hE (i) (a : i ∉ free) (l) : Commute (E i) (ψ l) := by
    simp only [E, ite_eq_right a]
    exact commute_localizedEquivariantChernCap X _ _ (hr i a) (hv l) _ _
  have hd (i) : IsUnit (δ i) := by
    by_cases a : i ∈ free
    · simp [δ, a]
    simp only [δ, ite_eq_right a, sub_eq_add_neg]
    exact (hn i a).neg.isUnit_add_right_of_commute (u' i).isUnit.neg
      (hU i a _).symm.neg_left.neg_right
  let d := fun i => (hd i).unit
  have hd' (i) : (d i : EndCap[X]) = δ i := (hd i).unit_spec
  have hδ {q : EndCap[X]} (i) (hv' : Commute (ψ i.castSucc) q)
      (hu' : i ∉ free → Commute (u' i : EndCap[X]) q) : Commute (δ i) q := by
    by_cases a : i ∈ free
    · simpa only [δ, ite_eq_left a] using Commute.one_left q
    simpa only [δ, ite_eq_right a] using hv'.neg_left.sub_left (hu' a)
  have hde (i l) : Commute (d i : EndCap[X]) (E l) := by
    rw [hd']
    by_cases b : l ∈ free
    · simp [E, b, Commute.one_right]
    refine hδ i (hE l b _).symm fun a => ?_
    rw [he i a]
    simp only [E, ite_eq_right b]
    exact commute_localizedEquivariantChernCap X _ _ (hu i a) (hr l b) _ _
  have hdd (i l) : Commute (d i : EndCap[X]) (d l : EndCap[X]) := by
    rw [hd', hd']
    apply hδ i
    · exact (hδ l (hψ _ _) fun b => hU l b _).symm
    intro a
    refine (hδ l (hU i a _).symm fun b => ?_).symm
    rw [he i a, he l b]
    exact commute_localizedEquivariantChernCap X _ _ (hu l b) (hu i a) _ _
  choose bound hbound using (show ∀ i, ∃ b : ℕ, i ∉ free → ψ i.castSucc ^ b = 0 from by
    intro i
    by_cases a : i ∈ free
    · exact ⟨0, fun h' => False.elim (h' a)⟩
    obtain ⟨b, hb⟩ := hn i a
    exact ⟨b, fun _ => hb⟩)
  have good (l : List (EndCap[X])) (hl : ∀ a ∈ l, IsUnit a) : Function.Injective ⇑l.prod := by
    induction l with
    | nil => exact Function.injective_id
    | cons a l ih =>
      obtain ⟨v, rfl⟩ := hl a (by simp)
      intro x y eq
      apply ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      change (v : EndCap[X]) (l.prod x) = (v : EndCap[X]) (l.prod y) at eq
      have e' := congrArg (fun t => (↑v⁻¹ : EndCap[X]) t) eq
      change ((↑v⁻¹ : EndCap[X]) * v) (l.prod x) = ((↑v⁻¹ : EndCap[X]) * v) (l.prod y) at e'
      rw [Units.inv_mul] at e'
      exact e'
  have hp : Function.Injective ⇑(p S s) := by
    rw [hS]
    refine good _ fun a ha => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hd i
  have hw : p C₀ c₀ * p S s * p D₁ d₁ = p D₀ d₀ * p N n * p C₁ c₁ ∧
      Commute (p S s) (p D₀ d₀) ∧ Commute (p C₀ c₀) (p D₀ d₀ * p N n) :=
    bigJFixed_matching_weights X hY gp π L χ C₁ C₀ D₁ D₀ N S c₁ c₀ d₁ d₀ n s
      rC₁ rC₀ rD₁ rD₀ rN rS h
  refine bigJFixed_matching_caps push test x y z (p D₀ d₀) (p D₁ d₁) (p C₀ c₀) (p C₁ c₁)
    1 hx hz free k₀ j ψ E u' d bound ?_ hbound hE hU ?_ hψ hde hdd ?_ ?_ ?_ ?_ cap hcap
  · intro i a
    exact ⟨by simp [E, a], Units.ext (by simp [hd', δ, a])⟩
  · intro i a
    simp [hd', δ, a]
  · simp only [one_mul, hd', ← hS]
    exact hi.comp hp
  · simpa only [hd', ← hS] using hw.2.1
  · simpa only [← hN] using hw.2.2
  · simpa only [one_mul, hd', ← hS, ← hN] using hw.1

end HodgeAtoms.Stack
