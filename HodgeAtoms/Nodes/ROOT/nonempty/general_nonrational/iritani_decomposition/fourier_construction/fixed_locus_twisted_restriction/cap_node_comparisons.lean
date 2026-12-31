module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_tower_stages
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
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

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization
local notation "Laur" => LaurentPolynomial ℂ

local notation "PB(" a ")" => (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map a).hom).toRingHom

local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated

/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Char" => (ULift.{0} (Fin 1) →₀ ℤ)



/-- Combine the node identities indexed by arms with the line identities indexed
by occupied slots. Keep the resulting stage predicate on exactly these bundles. -/
theorem capNodeComparisons (X Q : AffineEquivariantDMStack ℂ 1)
    (p : StackInGroupoids.Hom (Quo[X]).X (Quo[Q]).X)
    {m n : ℕ} (u : Fin n ↪ Fin m) (free : Finset (Fin m))
    (hfree : free = (Finset.univ.map u)ᶜ)
    (node : Fin m → EndCap[Q]) (units : Fin m → (EndCap[Q])ˣ)
    (V : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ)
    (stage : (Fin m → ℕ) → (Fin (m+1) → StackFiniteLocallyFreeModule (Quo[X]).X) →
      (Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) →
      (Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) → Prop)
    (normal : Fin n → EndCap[Q])
    (hn : ∀ j, node (u j) = normal j)
    (hr : ∀ i ∉ free, ∀ x t, ((RQ i).pullback x).rank t = e i)
    (he : ∀ j, localizedEquivariantChernCap Q (RQ (u j)) (e (u j)) = normal j)
    (st : stage e (fun i => PB p (V i)) (fun i => PB p (UQ i)) (fun i => PB p (RQ i)))
    (hu : ∀ i ∉ (Finset.univ.map u)ᶜ, (units i : EndCap[Q]) = localizedEquivariantChernCap Q (UQ i) 1)
    (ru : ∀ i ∉ (Finset.univ.map u)ᶜ, ∀ x t, ((UQ i).pullback x).rank t = 1)
    (nil : ∀ i, IsNilpotent (localizedEquivariantChernCap X (PB p (V i)) 1))
    (unit : ∃ a : Fin m → (EndCap[X])ˣ, ∀ i ∉ (Finset.univ.map u)ᶜ,
       (a i : EndCap[X]) = localizedEquivariantChernCap X (PB p (UQ i)) 1) :
    ∃ (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ),
    (∀ i ∉ free, node i = localizedEquivariantChernCap Q (RQ i) (e i)) ∧
    (∀ i ∉ free, (units i : EndCap[Q]) = localizedEquivariantChernCap Q (UQ i) 1) ∧
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((UQ i).pullback x).rank t = 1) ∧
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((RQ i).pullback x).rank t = e i) ∧
    let V₀ := fun i => stackFiniteLocallyFree_pullback p (V i)
    let U := fun i => stackFiniteLocallyFree_pullback p (UQ i)
    let R := fun i => stackFiniteLocallyFree_pullback p (RQ i)
    ∃ u' : Fin m → (EndCap[X])ˣ,
    (∀ i ∉ free, IsNilpotent (localizedEquivariantChernCap X (V₀ i.castSucc) 1)) ∧
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) ∧
    stage e V₀ U R := by
  obtain ⟨a,ha⟩ := unit
  have mem (i) (h : i ∉ free) : i ∉ (Finset.univ.map u)ᶜ := hfree ▸ h
  refine ⟨UQ, RQ, e, ?_, fun i h => hu i (mem i h), fun i h => ru i (mem i h),
    hr, a, fun i _ => nil _, fun i h => ha i (mem i h), st⟩
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, u j = i := by simpa using mem i hi
  exact (hn j).trans (he j).symm

end HodgeAtoms.BigJAssembly
