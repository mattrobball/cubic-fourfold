module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_product
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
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


attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ZeroObject

local notation "Cell(" f "," g ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory f g

local notation "Arr" => StackInGroupoids.Hom

local notation "Stk(" I ")" => (by exact (FixedComponentLocalizationInclusion.stack I) : FppfSliceStack SpecC)
/-- Combine the moving complexes of arms given with their inclusions, after
extending each to the common character lattice. The pieces are given up to an equation. -/
theorem capPositiveProductOfInclusion {n : ℕ} {U₀ : Fin n → AffineEquivariantDMStack ℂ 1}
    {L₀ : Fin n → StackOver SpecC} {ev : ∀ i, StackOver.Hom (L₀ i) (U₀ i).toStackOver}
    {c : ∀ i, ConnectedComponents (StackPoints (L₀ i).X)}
    (I : ∀ i, FixedComponentLocalizationInclusion (U₀ i) (ev i) (c i))
    (hI : ∀ i, IsSeparatedDMFiniteType (OnBase Stk(I i)))
    (count : Fin n → ℕ) (parts : ∀ i, Arm (I i).stack (I i).isDM (count i))
    {P : StackInGroupoids.{0}}
    (leftB rightB : Idx → StackFiniteLocallyFreeModule P) :
    let B := fun i => OnBase Stk(I i)
    ∀ (projA : ∀ i, Arr P (B i).X),
    let B₁ := fun i => Function.extend (parts i).s ((parts i).B (-1)) (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := fun i => Function.extend (parts i).s ((parts i).B 0) (fun _ => stackFiniteLocallyFree_zero _)
    (∀ (χ : Idx) (A : ∀ i, DerivedCategory (DifferentialStackModules (B i).X)),
      (∀ i, ∃ K : CochainComplex (DifferentialStackModules (B i).X) ℤ,
        Two[K,B₁ i χ,B₀ i χ] ∧ Nonempty (DerivedCategory.Q.obj K ≅ A i)) →
      ∀ {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (j : Arr D P)
        (gammaMap : ∀ i, Arr D (B i).X),
      (∀ i, Nonempty Cell(j.vcomp (projA i),gammaMap i)) →
      ∃ R : CochainComplex (DifferentialStackModules D) ℤ,
        Two[R,PB j (leftB χ),PB j (rightB χ)] ∧
        Nonempty (DerivedCategory.Q.obj R ≅ ⨁ fun i =>
          (dmStackDerivedPullback (gammaMap i) (hI i).1 hD).obj (A i))) →
    let proj : ∀ i, Arr P (OnBase (I i).stack).X := projA
    ∀ {Z D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (inc : Arr D Z) (pK : Arr Z P)
      (A : ∀ j, Idx → DerivedCategory (DifferentialStackModules (OnBase (I j).stack).X)),
    (∀ j, (parts j).s 0 = 0) →
    (∀ j, let C := fun l => Function.extend (parts j).s ((parts j).B l) (fun _ => stackFiniteLocallyFree_zero _)
      ∃ K : Idx → CochainComplex (DifferentialStackModules (OnBase (I j).stack).X) ℤ,
      (∀ i, i ≠ 0 → Two[K i,(C (-1) i),(C 0 i)]) ∧
      (∀ i, i ≠ 0 → Nonempty (A j i ≅ DerivedCategory.Q.obj (K ((parts j).s i)))) ∧
      (∀ i ∉ Set.range (parts j).s, IsZero (DerivedCategory.Q.obj (K i)))) →
    ∀ i ≠ 0, ∀ R : Fin n → DerivedCategory (DifferentialStackModules D),
    (∀ j, R j = (dmStackDerivedPullback (inc.vcomp (pK.vcomp (proj j))) (I j).isDM.1 hD).obj
      (Function.extend (parts j).s (A j) (fun _ => 0) i)) →
    ∃ K : CochainComplex (DifferentialStackModules D) ℤ,
      Two[K,PB (inc.vcomp pK) (leftB i),PB (inc.vcomp pK) (rightB i)] ∧
      Nonempty (DerivedCategory.Q.obj K ≅ ⨁ R) := by
  intro B projA B₁ B₀ ordered proj Z D hD inc pK A hs moving i hi R hR
  cases funext hR
  exact capPositiveProduct (fun i => (I i).stack) hI count parts
    leftB rightB projA ordered hD inc pK A hs moving i hi

end HodgeAtoms.BigJAssembly
