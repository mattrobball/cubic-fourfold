module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_finish

public noncomputable section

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
set_option cleanup.letToHave false

local notation "PB" => stackFiniteLocallyFree_pullback
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "tw(" Q "," π "," E "," b ")" => stackFiniteLocallyFree_tensor (PB π E)
    (PB (stackActionQuotientForget Tgrp (Q).stack (Q).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm b))

/-- Transport the branch twists of the ordered comparison to the chosen quotient
lines and include the evaluation equality on the same presentation. -/
theorem capJointMarks (X Q Z : AffineEquivariantDMStack ℂ 1)
    {D F : StackInGroupoids.{0}} (πQ : StackInGroupoids.Hom (Quo[Q]).X D)
    (π : StackInGroupoids.Hom (Quo[Z]).X F)
    (inc₀ : X.action.action ⟶ Q.action.action) (f : X.action.action ⟶ Z.action.action)
    {m b : ℕ} (σ : Fin b → Fin m) (free : Finset (Fin m))
    (C : Fin (m+1) → StackFiniteLocallyFreeModule D)
    (B : Fin b → StackFiniteLocallyFreeModule D)
    (chars : Fin b → ULift.{0} (Fin 1) →₀ ℤ)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (ha : A₀ = fun l => tw(Q,πQ,B l,chars l))
    (τ : Tgrp ⟶ Tgrp) (Lold : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X)
    {R : Prop} (ev : R)
    (lines :
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (PB π E) 1 a)
    ∃ L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X,
    (∀ l x t, ((L₀ l).pullback x).rank t = 1) ∧
    let pb := fun l => PB (equivariantQuotientMap X Z f) (L₀ l)
    let p := equivariantQuotientMap X Q inc₀
    (∀ l : Fin b, σ l ∈ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p (PB πQ (C (σ l).castSucc))).carrier)) ∧
    Nonempty ((pb (Fin.last b)).carrier ≅ (PB p (PB πQ (C (Fin.last m)))).carrier) ∧
    (∀ l : Fin b, σ l ∉ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p tw(Q,πQ,B l,chars l)).carrier)) ∧
    ∀ l, ∃ E a b, τ ≫ chr a = chr b ∧ localizedEquivariantChernCap Z (Lold l) 1 = eu E a ∧
      localizedEquivariantChernCap Z (L₀ l) 1 = eu E b) :
    let VQ := fun i => stackFiniteLocallyFree_pullback πQ (C i)
    let p := equivariantQuotientMap X Q inc₀
    let V₀ := fun i => stackFiniteLocallyFree_pullback p (VQ i)
    ∃ L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X,
    (∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1) ∧
    let pb := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Z f) (L₀ i)
    let br := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q inc₀) (A₀ i)
    (∀ i : Fin b, σ i ∈ free → Nonempty (((pb i.castSucc).carrier ≅ (V₀ (σ i).castSucc).carrier))) ∧
    Nonempty (((pb (Fin.last b)).carrier ≅ (V₀ (Fin.last m)).carrier)) ∧
    (∀ i : Fin b, σ i ∉ free → Nonempty (((pb i.castSucc).carrier ≅ (br i).carrier))) ∧
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z
      (stackFiniteLocallyFree_pullback π E) 1 a)
    (∀ i, ∃ B a a', τ ≫ chr a = chr a' ∧ localizedEquivariantChernCap Z (Lold i) 1 = eu B a ∧
      localizedEquivariantChernCap Z (L₀ i) 1 = eu B a') ∧
    R := by
  subst A₀
  obtain ⟨L,rl,ls,ll,lb,twist⟩ := lines
  exact ⟨L,rl,ls,ll,lb,twist,ev⟩

end HodgeAtoms.BigJAssembly
