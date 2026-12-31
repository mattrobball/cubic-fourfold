module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.Bernoulli
import all HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The three components of `dmStackChernCharacter`: the Chern character operations, the Todd
operations and the Chern character operations of bounded complexes. -/
@[blueprint "dm_stack_chern_character_def"]
theorem dmStackChernCharacter_def
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y) :
    (∀ (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r) (j : ℕ) (m : ℤ),
      (dmStackChernCharacter Y hY).1 F r hF j m =
        chernPolynomialOperation Y hY F r hF (TauCeti.chernCharacterPolynomial r j) j m) ∧
    (∀ (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r) (j : ℕ) (m : ℤ),
      (dmStackChernCharacter Y hY).2.1 F r hF j m =
        chernPolynomialOperation Y hY F r hF
          ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j) j m) ∧
    (∀ (C : CochainComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))) ℤ)
      (a b : ℤ) [C.IsStrictlyGE a] [C.IsStrictlyLE b]
      (E : ℤ → StackFiniteLocallyFreeModule Y.X) (e : ∀ i, (E i).carrier ≅ C.X i) (r : ℤ → ℕ)
      (hr : ∀ (i : ℤ) (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((E i).pullback x).rank t = r i)
      (j : ℕ) (m : ℤ),
      (dmStackChernCharacter Y hY).2.2 C a b E e r hr j m =
        ∑ i ∈ Finset.Icc a b,
          i.negOnePow • (dmStackChernCharacter Y hY).1 (E i) (r i) (hr i) j m) :=
  ⟨fun _ _ _ _ _ => by rfl, fun _ _ _ _ _ => by rfl, fun _ _ _ _ _ _ _ _ _ _ _ => by rfl⟩

end HodgeAtoms.Stack
