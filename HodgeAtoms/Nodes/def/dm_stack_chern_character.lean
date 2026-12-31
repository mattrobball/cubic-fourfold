module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.ChernCharacter
import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Chern character operations, the Todd operations, and the Chern character operations of
bounded complexes, on the rational Chow groups of a separated finite-type Deligne–Mumford stack
`Y` over a field `K`.

* The first component is `ch_j(F) = P_{j,r}(c_1(F), …, c_r(F)) : CH_m(Y)_ℚ → CH_{m - j}(Y)_ℚ` for
  a finite locally free module `F` of constant rank `r`, where `P_{j,r}` is the Chern character
  polynomial: its value at the elementary symmetric polynomials is `(y_1^j + ⋯ + y_r^j) / j!`.
* The second component is `td_j(F)`, with the polynomial whose value at the elementary symmetric
  polynomials is the degree-`j` part of `∏ i, y_i / (1 - e^{-y_i})`.
* The third component is `ch_j(K) = ∑ i, (-1)^i ch_j(K^i)` for a bounded complex `K` with `K^i`
  finite locally free of constant rank `r i` (`E i` is a locally free module with a given
  isomorphism of its underlying module with `K^i`), zero outside the degrees `a ≤ i ≤ b`. -/
@[blueprint "def.dm_stack_chern_character"]
def dmStackChernCharacter
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y) :
    (∀ (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
      (_ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
      (j : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ))) ×
    (∀ (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
      (_ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
      (j : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ))) ×
    (∀ (C : CochainComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))) ℤ)
      (a b : ℤ) [C.IsStrictlyGE a] [C.IsStrictlyLE b]
      (E : ℤ → StackFiniteLocallyFreeModule Y.X) (_ : ∀ i, (E i).carrier ≅ C.X i) (r : ℤ → ℕ)
      (_ : ∀ (i : ℤ) (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((E i).pullback x).rank t = r i)
      (j : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ))) :=
  (fun F r hF j => chernPolynomialOperation Y hY F r hF (TauCeti.chernCharacterPolynomial r j) j,
   fun F r hF j => chernPolynomialOperation Y hY F r hF
      ((bernoulli'PowerSeries ℚ).multiplicativeSequence r j) j,
   fun _ a b _ _ E _ r hr j m => ∑ i ∈ Finset.Icc a b,
      i.negOnePow • chernPolynomialOperation Y hY (E i) (r i) (hr i)
        (TauCeti.chernCharacterPolynomial (r i) j) j m)

end HodgeAtoms.Stack
