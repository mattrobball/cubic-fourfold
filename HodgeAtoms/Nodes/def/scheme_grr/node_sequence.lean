module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.SchemeShortExact
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
public import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingImmersion
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import HodgeAtoms.Nodes.«def».scheme_grr.node_sheaf_sequence
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FlatDimensionFormula
import StacksFrontier.AlgebraicGeometry.SmoothAtJacobian.StalkCriterion
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.SingularLocus
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimConormalRank
import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.Sheaf
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType
import StacksFrontier.AlgebraicGeometry.Duality.CurveFamilyDualizing.SyntomicOverField
import StacksFrontier.AlgebraicGeometry.Thickenings.UnramifiedPairSplitConormalSequence
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.BundleBaseChangeTwist
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-! # The conormal sequence and the node sequence of an embedded nodal family -/

public section

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.ConormalSequenceRight
open Stacks.AlgebraicGeometry (relativeSingularIdeal IsAtWorstNodalOfRelativeDimensionOne)
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)

universe u

namespace HodgeAtoms.SchemeGRR

/-- The smooth locus of a nodal family is the complement of the zeros of its singular ideal. -/
private theorem mem_smoothLocus_iff {X V : Scheme.{u}} (f : X ⟶ V)
    [LocallyOfFinitePresentation f] (hf : IsAtWorstNodalOfRelativeDimensionOne f) (x : X) :
    x ∈ f.smoothLocus ↔ x ∉ (relativeSingularIdeal f).support := by
  have := Stacks.Duality.SyntomicOverField.flat_of_syntomicOfRelativeDimension hf.1
  have hd := Stacks.AlgebraicGeometry.relativeDimension_of_topologicalKrullDimAt_fiber_eq' f (d := 1) hf.1.2
  have h := Stacks.AlgebraicGeometry.mem_fittingIdeal_relativeDifferentials_iff_not_smoothAt f 1 hd x
  rw [Scheme.IdealSheafData.range_subschemeι, Nat.cast_one] at h
  have h' := Stacks.SmoothAtJacobian.condition1_iff_mem_smoothLocus f x
  exact h'.symm.trans (not_iff_not.mp (h.symm.trans not_not.symm))

/-- The terms of the conormal sequence. -/
private theorem conormal_facts {X P V : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i] (p : P ⟶ V)
    (r : ℕ) [SmoothOfRelativeDimension (r + 1) p] (hi : IsRegularClosedImmersionOfCodim i r) :
    Epi (conormalShortComplex i p).g ∧
      IsFiniteLocallyFreeOfRank.{u, u, u} (conormalShortComplex i p).X₁ r ∧
      IsFiniteLocallyFreeOfRank.{u, u, u} (conormalShortComplex i p).X₂ (r + 1) ∧
      (conormalShortComplex i p).X₁.IsQuasicoherent ∧ (conormalShortComplex i p).X₂.IsQuasicoherent ∧
      (conormalShortComplex i p).X₃.IsQuasicoherent ∧ (conormalShortComplex i p).X₃.IsFiniteType := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (r + 1) p
  have : LocallyOfFiniteType (i ≫ p) := inferInstance
  have h₂ := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials p (r + 1)
  have h₂' : IsFiniteLocallyFreeOfRank.{u, u, u} (conormalShortComplex i p).X₂ (r + 1) :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback i _ (r + 1)
  have h₁ : IsFiniteLocallyFreeOfRank.{u, u, u} (conormalShortComplex i p).X₁ r :=
    IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
      (Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso i).symm
      (hi.isFiniteLocallyFreeOfRank_conormalModule i)
  have := h₁.isFiniteLocallyFree
  have := h₂'.isFiniteLocallyFree
  exact ⟨epi_conormalShortComplex_g i p, h₁, h₂', Stacks.Chow.isQuasicoherent_of_isFiniteLocallyFree _,
    Stacks.Chow.isQuasicoherent_of_isFiniteLocallyFree _,
    Stacks.AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentials (i ≫ p),
    Stacks.AlgebraicGeometry.Scheme.Hom.isFiniteType_relativeDifferentials (i ≫ p)⟩

/-- Let `f = i ≫ p` be a family on a locally Noetherian scheme `X`, embedded in a smooth family of
dimension `r + 1` as a local complete intersection of codimension `r`, whose singular locus is cut out
by regular sequences of length two. The conormal sequence of the embedding is exact on the left. -/
theorem conormalSequence_nodal {X P V : Scheme.{u}} [IsLocallyNoetherian X] (i : X ⟶ P)
    [IsClosedImmersion i] (p : P ⟶ V) (r : ℕ) [SmoothOfRelativeDimension (r + 1) p]
    (hi : IsRegularClosedImmersionOfCodim i r)
    (hs : IsRegularClosedImmersionOfCodim (relativeSingularIdeal (i ≫ p)).subschemeι 2) :
    (conormalShortComplex i p).ShortExact := by
  obtain ⟨h₀, h₁, h₂, q₁, q₂, q₃, t₃⟩ := conormal_facts i p r hi
  exact shortExact_of_fittingIdeal_regular _ (conormalShortComplex_exact i p) h₀ h₁ h₂ hs

/-- In the same situation let `ω` be a line bundle on `X` which is the bundle of relative
differentials where `f` is smooth. The sequence from the relative differentials to `ω` and to the
restriction of `ω` to the nodes is exact. -/
theorem nodeSequence_nodal {X P V : Scheme.{u}} [IsLocallyNoetherian X] (i : X ⟶ P)
    [IsClosedImmersion i] (p : P ⟶ V) (r : ℕ) [SmoothOfRelativeDimension (r + 1) p]
    (hi : IsRegularClosedImmersionOfCodim i r) [LocallyOfFinitePresentation (i ≫ p)]
    (hf : IsAtWorstNodalOfRelativeDimensionOne (i ≫ p))
    (hs : IsRegularClosedImmersionOfCodim (relativeSingularIdeal (i ≫ p)).subschemeι 2)
    (ω : X.Modules) (hω : IsFiniteLocallyFreeOfRank.{u, u, u} ω 1)
    (e : Nonempty ((Scheme.Modules.restrictFunctor (i ≫ p).smoothLocus.ι).obj ω ≅
      (Scheme.Modules.restrictFunctor (i ≫ p).smoothLocus.ι).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ p)))) :
    ∃ (φ : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ p) ⟶ ω)
      (h : φ ≫ (Scheme.Modules.pullbackPushforwardAdjunction
        (relativeSingularIdeal (i ≫ p)).subschemeι).unit.app ω = 0),
      (ShortComplex.mk φ _ h).ShortExact := by
  obtain ⟨h₀, h₁, h₂, q₁, q₂, q₃, t₃⟩ := conormal_facts i p r hi
  have := hω.isFiniteLocallyFree
  have : ω.IsQuasicoherent := Stacks.Chow.isQuasicoherent_of_isFiniteLocallyFree _
  have : ω.IsFiniteType := Stacks.AlgebraicGeometry.CoherenceCriteria.isFiniteType_of_isFiniteLocallyFree ω
  obtain ⟨e⟩ := e
  exact exists_shortExact_of_fittingIdeal_regular (conormalShortComplex i p)
    (conormalShortComplex_exact i p) h₀ h₁ h₂ hs ω hω (i ≫ p).smoothLocus
    (mem_smoothLocus_iff _ hf) e

end HodgeAtoms.SchemeGRR
