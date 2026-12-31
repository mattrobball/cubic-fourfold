module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.normalization_iso
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# A proper model morphism onto a model with reduced special fibre has connected fibres

Let `p : M ⟶ N` be a proper morphism of models over a discrete valuation ring `R` (same generic
fibre `C`). If the special fibre of `N` is reduced, then `p` is surjective and has geometrically
connected fibres. Indeed `N` is the relative normalization of itself in `M`
(`isIso_fromNormalization_of_isReduced_specialFiber`), so `p` is, up to that isomorphism, the
first factor of its Stein factorization, which has geometrically connected fibres. The image of
`p` is closed and contains the generic fibre of `N`, which is dense.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace HodgeAtoms.Stack

/-- For a proper morphism `p : M ⟶ N` of models over a discrete valuation ring `R` (with the same
generic fibre `C` over the fraction field `K`), if the special fibre of `N` is reduced, then the
underlying morphism of schemes of `p` has geometrically connected fibres and is surjective. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.connected_fibres"]
theorem geometricallyConnected_surjective_of_isReduced_specialFiber
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {M N : TauCeti.Model R K C toK} (p : M ⟶ N)
    [IsProper p.hom] [IsReduced (N.toBase.fiber (closedPoint (CommRingCat.of R)))] :
    GeometricallyConnected p.hom ∧ Surjective p.hom := by
  constructor
  · have := isIso_fromNormalization_of_isReduced_specialFiber p
    have h := Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper p.hom
    rw [← p.hom.toNormalization_fromNormalization]
    exact MorphismProperty.RespectsIso.postcomp @GeometricallyConnected _ _ h
  · have hclosed : IsClosed (Set.range p.hom) := p.hom.isClosedMap.isClosed_range
    have hdense : DenseRange N.genericι := N.genericι.denseRange
    have hsub : Set.range N.genericι ⊆ Set.range p.hom := by
      rintro _ ⟨x, rfl⟩
      exact ⟨M.genericι x, by rw [← Scheme.Hom.comp_apply, TauCeti.Model.genericι_hom]⟩
    have huniv : Set.range p.hom = Set.univ :=
      Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_minimal hsub hclosed)
    exact ⟨Set.range_eq_univ.mp huniv⟩

end HodgeAtoms.Stack
