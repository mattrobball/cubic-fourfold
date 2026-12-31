module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme smooth over a field is smooth of relative dimension `d` on some open neighbourhood
of each point, and its local dimension there is `d`. -/
lemma smooth_near_relDim {P : Scheme.{u}} {k : Type u} [Field k]
    (q : P ⟶ Spec (CommRingCat.of k)) [Smooth q] (x : P) :
    ∃ d : ℕ, ∃ (V : P.Opens) (_ : x ∈ V), SmoothOfRelativeDimension d (V.ι ≫ q) ∧
      TauCeti.topologicalKrullDimAt P x = ((d : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨V, d, hx, hV⟩ := q.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  have hp : PureRelativeDimension d (V.ι ≫ q) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension (V.ι ≫ q)).mp hV).2
  have h1 : TauCeti.IsPureDimensional d (V.toScheme : Type u) :=
    ((pureRelativeDimension_iff_of_field (V.ι ≫ q)).mp hp).2
  classical
  letI : (V.toScheme : Scheme).Over (Spec (.of k)) := OverClass.ofHom (V.ι ≫ q)
  have hV2 : (V.toScheme : Scheme) ↘ Spec (.of k) = V.ι ≫ q := rfl
  have hLFT : LocallyOfFiniteType (V.toScheme ↘ Spec (.of k)) := by
    rw [hV2]; infer_instance
  have hdimV : TauCeti.topologicalKrullDimAt (V.toScheme : Type u) ⟨x, hx⟩
      = ((d : ℕ∞) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional k h1 ⟨x, hx⟩
  have hdimP : TauCeti.topologicalKrullDimAt (V.toScheme : Type u) (⟨x, hx⟩ : V.toScheme)
      = TauCeti.topologicalKrullDimAt P x :=
    Topology.IsOpenEmbedding.topologicalKrullDimAt_eq
      (Scheme.Hom.isOpenEmbedding (V.ι : V.toScheme ⟶ P)) ⟨x, hx⟩
  exact ⟨d, V, hx, hV, hdimP.symm.trans hdimV⟩

/-- The local topological Krull dimension at the unique point of the spectrum of a field is `0`. -/
lemma dimAt_spec_field_zero (K : Type u) [Field K] (x : Spec (CommRingCat.of K)) :
    TauCeti.topologicalKrullDimAt (Spec (CommRingCat.of K)) x = 0 := by
  haveI : Subsingleton (Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  rw [TauCeti.topologicalKrullDimAt_eq_zero_of_isOpen_singleton (isOpen_discrete _)]

/-- The TauCeti and Stacks encodings of the local topological Krull dimension agree. -/
lemma tauCeti_topologicalKrullDimAt_eq_stacks {X : Type*} [TopologicalSpace X] (x : X) :
    TauCeti.topologicalKrullDimAt X x = Stacks.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf, ← Stacks.krullDimAt_eq_topologicalKrullDimAt]
  rfl

/-- The Stacks local dimension formula (Tag 0AFF) for a smooth morphism of schemes that are
locally of finite type over a field: the dimension of the source at a point is the dimension
of the target at its image plus the dimension of the fibre. -/
lemma dimAt_eq_add_fibre {P T : Scheme.{u}} {k : Type u} [Field k]
    (qT : T ⟶ Spec (CommRingCat.of k)) (qP : P ⟶ Spec (CommRingCat.of k)) (f : P ⟶ T)
    [Smooth f] (_hq : qP = f ≫ qT) [LocallyOfFiniteType qT] [LocallyOfFiniteType qP] (w : P) :
    TauCeti.topologicalKrullDimAt P w =
      TauCeti.topologicalKrullDimAt T (f w) +
        TauCeti.topologicalKrullDimAt (f.fiber (f w)) (f.asFiber w) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian qP
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian qT
  rw [tauCeti_topologicalKrullDimAt_eq_stacks, tauCeti_topologicalKrullDimAt_eq_stacks,
    tauCeti_topologicalKrullDimAt_eq_stacks]
  exact Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_add_topologicalKrullDimAt_fiber_of_smooth f w

end HodgeAtoms.Stack
