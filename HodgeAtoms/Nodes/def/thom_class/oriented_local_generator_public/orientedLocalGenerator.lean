module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator

/-!
# The positive generator of local cohomology selected by an orientation

For a real topological vector space `V` of dimension `d` with an orientation `ov`, the positive
generator of `Hᵈ(V, V ∖ {0}; ℤ) ≅ ℤ` selected by `ov`, computed through a continuous linear
equivalence `L : V ≃L[ℝ] ℝᵈ`. This is the Kronecker-dual class that Tau Ceti attaches to a local
orientation (`TauCeti.LocalOrientation.cohomologyClass`), read through `L` and transported across
the ℤ / ULift ℤ coefficient equivalence. In positive degree the local orientation is the
oriented-chart generator of `L` carrying `ov`; in degree 0 it is the point-class generator signed
by `ov`.
-/

@[expose] public section

noncomputable section

-- The finite-dimensional instance below is used only to feed a typeclass argument of
-- `Orientation.eq_or_eq_neg`; proof irrelevance makes the `letI` harmless.
set_option linter.style.haveILetI false

open CategoryTheory Module TauCeti

namespace HodgeAtoms



/-- The local orientation of `V` at `0` selected by `ov`, read through `L`. In positive degree it
is the oriented-chart generator of `L` carrying `ov`; in degree 0 it is the point-class generator,
negated when `ov` is the negative orientation. Tau Ceti's `cohomologyClass` then provides the
dual cohomology class in every dimension, including zero. -/
noncomputable def orientedLocalOrientation (V : Type) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [T1Space V] :
    (d : ℕ) → Orientation ℝ V (Fin d) → (V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) →
      LocalOrientation V 0 d
  | 0, ov, L => by
    classical
    let φ := L.toHomeomorph.toOpenPartialHomeomorph
    let hx : (0 : V) ∈ φ.source := Set.mem_univ _
    let hE : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
    haveI : T2Space V := L.toHomeomorph.isEmbedding.t2Space
    let o₀ : LocalOrientation V 0 0 := localOrientationOfZeroDimChart φ hx hE
    exact if ov = positiveOrientation then o₀ else -o₀
  | m + 1, ov, L =>
    let φ := L.toHomeomorph.toOpenPartialHomeomorph
    let hx : (0 : V) ∈ φ.source := Set.mem_univ _
    φ.localOrientationOfOrientedChart hx
      (ov.map (Fin (m + 1)) L.toLinearEquiv) finrank_euclideanSpace_fin

/-- The positive generator of `Hᵈ(V, V ∖ {0}; ℤ)` selected by an orientation `ov` of `V`, read
through a continuous linear equivalence `L : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)`. It is the
Kronecker-dual class `TauCeti.LocalOrientation.cohomologyClass` of the local orientation selected
by `ov` and `L`, transported across the ℤ / ULift ℤ coefficient equivalence. -/
@[blueprint "oriented_local_generator"]
def orientedLocalGenerator (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T1Space V] : (d : ℕ) → Orientation ℝ V (Fin d) → (V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) →
      (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) d :=
  fun d ov L =>
    let P := TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)
    let φ := L.toHomeomorph.toOpenPartialHomeomorph
    let liftClass (o : LocalOrientation V 0 (finrank ℝ (EuclideanSpace ℝ (Fin d)))) :=
      (singularCohomologyPairULiftIso ℤ ℤ P _).hom (o.cohomologyClass φ (Set.mem_univ _))
    (Eq.rec (motive := fun n _ => LocalOrientation V 0 n →
      P.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
      liftClass finrank_euclideanSpace_fin) (orientedLocalOrientation V d ov L)


end HodgeAtoms
