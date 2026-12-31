module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.oriented_real_vector_bundle
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator

/-!
# Thom class of an oriented real vector bundle

A Thom class with integral coefficients of an oriented real vector bundle `E → B` with model fiber
`F` over a topological space is a class `u ∈ Hᵈ(E, E ∖ 0; ℤ)`, where `d = dim F`, restricting
on every fiber pair `(E_b, E_b ∖ {0})` to the positive
generator selected by the orientation of `E_b` (Hatcher §4.D; Bredon VI.11–12).

The definition is stated on Tau Ceti's Thom class `TauCeti.VectorBundleOrientation.thomClassOfModel`
of the orientation, normalized by an orientation `ω` of the model fiber and by the positive generator
of `Hᵈ(F, F ∖ {0}; ℤ)` selected by `ω` (`HodgeAtoms.orientedLocalGenerator`). The fiberwise form
(a Thom class in the sense of `TauCeti.IsThomClass` restricting on each fiber pair to the positive
generator selected by the fiber orientation) is the bridge lemma
`HodgeAtoms.isOrientedThomClass_iff_fiberwise`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Module TauCeti

namespace HodgeAtoms

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Thom class of an oriented real vector bundle** (integral coefficients). Let `B` be a
topological space and `o` orient the fibers of `E → B` with index type `Fin n`. A class
`u ∈ Hᵈ(E, E ∖ 0; ℤ)`, where `d = dim F`, is an oriented Thom class if for every `b : B` and
every orientation `ω` of the model fiber `F` indexed by `Fin n`, it equals
`TauCeti.VectorBundleOrientation.thomClassOfModel` normalized by `ω` and the positive generator
selected by `ω`. The fiber over `b` gives `n = d` for reindexing `ω` in
`HodgeAtoms.orientedLocalGenerator`. The condition is vacuous when `B` is empty.
The fiberwise characterization is `HodgeAtoms.isOrientedThomClass_iff_fiberwise`. -/
@[blueprint "def.thom_class"]
def IsOrientedThomClass {n : ℕ}
    (o : OrientedRealVectorBundle B F E (Fin n))
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (finrank ℝ F)) : Prop :=
  ∀ (b : B) (ω : Orientation ℝ F (Fin n)),
    have hn : Fintype.card (Fin n) = finrank ℝ F :=
      (o.fiberRank b).symm.trans ((trivializationAt F E b).linearEquivAt ℝ b
        (FiberBundle.mem_baseSet_trivializationAt' b)).finrank_eq
    u = o.toVectorBundleOrientation.thomClassOfModel hn ω
      (orientedLocalGenerator F (finrank ℝ F)
        (ω.reindex ℝ F (finCongr (by simpa using hn)))
        (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm))

end HodgeAtoms
