module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.HolomorphicUnitSheafCohomologyPullbackChild1
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_exact

/-!
# Naturality of the analytic exponential connecting map across spaces

For a holomorphic map `f : Y → X` we use the unit-sheaf comparison `holomorphicUnitPullback f :
f⁻¹ O_X^× ⟶ O_Y^×` (node change.f22139a43a9161520590fb29) and build the map
`P¹_f : H¹(X, O_X^×) → H¹(Y, O_Y^×)` (exact inverse image on Ext classes, transport of the
constant coefficient along `f⁻¹ Z_X ≅ Z_Y`, postcomposition with the unit comparison), and state
`P²_f (δ_X ξ) = δ_Y (P¹_f ξ)` with `P²_f` given by `TopCat.Hom.cohomologyPullback` and the
constant-sheaf coefficient comparison.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

variable {d e : ℕ} {Y X : Type}
  [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [TopologicalSpace X] [ChartedSpace (Fin e → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω X]

/-- Naturality of the analytic exponential connecting map across spaces: for a holomorphic map
`f : Y → X` of complex manifolds and every `ξ ∈ H¹(X, O_X^×)`,
`P²_f (δ_X ξ) = δ_Y (P¹_f ξ)`, where `δ` is the connecting map of `exponentialSequence`,
`P¹_f` (the local `P1`) and `P²_f` is the library cohomology pullback for the continuous map
underlying `f`, followed by the constant-sheaf coefficient comparison. This definition is specialized
to complex manifolds with finite-dimensional coordinate models because these are the domains of the
native analytic structure sheaf and exponential sequence used here. -/
@[blueprint "def.analytic_exponential_sequence_pullback_naturality"]
def AnalyticExponentialSequencePullbackNaturality
    (f : C^ω⟮𝓘(ℂ, Fin d → ℂ), Y; 𝓘(ℂ, Fin e → ℂ), X⟯) : Prop :=
  let fTop : TopCat.of Y ⟶ TopCat.of X :=
    TopCat.ofHom ⟨f, f.contMDiff.continuous⟩
  letI : (Opens.map fTop).IsContinuous
      (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y)) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : (Opens.map k).IsContinuous
        (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) fTop
  letI : RepresentablyFlat (Opens.map fTop) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : RepresentablyFlat (Opens.map k))) fTop
  letI : (Opens.map fTop).Final := TopCat.Hom.final_opensMap fTop
  letI : Limits.PreservesFiniteLimits ((Opens.map fTop).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y))) :=
    TopCat.Hom.preservesFiniteLimits_sheafPullback fTop
  -- Use the shared degree-one holomorphic-unit cohomology pullback.
  let P1 := holomorphicUnitSheafCohomologyPullback f
  ∀ ξ : Sheaf.H ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X)) 1,
    let c := (Opens.map fTop).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y))
      (AddCommGrpCat.of (ULift ℤ))
    ((Sheaf.H.map c.hom 2).comp
      (Sheaf.H.pullback ((Opens.map fTop).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y)))
        c.inv _ 2))
        (Sheaf.H.δ (private_decl% (exponentialSequence_shortExact e X)) 1 2 rfl ξ) =
      Sheaf.H.δ (private_decl% (exponentialSequence_shortExact d Y)) 1 2 rfl
        (P1 ξ)

end HodgeAtoms
