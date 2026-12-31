module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.closed_immersion_cohomology
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- General closed-subscheme step: for a closed subscheme `V(I)` of `X`, vanishing of
`H¹(X, 𝒪_X)` and of `H²(X, I)` gives vanishing of `H¹(V(I), 𝒪)`, via the long exact
sequence of `0 → I → 𝒪_X → ι_*𝒪_{V(I)} → 0` and comparison along `ι`. -/
private theorem closedSubscheme_h1_vanishing_of_vanishings {X : Scheme.{0}}
    (I : X.IdealSheafData)
    (h1 : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    (h2 : Subsingleton (Scheme.Modules.Cohomology I.sheaf 2)) :
    Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit I.subscheme.ringCatSheaf) 1) := by
  let S : ShortComplex X.Modules :=
    ShortComplex.mk I.sheafι I.toPushforwardSubscheme I.sheafι_toPushforwardSubscheme
  have hS : S.ShortExact := I.shortExact_toPushforwardSubscheme
  have hS2 : Subsingleton (Scheme.Modules.Cohomology S.X₂ 1) := h1
  have hS1 : Subsingleton (Scheme.Modules.Cohomology S.X₁ 2) := h2
  have hexact := TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyδ
    hS 1 2 rfl
  have hpush : Subsingleton (Scheme.Modules.Cohomology I.pushforwardSubscheme 1) := by
    refine ⟨fun a b ↦ ?_⟩
    have key : ∀ x : Scheme.Modules.Cohomology I.pushforwardSubscheme 1, x = 0 := by
      intro x
      have hδ : TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ hS 1 2 rfl x = 0 :=
        Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := (hexact x).mp hδ
      have hy0 : y = 0 := Subsingleton.elim _ _
      rw [← hy, hy0, map_zero]
    exact (key a).trans (key b).symm
  have hpush' : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) 1) := hpush
  have hbij := HodgeAtoms.closed_immersion_cohomology I.subschemeι
    (SheafOfModules.unit I.subscheme.ringCatSheaf) 1
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a', rfl⟩ := hbij.2 a
  obtain ⟨b', rfl⟩ := hbij.2 b
  rw [Subsingleton.elim a' b']

/-- The fibre of a prestable genus-zero family over a geometric point has vanishing
`H¹` of its structure sheaf, topological Krull dimension at most one, and is a
Noetherian space. -/
private theorem prestable_pullback_fibre_h1_dim_noetherian
    {B X0 : Scheme.{0}} {π : X0 ⟶ B} [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (hgenus : HodgeAtoms.Stack.GenusZero π)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B) :
    Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit (Limits.pullback π s).ringCatSheaf) 1) ∧
      topologicalKrullDim (Limits.pullback π s : Scheme.{0}) ≤ 1 ∧
      TopologicalSpace.NoetherianSpace (Limits.pullback π s : Scheme.{0}) := by
  letI : (Limits.pullback π s).Over (Spec (.of K)) := ⟨Limits.pullback.snd π s⟩
  have hgenus' : HodgeAtoms.Stack.GenusZero (Limits.pullback.snd π s) :=
    HodgeAtoms.Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π s) hgenus
  have hO := HodgeAtoms.genusZeroCurve_structure_sheaf_h1_vanishing (K := K) hgenus'
  have hpure := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_pureDimension
    π K s
  have hdim := HodgeAtoms.pure_dimension_one_bound (Limits.pullback π s : Scheme.{0}) hpure
  have hnoeth : AlgebraicGeometry.IsNoetherian (Limits.pullback π s) := by
    have hpres : TauCeti.AlgebraicGeometry.PrestableFamily (Limits.pullback.snd π s) :=
      inferInstanceAs (TauCeti.AlgebraicGeometry.PrestableFamily (Limits.pullback.snd π s))
    have hloc : AlgebraicGeometry.IsLocallyNoetherian (Limits.pullback π s) :=
      AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.snd π s)
    have hcomp : CompactSpace (Limits.pullback π s : Scheme.{0}) :=
      AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd π s)
    exact {}
  have hspace : TopologicalSpace.NoetherianSpace (Limits.pullback π s : Scheme.{0}) :=
    AlgebraicGeometry.IsNoetherian.noetherianSpace
  exact ⟨hO, hdim, hspace⟩

/-- Fiber step of `stabilization_fiber_unit`: for a geometric fiber `ρₛ : C'ₛ ⟶ Cₛ` of a
section-forgetting stabilization contraction satisfying `hcontract`, and every closed point
`p` of `Cₛ`, `H¹` of the structure sheaf vanishes on the reduced closed subscheme of the
fiber `ρₛ⁻¹({p})` (the exceptional rational tree over `p`). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child2"]
theorem stabilization_fiber_unit_fiber_h1
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      Y.scheme Y.structureMap n S ξ.obj β)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hβ' : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      Y.scheme Y.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
        ζ.obj.of.obj.curve.marking i)
    (K : Type) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S.left)
    (hcontract :
      let Fₛ := ξ.obj.of.obj.pullback s
      let Gₛ := ζ.obj.of.obj.pullback s
      let ρₛ : Fₛ.curve.total ⟶ Gₛ.curve.total :=
        pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
          (by simpa using hbase.symm) (by simp)
      ∃ (Z : Set Gₛ.curve.total) (hZ : IsClosed Z),
        let U : Gₛ.curve.total.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
        Z.Finite ∧
        IsIso (pullback.snd ρₛ U.ι)) :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let π' : C'ₛ ⟶ Spec (.of K) := Fₛ.curve.toBase
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    (∀ (p : Cₛ) (hp : IsClosed ({p} : Set Cₛ)),
      let T : Scheme.{0} :=
        AlgebraicGeometry.reducedClosedSubscheme
          (⟨ρₛ ⁻¹' {p}, hp.preimage ρₛ.continuous⟩ : TopologicalSpace.Closeds C'ₛ)
      Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit T.ringCatSheaf) 1)) := by
  classical
  intro F G C' C π' ρs p hp
  have hpres : TauCeti.AlgebraicGeometry.PrestableFamily ξ.obj.of.obj.curve.toBase :=
    ξ.obj.of.obj.curve.prestableFamily
  obtain ⟨hO0, hdim0, hnoeth0⟩ := prestable_pullback_fibre_h1_dim_noetherian
    ξ.obj.of.property K s
  have hO : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C'.ringCatSheaf) 1) :=
    hO0
  have hdim : topologicalKrullDim C' ≤ 1 := hdim0
  have hspace : TopologicalSpace.NoetherianSpace C' := hnoeth0
  let I : C'.IdealSheafData :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
      ⟨ρs ⁻¹' {p}, hp.preimage ρs.continuous⟩
  have hI2 : Subsingleton (Scheme.Modules.Cohomology I.sheaf 2) :=
    HodgeAtoms.noetherian_dim_one_cohomology_vanishes (TopCat.of C') hdim _ 2 le_rfl
  exact closedSubscheme_h1_vanishing_of_vanishings I hO hI2

end HodgeAtoms
