module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_exists
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_length_one
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback of an integral generator cycle along a projective bundle is a single basis
cycle: the unique inverse-image component (the projective bundle over the substack), with
generic length one. -/
@[blueprint "segre_zero_generator_pullback_cycle"]
theorem segreZero_generator_pullback_cycle
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let B := Spec (CommRingCat.of K)
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpFlat : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et hρ hF_et
    ∀ (m : ℤ) (W : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}),
    ∃ (Z : IntegralClosedSubstack P)
      (hZ : Z.dimension = WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞))
      (hmr : 0 ≤ m + ((ρ - 1 : ℕ) : ℤ)),
      IsInverseImageComponent p W.1 Z ∧
      HasFlatPullbackLength p W.1 Z 1 ∧
      flatPullbackCycleMap hP hY p hpFlat (ρ - 1) hpRelDim
        (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim) m
        (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ 1) =
        Finsupp.single ⟨Z, hZ, hmr⟩ 1 ∧
      ∀ (Z' : IntegralClosedSubstack P),
        Z'.dimension = WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞) →
        IsInverseImageComponent p W.1 Z' → Z' = Z := by
  intro _B F_et hF_et P p hP hpFlat hpRelDim m W
  obtain ⟨Z, hcompZ⟩ :=
    segreZero_generator_pullback_exists Y hY hρ F hF m W
  have hZ : Z.dimension =
      WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞) :=
    flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim m
      W.1 W.2.1 W.2.2 Z hcompZ
  have hmr : 0 ≤ m + ((ρ - 1 : ℕ) : ℤ) :=
    add_nonneg W.2.2 (Int.natCast_nonneg (ρ - 1))
  have hlen : HasFlatPullbackLength p W.1 Z 1 :=
    segreZero_generator_pullback_length_one Y hY hρ F hF m W Z hcompZ
  have huniq : ∀ (Z' : IntegralClosedSubstack P),
      Z'.dimension = WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞) →
      IsInverseImageComponent p W.1 Z' → Z' = Z :=
    fun Z' _ hcomp' =>
      segreZero_generator_pullback_unique Y hY hρ F hF m W Z Z' hcompZ hcomp'
  refine ⟨Z, hZ, hmr, hcompZ, hlen, ?_, huniq⟩
  classical
  haveI := inverse_image_components_finite hP hY p hpFlat W.1
  haveI : Fintype {Z' : IntegralClosedSubstack P //
      IsInverseImageComponent p W.1 Z'} := Fintype.ofFinite _
  have hbasis : flatPullbackBasisCycle hP hY p hpFlat (ρ - 1) hpRelDim m
        W.1 W.2.1 W.2.2
        (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim
          m W.1 W.2.1 W.2.2) =
      Finsupp.single ⟨Z, hZ, hmr⟩ 1 := by
    rw [flatPullbackBasisCycle_apply hP hY p hpFlat (ρ - 1) hpRelDim m
      W.1 W.2.1 W.2.2
      (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim
        m W.1 W.2.1 W.2.2)]
    rw [Finset.sum_eq_single ⟨Z, hcompZ⟩]
    · have hchoose : Classical.choose
          (inverse_image_length_exists hP hY p W.1 Z hcompZ) = 1 :=
        inverse_image_length_unique p W.1 Z
          (Classical.choose_spec
            (inverse_image_length_exists hP hY p W.1 Z hcompZ)) hlen
      rw [hchoose]
    · intro b _ hb
      exfalso
      exact hb (Subtype.ext
        (segreZero_generator_pullback_unique Y hY hρ F hF m W Z b.1 hcompZ b.2))
    · intro habs
      simp at habs
  rw [flatPullbackCycleMap_apply hP hY p hpFlat (ρ - 1) hpRelDim
    (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim) m]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact hbasis

end HodgeAtoms.Stack
