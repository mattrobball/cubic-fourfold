module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.basis_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Nagata
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of the localization kernel: a basis cycle whose flat pullback along the open
complement inclusion vanishes has no inverse-image component over the open complement. -/
@[blueprint "localization_kernel_no_components"]
theorem chowLocalizationKernelNoComponents
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (V : {W : IntegralSubstack.IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2) = 0)
    (Z : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1) :
    ¬ IsInverseImageComponent (Z₀.openComplement X).2 V.1 Z := by
  classical
  intro hZ
  have hDim := flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim
    k V.1 V.2.1 V.2.2
  have hkn : 0 ≤ k + (0 : ℕ) := by omega
  let Z' : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1 //
      W.dimension = WithBot.some (Int.toNat (k + (0 : ℕ) : ℤ) : ℕ∞) ∧ 0 ≤ k + (0 : ℕ)} :=
    ⟨Z, hDim Z hZ, hkn⟩
  have heval : (flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2
      hDim) Z' = 0 := by
    rw [hV]
    rfl
  unfold flatPullbackBasisCycle at heval
  dsimp only at heval
  change (Finsupp.applyAddHom Z') _ = 0 at heval
  rw [map_sum] at heval
  rw [Finset.sum_eq_single ⟨Z, hZ⟩] at heval
  · simp only [Finsupp.applyAddHom_apply, Z', Finsupp.single_eq_same] at heval
    have hspec := Classical.choose_spec
      (inverse_image_length_exists hU hX (Z₀.openComplement X).2 V.1 Z hZ)
    rw [HasFlatPullbackLength_iff] at hspec
    obtain ⟨_, A, hA, _, _, _, a, ha_gen, _, hm_eq⟩ := hspec
    rw [heval] at hm_eq
    have hcoeff : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a =
        ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℤ) := by
      simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, ha_gen]
    rw [hcoeff] at hm_eq
    have htoNat0 : (Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat = 0 := by
      exact_mod_cast hm_eq.symm
    -- Show `A.presheaf.stalk a` is Artinian (hence finite nonzero length), contradiction!
    let R := A.presheaf.stalk a
    have hNoeth : IsNoetherianRing R := inferInstance
    have hDim0 : Ring.KrullDimLE 0 R := by
      rw [Ring.krullDimLE_zero_iff]
      intro p hp
      have hmin : p = IsLocalRing.maximalIdeal R := by
        let P : Spec R := ⟨p, hp⟩
        have hspecP : A.fromSpecStalk a P ⤳ a := by
          have : A.fromSpecStalk a P ∈ Set.range (A.fromSpecStalk a) := ⟨P, rfl⟩
          rwa [Scheme.range_fromSpecStalk] at this
        have hEq : A.fromSpecStalk a P = a := by
          have hS : closure ({a} : Set A) ∈ irreducibleComponents A := ha_gen
          have hsub : closure ({a} : Set A) ⊆ closure ({A.fromSpecStalk a P} : Set A) :=
            closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspecP))
              isClosed_closure
          have hcl : closure ({A.fromSpecStalk a P} : Set A) = closure ({a} : Set A) :=
            le_antisymm (hS.2 isIrreducible_singleton.closure hsub) hsub
          exact (isGenericPoint_closure (x := A.fromSpecStalk a P)).eq
            (hcl ▸ isGenericPoint_closure (x := a))
        have hP_eq : P = IsLocalRing.closedPoint R := by
          apply (A.fromSpecStalk a).isEmbedding.injective
          rw [hEq, A.fromSpecStalk_closedPoint]
        exact congrArg PrimeSpectrum.asIdeal hP_eq
      rw [hmin]
      exact IsLocalRing.maximalIdeal.isMaximal R
    have hArt : IsArtinianRing R := isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨hNoeth, hDim0⟩
    have hne_top : Module.length R R ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hNoeth, hArt⟩)
    have hne_zero : Module.length R R ≠ 0 := by
      rw [ne_eq, Module.length_eq_zero_iff]
      exact not_subsingleton R
    exact hne_zero ((ENat.toNat_eq_zero.mp htoNat0).resolve_right hne_top)
  · intro W _ hWne
    rw [Finsupp.applyAddHom_apply]
    apply Finsupp.single_eq_of_ne
    intro heq
    apply hWne
    exact Subtype.ext (congrArg Subtype.val heq).symm
  · intro hmem
    simp at hmem

end HodgeAtoms.Stack
