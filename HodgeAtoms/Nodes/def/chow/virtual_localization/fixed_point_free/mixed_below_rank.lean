module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_open_bundle
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.below_rank_subsingleton
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.equiv_pullback_bijective

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))

/-- Every class in the rational Chow group of the mixed space of a stable pair in degree below the
representation dimension is rationally equivalent to zero. -/
theorem rationalChow_mixed_subsingleton_of_degree_lt_dimension
    {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
    (qB : StackOver.Hom B BT) {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (hMixed : IsSeparatedDMFiniteType (a.mixed qB)) (j : ℤ) (hj : j < a.pair.dimension) :
    Subsingleton (rationalChowGroup (a.mixed qB).X j) := by
  classical
  obtain ⟨ℳ, bundle, Z₀, e, eInv, ⟨i1⟩, ⟨i2⟩, _, _⟩ :=
    torsorOpenBundle_exists hB qB a (B.chowDimension + 1) (by omega)
  let V : StackOver S := bundleTotalSpace hB.1 bundle
  have hV : IsSeparatedDMFiniteType V :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase B hB a.pair.dimension ℳ bundle
  have hsubV : Subsingleton (rationalChowGroup V.X j) :=
    bundleTotalSpace_rationalChowGroup_subsingleton_of_degree_lt_rank B hB a.pair.dimension ℳ
      bundle j hj
  obtain ⟨_, hU, _, _, _, _, hloc⟩ := chowLocalizationSequence (K := k) V Z₀ hV
  obtain ⟨_, _, _, _, hsurj⟩ := hloc j
  let U : StackOver S := (Z₀.openComplement V).1
  have hsubU : Subsingleton (rationalChowGroup U.X j) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := hsurj x
    obtain ⟨y', rfl⟩ := hsurj y
    rw [hsubV.elim x' y']
  obtain ⟨_, _, hbij⟩ := flatPullback_bijective_of_mutualTwoIso hMixed hU e eInv i1 i2
  have hbij_j := hbij j
  have hsubMixed : Subsingleton (rationalChowGroup (a.mixed qB).X (j + (0 : ℤ))) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := hbij_j.2 x
    obtain ⟨y', rfl⟩ := hbij_j.2 y
    rw [hsubU.elim x' y']
  rw [Int.add_zero] at hsubMixed
  exact hsubMixed

end HodgeAtoms.Stack
