module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.DFinsupp.Encodable
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Sat.CNF.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_data_on_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.partition_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.geometric_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.comparison_elim

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

/-- For the canonical marking-relabeling endomorphism `r = stableMapRelabelingMorphism Y n β σ` of
`M = M_{0,n}(Y, β)` (which extends `markedMapReindexSlice` restricted to the fixed-degree
stable-map property), `r` is flat of pure relative dimension zero, and on a universal stable-map
comparison square `p : M → B` with relative perfect obstruction theory over `B`, there exist a
flat relabeling equivalence `iB : B → B` forming a 2-Cartesian square with `r`, a finite clopen
constant-rank partition of `M` whose 2-fibre-product pullback along `r` carries
base-change-compatible piecewise relative perfect obstruction theories and Behrend–Fantechi cone
witnesses, and piecewise assembly of `[M]^vir` on both partitions. -/
@[blueprint "relabel_equivariance_virtual_class.relabel_intrinsic_cone_square"]
theorem relabelIntrinsicConeSquare
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    let M := stableMapDMRealization Y n β
    let r := stableMapRelabelingMorphism Y n β σ
    IsFlatMorphismDMStacks r.left ∧
    IsPureRelativeDimensionDMStacks r.left 0 ∧
      stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
        ∃ (potData : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _ ((n : ℤ) - 3)
              M B C (twoFibreProductStack p q) p q
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q)
              (twoFibreProductComm.{0, 1} p q)
              (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
          (iB : StackOver.Hom (⟨B, potData.b⟩ : StackOver (Spec (.of ℂ))) ⟨B, potData.b⟩)
          (e : (r.left ≫ p : M.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p ≫ iB.left),
          IsRepresentableWith (HoldsViaSome @Flat) iB.left ∧
          HodgeAtoms.IsTwoCartesianWithCell p iB.left r.left p e ∧
          potData.pot.IsBaseChangeCompatible potData.pot r.left iB.left e ∧
          let hM : IsSeparatedDMFiniteType M := ⟨potData.hM, potData.hSep, potData.hFT⟩
          ∃ (ι : Type) (_hFin : Fintype ι)
            (partition : ConePresentationPartition M ι)
            (hPiece : ∀ idx : ι, IsSeparatedDMFiniteType ((partition.piece idx).toStackOver M))
            (hProper : ∀ idx : ι,
              IsProperMorphismDMStacks (hPiece idx) hM ((partition.piece idx).inclusionOver M))
            (hPiece' : ∀ idx : ι,
              IsSeparatedDMFiniteType
                (StackOver.twoFibreProduct ((partition.piece idx).inclusionOver M) r))
            (hProper' : ∀ idx : ι,
              IsProperMorphismDMStacks (hPiece' idx) hM
                (StackOver.twoFibreProductSnd ((partition.piece idx).inclusionOver M) r))
            (hFlatPiece : ∀ idx : ι,
              IsFlatMorphismDMStacks
                (StackOver.twoFibreProductFst ((partition.piece idx).inclusionOver M) r).left)
            (hPurePiece : ∀ idx : ι,
              IsPureRelativeDimensionDMStacks
                (StackOver.twoFibreProductFst ((partition.piece idx).inclusionOver M) r).left 0)
            (r₁ r₀ : ι → ℕ),
            let j_i (idx : ι) : StackOver.Hom ((partition.piece idx).toStackOver M) M :=
              (partition.piece idx).inclusionOver M
            let M'_i (idx : ι) : StackOver (Spec (.of ℂ)) :=
              StackOver.twoFibreProduct (j_i idx) r
            let r_i (idx : ι) : StackOver.Hom (M'_i idx) ((partition.piece idx).toStackOver M) :=
              StackOver.twoFibreProductFst (j_i idx) r
            let j'_i (idx : ι) : StackOver.Hom (M'_i idx) M :=
              StackOver.twoFibreProductSnd (j_i idx) r
            let p_i (idx : ι) : StackOver.Hom ((partition.piece idx).toStackOver M) ⟨B, potData.b⟩ :=
              (show StackOver.toOver ((partition.piece idx).toStackOver M) ⟶
                StackOver.toOver M from j_i idx) ≫
              (show StackOver.toOver M ⟶ StackOver.toOver ⟨B, potData.b⟩ from potData.pOver)
            let p'_i (idx : ι) : StackOver.Hom (M'_i idx) ⟨B, potData.b⟩ :=
              (show StackOver.toOver (M'_i idx) ⟶ StackOver.toOver M from j'_i idx) ≫
              (show StackOver.toOver M ⟶ StackOver.toOver ⟨B, potData.b⟩ from potData.pOver)
            ∃ (pot_i : ∀ idx : ι,
                RelativePerfectObstructionTheory (p_i idx).left (hPiece idx).1 potData.hB_dim.1)
              (pot'_i : ∀ idx : ι,
                RelativePerfectObstructionTheory (p'_i idx).left (hPiece' idx).1 potData.hB_dim.1)
              (e_i : ∀ idx : ι,
                ((r_i idx).left ≫ (p_i idx).left :
                  (M'_i idx).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
                  (p'_i idx).left ≫ iB.left)
              (w_i : ∀ idx : ι,
                BehrendFantechiConeWitness (hPiece idx) potData.hB_dim (p_i idx) (pot_i idx)
                  (r₁ idx) (r₀ idx))
              (w'_i : ∀ idx : ι,
                BehrendFantechiConeWitness (hPiece' idx) potData.hB_dim (p'_i idx) (pot'_i idx)
                  (r₁ idx) (r₀ idx)),
              (∀ idx : ι,
                HodgeAtoms.IsTwoCartesianWithCell (p_i idx).left iB.left
                  (r_i idx).left (p'_i idx).left (e_i idx) ∧
                (pot_i idx).IsBaseChangeCompatible (pot'_i idx) (r_i idx).left iB.left (e_i idx)) ∧
              (∀ k : ℤ,
                virtualFundamentalClass Y n β k =
                  ∑ idx : ι,
                    chowProperPushforward ℂ k (hPiece idx) hM (j_i idx) (hProper idx)
                      (if hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
                        rationalChowReindex hk
                          (behrendFantechiVirtualClass (hPiece idx) potData.hB_dim (p_i idx)
                            (pot_i idx) (w_i idx))
                      else 0)) ∧
              (∀ k : ℤ,
                virtualFundamentalClass Y n β k =
                  ∑ idx : ι,
                    chowProperPushforward ℂ k (hPiece' idx) hM (j'_i idx) (hProper' idx)
                      (if hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
                        rationalChowReindex hk
                          (behrendFantechiVirtualClass (hPiece' idx) potData.hB_dim (p'_i idx)
                            (pot'_i idx) (w'_i idx))
                      else 0)))) := by
  intro M r
  have hEquiv : ∀ S : Scheme.{0}, (r.left.app ⟨op S⟩).toFunctor.IsEquivalence :=
    stableMapRelabelingMorphism_isEquivalence Y n β σ
  have hP : IsSeparatedDMFiniteType M := by
    obtain ⟨_, _, hFT, hDM, hSep, _⟩ := stableMapDMRealization_properties.{0} Y n β
    exact ⟨hDM, hSep, hFT⟩
  have heEquiv : r.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mpr hEquiv
  obtain ⟨-, hrFlat, hrPure⟩ :=
    equiv_isProper_flat_pureDimensionZero hP hP r heEquiv
  refine ⟨hrFlat, hrPure, ?_⟩
  have hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let _ : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  have h := stableMapUniversalSquareWith_geometry_of_pred
    (exists_stableMapRelabelingData_onComparison Y n β σ)
  refine stableMapUniversalSquareWith_elimComparison h ?_
  intro B C p q base iU eAbs hA pack
  obtain ⟨⟨D, _, _, ⟨A⟩⟩, hu, du, hs⟩ := hA
  have hCompat := A.isBaseChangeCompatible D hu (isSeparatedDMFiniteType_compactSpace hP)
    du (isSeparatedDMFiniteType_hasQcqsDiagonal hP) hs
    (hasPrestableGeometricFibres_of_affineNodalCharts _ D.hc)
  have hCart : HodgeAtoms.IsTwoCartesianWithCell p A.iB.left r.left p A.e :=
    isTwoCartesianWithCell_of_isFiberwiseEquiv heEquiv A.hiB
  have hFlat := isRepresentableFlat_of_isRepresentableEtale
    (isRepresentableEtale_of_isFiberwiseEquiv A.iB.left A.hiB)
  refine ⟨D, A.iB, A.e, hFlat, hCart, hCompat, ?_⟩
  refine relabelPartitionAssembly Y hd.choose n β r hrFlat hrPure p q D A.iB A.e
    hCart hCompat fun z hz => ?_
  refine virtualFundamentalClass_eq_of_spec Y hd.choose n β z ?_
  rw [StableMapVirtualClassWithDegree_eq, isVirtualFundamentalClass_iff_of_dimension Y hd.choose]
  exact pack _ hz

end HodgeAtoms.Stack
