module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.DimensionPart
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
import StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.PieceComparison
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.BlowupDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.Topology.KrullDimension.Local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_scheme_smooth_pure_dim
import HodgeAtoms.Nodes.def.chow.bivariant_cap.iso_test
import HodgeAtoms.Nodes.def.scheme_grr.self_intersection.center

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology Stacks.Chow
open scoped TensorProduct
namespace HodgeAtoms.Stack
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => fieldChowSituation ℂ

/-- The clopen dimension pieces have the prescribed smooth relative dimension. -/
theorem smoothDimensionPiece {X : Scheme.{0}} (s : X ⟶ S₀) [Smooth s] (n : ℕ) :
    SmoothOfRelativeDimension n (partBase s n) := by
  rw [smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension]
  refine ⟨inferInstance, pureRelativeDimension_of_field_of_forall_topologicalKrullDimAt_eq _ ?_⟩
  intro x
  have h := (relativeDimension_iff_forall_topologicalKrullDimAt_of_field (partBase s n) n).mp
    (relativeDimension_partBase s n) x
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  refine Eq.trans ?_ h
  let T := (dimPart s n).toScheme
  let e : {U : Set T // IsOpen U ∧ x ∈ U} ≃ {U : Set T // x ∈ U ∧ IsOpen U} :=
    ⟨fun U => ⟨U.val, U.property.symm⟩, fun U => ⟨U.val, U.property.symm⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact Equiv.iInf_congr e (fun _ => rfl)

/-- Linear operations on a test scheme agree if they agree on classes pushed
from the inverse images of the smooth ambient dimension pieces. -/
@[blueprint "HodgeAtoms.Stack.rationalChow_ext_on_pieces"]
theorem rationalChow_ext_on_pieces {X Y : Scheme.{0}} (s : X ⟶ S₀) [Smooth s]
    [LocallyOfFiniteType s] (k : Y ⟶ X) [LocallyOfFiniteType k] [CompactSpace Y]
    (m : ℤ) {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L R : (ℚ ⊗[ℤ] chowGroup C₀ (k ≫ s) m) →ₗ[ℚ] M)
    (h : ∀ {U V : Scheme.{0}} (a : U ⟶ X) [IsProper a] [Flat a] (n : ℕ)
      [SmoothOfRelativeDimension n (a ≫ s)] (b : V ⟶ Y) [AlgebraicGeometry.IsClosedImmersion b] [Flat b]
      (t : V ⟶ U) [LocallyOfFiniteType t] (ht : b ≫ k = t ≫ a)
      (x : chowGroup C₀ (t ≫ a ≫ s) m),
      let y := properChowPushforward C₀ (t ≫ a ≫ s) (k ≫ s) b
        (by rw [← Category.assoc, ht, Category.assoc]) m (properPushforwardDescends _ _ _ _ _ _) x
      L ((1 : ℚ) ⊗ₜ[ℤ] y) = R ((1 : ℚ) ⊗ₜ[ℤ] y)) :
    L = R := by
  classical
  apply LinearMap.ext
  intro z
  obtain ⟨N,hN,x,hx⟩ := rationalTensorMultiple z
  apply smul_right_injective _ (by exact_mod_cast hN : (N : ℚ) ≠ 0)
  change (N : ℚ) • L z = (N : ℚ) • R z
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, ← hx]
  have hd := isClopenDecomposition_dimPart s
  have hu := hd.preimage k
  have hf := Stacks.WeilDeRham.finite_nonempty_of_isClopenDecomposition hu
  have hsum := Stacks.WeilDeRham.sum_properChowPushforward_chowGroupRestrict C₀ (k ≫ s) hu
    hf.toFinset (fun n hn => hf.mem_toFinset.mpr hn) m x
  rw [← hsum, TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  let U := dimPart s n
  let V := k ⁻¹ᵁ U
  let t := k ∣_ U
  have : IsProper U.ι := hd.isProper_ι n
  have : AlgebraicGeometry.IsClosedImmersion V.ι := hu.isClosedImmersion_ι n
  have : SmoothOfRelativeDimension n (U.ι ≫ s) := smoothDimensionPiece s n
  have : LocallyOfFiniteType t := inferInstanceAs (LocallyOfFiniteType (k ∣_ U))
  have ht : V.ι ≫ k = t ≫ U.ι := (morphismRestrict_ι k U).symm
  have he : V.ι ≫ k ≫ s = t ≫ U.ι ≫ s := by rw [← Category.assoc, ht, Category.assoc]
  let w := chowGroupRestrict C₀ (k ≫ s) (V.ι ≫ k ≫ s) V.ι rfl m x
  have hh := h U.ι n V.ι t ht (chowGroupCongr C₀ he m w)
  dsimp only at hh
  rw [SchemeGRR.properChowPushforward_chowGroupCongr C₀ he (k ≫ s) V.ι rfl he m w] at hh
  exact hh
end HodgeAtoms.Stack
