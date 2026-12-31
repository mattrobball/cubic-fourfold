module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Normalization data, generic lengths, and the dimension formula exist for every
reduced inverse-image component, also in dimension zero (`k = -1`). -/
@[blueprint "section_divisor_flat_pullback_choices"]
theorem sectionDivisor_flatPullback_choices
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    ∃ (N : ∀ Z : C, normalizationDatum X Z.1)
      (m : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥),
      -1 ≤ k ∧ ∀ Z, HasFlatPullbackLength f W Z.1 (m Z) := by
  classical
  haveI : Finite {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z} :=
    inverse_image_components_finite hX hY f hf W
  haveI : Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z} :=
    Fintype.ofFinite _
  have hN : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      Nonempty (normalizationDatum X Z.1) := fun Z => dmStackNormalization_exists K X Z.1
  have N : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      normalizationDatum X Z.1 := fun Z => Classical.choice (hN Z)
  have hm : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      ∃ m : ℚ, HasFlatPullbackLength f W Z.1 m := fun Z =>
    inverse_image_length_exists hX hY f W Z.1 Z.2
  choose m hlen using hm
  have hne : W.dimension ≠ ⊥ := by
    obtain ⟨U, p, hEt, hSurj⟩ := W.etaleAtlas_exists
    have hpt : Nonempty (StackPoints W.W.toStack) := by
      let := dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      have h := W.irreducible
      exact h.toNonempty
    have hgeo : Nonempty (GeometricPoint W.W.toStack) := by
      by_contra hNo
      exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNo).false hpt.some
    obtain ⟨⟨K, t⟩⟩ := hgeo
    obtain ⟨R, π, hπ⟩ := hSurj.2.2 (Spec (CommRingCat.of K)) t
    have hK : Nonempty (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum K))
    obtain ⟨v, -⟩ := hπ.surj hK.some
    let r := (R.equiv (Opposite.op π.U)).obj
      ⟨⟨π.a.app (Opposite.op π.U) (CategoryTheory.CategoryStruct.id π.U)⟩⟩
    let g : π.U ⟶ U := r.fst.down.as
    have hU : Nonempty U := ⟨g v⟩
    rw [← W.dimension_eq_atlas U p hEt hSurj]
    intro h
    obtain ⟨x⟩ := hU
    exact (Order.krullDim_eq_bot_iff.mp h).false
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hk1 : 0 ≤ k + 1 := by
    by_contra h
    exact hne (by rw [hW, if_neg h])
  have hk : -1 ≤ k := by omega
  have hV : W.dimension = WithBot.some (Int.toNat (k + 1) : ℕ∞) := by
    rw [hW, if_pos hk1]
    rfl
  have hd : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥ := by
    intro Z
    have hdim := flat_pullback_dimension_over_field K hX hY f hf n hn (k + 1) W hV hk1 Z.1 Z.2
    have hkn : 0 ≤ k + (n : ℤ) + 1 := by
      have hn' : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      omega
    have e : k + 1 + (n : ℤ) = k + (n : ℤ) + 1 := by ring
    rw [e] at hdim
    rw [if_pos hkn]
    exact hdim
  exact ⟨N, m, hd, hk, hlen⟩

end HodgeAtoms.Stack
