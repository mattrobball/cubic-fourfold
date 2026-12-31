module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_stalk_length_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_scheme_chart
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- In the dimension-preserving case, each output coefficient is the product of
the proper image degree and the multiplicity in the flat inverse image of the image. -/
@[blueprint "stack_flat_proper_base_change_coefficient"]
theorem flatProperBaseChangeCoefficient {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left) (hg'n : IsPureRelativeDimensionDMStacks g'.left n)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}) :
    let V := Classical.choose (reducedImageFactorization hX hY p hp W)
    let w : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k := Finsupp.single ⟨W, hW, hk⟩ 1
    let v := ⟨V, hV, hk⟩
    (cyclePushforward hX' hY' (StackOver.twoFibreProductSnd p g) hp' (k + (n : ℤ))
      (flatPullbackCycleMap hX' hX g' hg' n hg'n
        (flat_pullback_dimension_over_field K hX' hX g' hg' n hg'n) k w)) T =
      (cyclePushforward hX hY p hp k w) v *
        (flatPullbackCycleMap hY' hY g hg n hgn
          (flat_pullback_dimension_over_field K hY' hY g hg n hgn) k
          (Finsupp.single v 1)) T := by
  classical
  let V := Classical.choose (reducedImageFactorization hX hY p hp W)
  let I := {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
    IsInverseImageComponent g' W Z}
  let : Finite I := inverse_image_components_finite hX' hX g' hg' W
  let : Fintype I := Fintype.ofFinite I
  let z (Z : I) :
      {U : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        U.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} :=
    ⟨Z.1, flat_pullback_dimension_over_field K hX' hX g' hg' n hg'n k W hW hk Z.1 Z.2,
      add_nonneg hk (Int.natCast_nonneg n)⟩
  let m (Z : I) : ℚ := Classical.choose (inverse_image_length_exists hX' hX g' W Z.1 Z.2)
  let d (Z : I) : ℚ := cyclePushforward hX' hY' (StackOver.twoFibreProductSnd p g) hp'
    (k + (n : ℤ)) (Finsupp.single (z Z) 1) T
  let deg : ℚ := cyclePushforward hX hY p hp k (Finsupp.single ⟨W, hW, hk⟩ 1) ⟨V, hV, hk⟩
  dsimp only
  unfold flatPullbackCycleMap
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp only [one_smul]
  have hSource : flatPullbackBasisCycle hX' hX g' hg' n hg'n k W hW hk
      (flat_pullback_dimension_over_field K hX' hX g' hg' n hg'n k W hW hk) =
      ∑ Z : I, Finsupp.single (z Z) (m Z) := rfl
  rw [hSource]
  have hsum : (cyclePushforward hX' hY' (StackOver.twoFibreProductSnd p g) hp'
      (k + (n : ℤ)) (∑ Z : I, Finsupp.single (z Z) (m Z))) T =
      ∑ Z : I, m Z * d Z := by
    rw [map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hsum]
  let J := {U : IntegralClosedSubstack Y' // IsInverseImageComponent g V U}
  let : Finite J := inverse_image_components_finite hY' hY g hg V
  let : Fintype J := Fintype.ofFinite J
  let t (U : J) :
      {U : IntegralClosedSubstack Y' //
        U.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} :=
    ⟨U.1, flat_pullback_dimension_over_field K hY' hY g hg n hgn k V hV hk U.1 U.2,
      add_nonneg hk (Int.natCast_nonneg n)⟩
  let length (U : J) : ℚ := Classical.choose (inverse_image_length_exists hY' hY g V U.1 U.2)
  have hTarget : flatPullbackBasisCycle hY' hY g hg n hgn k V hV hk
      (flat_pullback_dimension_over_field K hY' hY g hg n hgn k V hV hk) =
      ∑ U : J, Finsupp.single (t U) (length U) := rfl
  rw [hTarget, Finset.sum_apply']
  change (∑ Z : I, m Z * d Z) = deg * ∑ U : J, Finsupp.single (t U) (length U) T
  by_cases hT : IsInverseImageComponent g V T.1
  · let U : J := ⟨T.1, hT⟩
    have hU : t U = T := Subtype.ext rfl
    have hTargetLength : (∑ U : J, Finsupp.single (t U) (length U) T) = length U := by
      rw [Finset.sum_eq_single U, hU, Finsupp.single_eq_same]
      · intro U' _ hne
        apply Finsupp.single_eq_of_ne
        intro heq
        apply hne
        have hVal : (t U').1 = T.1 := congrArg Subtype.val heq.symm
        exact Subtype.ext hVal
      · simp
    rw [hTargetLength]
    obtain ⟨A, C, a, f, hFinite, hFlat, e, branch, hFibreFinite, he, hLengthA, hLengthC,
      hRank, hDegree⟩ :=
      flatProperBaseChangeGenericSchemeChart hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
        k (k + (n : ℤ)) ⟨W, hW, hk⟩ hV T hT
        (flat_pullback_dimension_over_field K hX' hX g' hg' n hg'n k W hW hk)
    let : Fintype (f.fiber a) := @Fintype.ofFinite (f.fiber a) hFibreFinite
    let : IsFinite f := hFinite
    let : Flat f := hFlat
    let q := f.fiberToSpecResidueField a
    have hFiniteQ : IsFinite q := by
      change IsFinite (Limits.pullback.snd f (A.fromSpecResidueField a))
      infer_instance
    let fibreLength (x : f.fiber a) : ℚ :=
      (Module.length ((f.fiber a).presheaf.stalk x) ((f.fiber a).presheaf.stalk x)).toNat
    have hRankFibre : q.finrank (IsLocalRing.closedPoint (A.residueField a)) = f.finrank a := by
      calc
        _ = f.finrank (A.fromSpecResidueField a (IsLocalRing.closedPoint (A.residueField a))) :=
          Scheme.Hom.finrank_pullback_snd f (A.fromSpecResidueField a) _
        _ = f.finrank a := congrArg (f.finrank)
          (A.fromSpecResidueField_apply a (IsLocalRing.closedPoint (A.residueField a)))
    have hRankSum : (f.finrank a : ℚ) =
        ∑ x : f.fiber a, (q.residueDegree x : ℚ) * fibreLength x := by
      have h := @Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length
        (A.residueField a) inferInstance (f.fiber a) q hFiniteQ
        (IsLocalRing.closedPoint (A.residueField a))
      have h := hRankFibre.symm.trans h
      rw [finsum_eq_sum_of_fintype] at h
      dsimp only [fibreLength]
      exact_mod_cast h
    have hLengthT : length U =
        ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℚ) :=
      inverse_image_length_unique g V T.1
        (Classical.choose_spec (inverse_image_length_exists hY' hY g V T.1 hT)) hLengthA
    have hWeight (x : f.fiber a) : m (branch x) = length U * fibreLength x := by
      have hM : m (branch x) =
          ((Module.length (C.presheaf.stalk (f.fiberι a x))
            (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ) :=
        inverse_image_length_unique g' W (branch x).1
          (Classical.choose_spec (inverse_image_length_exists hX' hX g' W (branch x).1
            (branch x).2)) (hLengthC x)
      rw [hM, flatSchemeStalkLengthFibre f a x, ENat.toNat_mul, Nat.cast_mul, ← hLengthT]
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    change (f.finrank a : ℚ) = (e : ℚ) * deg at hRank
    apply mul_left_cancel₀ he'
    calc
      (e : ℚ) * (∑ Z : I, m Z * d Z) = ∑ Z : I, m Z * ((e : ℚ) * d Z) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = ∑ Z : I, ∑ x ∈ Finset.univ.filter (fun x => branch x = Z),
          m (branch x) * (q.residueDegree x : ℚ) := by
        refine Finset.sum_congr rfl fun Z _ => ?_
        have hZ : (∑ x : f.fiber a, if branch x = Z then
            (q.residueDegree x : ℚ) else 0) = (e : ℚ) * d Z := hDegree Z
        rw [← hZ, ← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ x : f.fiber a, m (branch x) * (q.residueDegree x : ℚ) :=
        Finset.sum_fiberwise Finset.univ branch _
      _ = length U * ∑ x : f.fiber a, (q.residueDegree x : ℚ) * fibreLength x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [hWeight x]; ring
      _ = (e : ℚ) * (deg * length U) := by rw [← hRankSum, hRank]; ring
  · have hTargetZero : (∑ U : J, Finsupp.single (t U) (length U) T) = 0 := by
      refine Finset.sum_eq_zero fun U _ => ?_
      apply Finsupp.single_eq_of_ne
      intro heq
      have heq' : T.1 = U.1 := congrArg Subtype.val heq
      exact hT (heq' ▸ U.2)
    rw [hTargetZero, mul_zero]
    refine Finset.sum_eq_zero fun Z _ => ?_
    suffices hd : d Z = 0 by rw [hd, mul_zero]
    dsimp only [d]
    rw [cyclePushforward_eq]
    rw [Finsupp.linearCombination_single, one_smul]
    dsimp only [z]
    split
    · rename_i hImageDim
      apply Finsupp.single_eq_of_ne
      intro hEq
      let image := Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1)
      have hImage : T.1 = image := congrArg Subtype.val hEq
      have hDim : image.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) :=
        (congrArg (fun U : IntegralClosedSubstack Y' => U.dimension) hImage).symm.trans T.2.1
      have hComponent : IsInverseImageComponent g V image :=
        flatProperBaseChangeComponentImage hX hY hY' p hp g hg g' n hgn
          hg'proj hX' hp' k hk W hV Z.1 Z.2.1 hDim
      apply hT
      rw [hImage]
      exact hComponent
    · rfl

end HodgeAtoms.Stack
