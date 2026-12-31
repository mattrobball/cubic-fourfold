module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.component_correspondence
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.atlas_multiplicity_product
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import Mathlib.Analysis.Normed.Order.Lattice

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The flat pullback of the fundamental rational Chow class of a closed substack is the
fundamental rational Chow class of its inverse image. -/
theorem rationalChowFlatPullback_closedSubstackFundamentalChowClass
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))} {d : ℤ} {r : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (π : StackOver.Hom X Y) (flat : IsFlatMorphismDMStacks π.left)
    (pure : IsPureRelativeDimensionDMStacks π.left r)
    (Q : ClosedSubstack Y.X) :
    rationalChowFlatPullback hX hY π flat r pure d
      (closedSubstackFundamentalChowClass Y hY Q d) =
    closedSubstackFundamentalChowClass X hX (Q.inverseImage π.left) (d + (r : ℤ)) := by
  classical
  let Xs := X
  let Ys := Y
  let hSrc := hX
  let hDst := hY
  let αY := (closedSubstackFundamentalCycle_existsUnique Ys hDst Q d).exists.choose
  have hαY : IsClosedSubstackFundamentalCycle Ys hDst Q d αY :=
    (closedSubstackFundamentalCycle_existsUnique Ys hDst Q d).exists.choose_spec
  let αX := (closedSubstackFundamentalCycle_existsUnique Xs hSrc (Q.inverseImage π.left)
    (d + (r : ℤ))).exists.choose
  have hαX : IsClosedSubstackFundamentalCycle Xs hSrc (Q.inverseImage π.left)
      (d + (r : ℤ)) αX :=
    (closedSubstackFundamentalCycle_existsUnique Xs hSrc (Q.inverseImage π.left)
      (d + (r : ℤ))).exists.choose_spec
  let pullCyc := flatPullbackCycleMap hSrc hDst π flat r pure
    (flat_pullback_dimension_over_field K hSrc hDst π flat r pure) d
  have hCycle : pullCyc αY = αX := by
    have hFund : IsClosedSubstackFundamentalCycle Xs hSrc (Q.inverseImage π.left) (d + (r : ℤ))
        (pullCyc αY) := by
      intro W
      dsimp [IsClosedSubstackFundamentalCycle]
      have hEval : (pullCyc αY) W =
          ∑ V ∈ αY.support, αY V *
            flatPullbackBasisCycle hSrc hDst π flat r pure d V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field K hSrc hDst π flat r pure d V.1 V.2.1 V.2.2) W := by
        change (Finsupp.linearCombination ℚ
            (fun V => flatPullbackBasisCycle hSrc hDst π flat r pure d V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field K hSrc hDst π flat r pure d V.1 V.2.1 V.2.2))
            αY) W = _
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply']
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
      have hBasisCoeff : ∀ (V : {V : IntegralClosedSubstack Ys //
            V.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}),
          (∀ hComp : IsInverseImageComponent π V.1 W.1,
            flatPullbackBasisCycle hSrc hDst π flat r pure d V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field K hSrc hDst π flat r pure d V.1 V.2.1 V.2.2) W =
              Classical.choose (inverse_image_length_exists hSrc hDst π V.1 W.1 hComp)) ∧
          (¬ IsInverseImageComponent π V.1 W.1 →
            flatPullbackBasisCycle hSrc hDst π flat r pure d V.1 V.2.1 V.2.2
              (flat_pullback_dimension_over_field K hSrc hDst π flat r pure d V.1 V.2.1 V.2.2) W = 0) := by
        intro V
        let I := {U : IntegralClosedSubstack Xs // IsInverseImageComponent π V.1 U}
        let _ : Finite I := inverse_image_components_finite hSrc hDst π flat V.1
        let _ : Fintype I := Fintype.ofFinite I
        have hDef : flatPullbackBasisCycle hSrc hDst π flat r pure d V.1 V.2.1 V.2.2
            (flat_pullback_dimension_over_field K hSrc hDst π flat r pure d V.1 V.2.1 V.2.2) W =
            ∑ U : I, Finsupp.single
              ⟨U.1, flat_pullback_dimension_over_field K hSrc hDst π flat r pure d V.1 V.2.1 V.2.2
                U.1 U.2, add_nonneg V.2.2 (Int.natCast_nonneg r)⟩
              (Classical.choose (inverse_image_length_exists hSrc hDst π V.1 U.1 U.2)) W := by
          unfold flatPullbackBasisCycle
          rw [Finset.sum_apply']
        rw [hDef]
        constructor
        · intro hComp
          let U0 : I := ⟨W.1, hComp⟩
          rw [Finset.sum_eq_single U0]
          · have hEq : (⟨U0.1, flat_pullback_dimension_over_field K hSrc hDst π flat r pure d V.1
                V.2.1 V.2.2 U0.1 U0.2, add_nonneg V.2.2 (Int.natCast_nonneg r)⟩ :
                {U : IntegralClosedSubstack Xs //
                  U.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧ 0 ≤ d + (r : ℤ)}) =
                W := Subtype.ext rfl
            rw [hEq, Finsupp.single_eq_same]
          · intro U _ hne
            apply Finsupp.single_eq_of_ne
            intro hEq
            exact hne (Subtype.ext (congrArg Subtype.val hEq).symm)
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ U0))
        · intro hNotComp
          refine Finset.sum_eq_zero fun U _ => ?_
          apply Finsupp.single_eq_of_ne
          intro hEq
          have hVal : U.1 = W.1 := (congrArg Subtype.val hEq).symm
          exact hNotComp (hVal ▸ U.2)
      constructor
      · intro hMax
        refine ⟨closedSubstack_witnessAtlas_exists hSrc (Q.inverseImage π.left) W.1 hMax.1 hMax.2, ?_⟩
        intro A hA p a hpe hps hLie
        obtain ⟨hn_nonneg, V₀, hV₀_Z, hV₀_max, hV₀_dim, hCompV₀, hV₀_uniq⟩ :=
          (dmFlatPullback_componentCorrespondence hSrc hDst π flat r pure Q d W.1 W.2.1 W.2.2).2 hMax
        let V₀' : {V : IntegralClosedSubstack Ys //
            V.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d} := ⟨V₀, hV₀_dim, hn_nonneg⟩
        let m : ℚ := Classical.choose (inverse_image_length_exists hSrc hDst π V₀ W.1 hCompV₀)
        have hm : HasFlatPullbackLength π V₀ W.1 m :=
          Classical.choose_spec (inverse_image_length_exists hSrc hDst π V₀ W.1 hCompV₀)
        have hSumEq : (pullCyc αY) W = αY V₀' * m := by
          rw [hEval]
          by_cases hMem : V₀' ∈ αY.support
          · rw [Finset.sum_eq_single V₀']
            · rw [(hBasisCoeff V₀').1 hCompV₀]
            · intro V _ hne
              have hVnot : ¬ IsInverseImageComponent π V.1 W.1 := fun hComp =>
                hne (Subtype.ext (hV₀_uniq V.1 hComp))
              rw [(hBasisCoeff V).2 hVnot, mul_zero]
            · intro hnot
              exact False.elim (hnot hMem)
          · have hZero : αY V₀' = 0 := Finsupp.notMem_support_iff.mp hMem
            rw [hZero, zero_mul]
            refine Finset.sum_eq_zero fun V hV => ?_
            have hne : V ≠ V₀' := fun hEq => hMem (hEq ▸ hV)
            have hVnot : ¬ IsInverseImageComponent π V.1 W.1 := fun hComp =>
              hne (Subtype.ext (hV₀_uniq V.1 hComp))
            rw [(hBasisCoeff V).2 hVnot, mul_zero]
        rw [hSumEq]
        exact dmFlatPullback_atlasMultiplicityProduct hSrc hDst π flat Q d αY hαY V₀ hV₀_dim hn_nonneg
          hV₀_Z hV₀_max W.1 hMax.1 hMax.2 hCompV₀ m hm A hA p a hpe hps hLie.1 hLie.2
      · intro hNotMax
        rw [hEval]
        refine Finset.sum_eq_zero fun V hV => ?_
        have hVnot : ¬ IsInverseImageComponent π V.1 W.1 := by
          intro hComp
          have hVnz : αY V ≠ 0 := Finsupp.mem_support_iff.mp hV
          have hVmax : V.1.W ≤ Q ∧
              ∀ V' : IntegralClosedSubstack Ys, V'.W ≤ Q → V.1.W ≤ V'.W → V'.W ≤ V.1.W := by
            by_contra hVnotMax
            exact hVnz ((hαY V).2 hVnotMax)
          exact hNotMax ((dmFlatPullback_componentCorrespondence hSrc hDst π flat r pure Q d W.1
            W.2.1 W.2.2).1 V.1 hVmax.1 hVmax.2 hComp)
        rw [(hBasisCoeff V).2 hVnot, mul_zero]
    exact (closedSubstackFundamentalCycle_existsUnique Xs hSrc (Q.inverseImage π.left)
      (d + (r : ℤ))).unique hFund hαX
  let eY := (rationalChowQuotientComparison Ys hDst d).exists.choose
  let eX := (rationalChowQuotientComparison Xs hSrc (d + (r : ℤ))).exists.choose
  change eX.toLinearMap
      (FlatPullback K hSrc hDst π flat r pure d
        (eY.symm.toLinearMap (eY (Submodule.Quotient.mk αY)))) =
    eX (Submodule.Quotient.mk αX)
  have hCancel : eY.symm.toLinearMap (eY (Submodule.Quotient.mk αY)) =
      Submodule.Quotient.mk αY := eY.symm_apply_apply _
  rw [hCancel]
  have hMapQ : FlatPullback K hSrc hDst π flat r pure d (Submodule.Quotient.mk αY) =
      Submodule.Quotient.mk (pullCyc αY) := by
    rw [FlatPullback_mkQ]
    exact Submodule.mapQ_apply _ _ _ _
  rw [hMapQ, hCycle]
  rfl

@[blueprint "stack_flat_pullback_fundamental_class_from_class"]
theorem flatPullbackFundamentalClass_of_isIsoClosedSubstack
    {K : Type u} [Field K] {X V : StackOver (Spec (CommRingCat.of K))} {d : ℤ} {r : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hV : IsSeparatedDMFiniteType V)
    (π : StackOver.Hom V X) (flat : IsFlatMorphismDMStacks π.left)
    (pure : IsPureRelativeDimensionDMStacks π.left r)
    (C : ClosedSubstack V.X) (full : IsIso (ClosedSubstack.inclusionOver V C).left)
    (c : rationalChowGroup X.X d) (hc : IsFundamentalRationalClass X hX d c) :
    rationalChowFlatPullback hV hX π flat r pure d c =
      closedSubstackFundamentalChowClass V hV C (d + (r : ℤ)) := by
  classical
  obtain ⟨W, hWiso, hWcycle, hc⟩ := hc
  have allObjects_of_inclusion_isIso {Y : StackOver (Spec (CommRingCat.of K))}
      (D : ClosedSubstack Y.X)
      (hD : IsIso (ClosedSubstack.inclusionOver Y D).left) :
      ∀ (T : LocallyDiscrete Schemeᵒᵖ) (x : Y.X.toSchPseudofunctor.obj T),
        D.objects.prop T x := by
    intro T x
    let f := (ClosedSubstack.inclusionOver Y D).left
    letI : IsIso f := hD
    let g := inv f
    let y := (g.app T).toFunctor.obj x
    have hcomp : Pseudofunctor.StrongTrans.vcomp g f =
        Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor := IsIso.inv_hom_id f
    have hfun : (g.app T).toFunctor ⋙ (f.app T).toFunctor = 𝟭 _ :=
      congrArg (fun e => (e.app T).toFunctor) hcomp
    have hobj : ((g.app T).toFunctor ⋙ (f.app T).toFunctor).obj x =
        (f.app T).toFunctor.obj ((g.app T).toFunctor.obj x) :=
      CategoryTheory.Functor.comp_obj _ _ _
    have hxy : (f.app T).toFunctor.obj y = x := by
      simpa only [y] using hobj.symm.trans
        ((congrArg (fun F => F.obj x) hfun).trans (CategoryTheory.Functor.id_obj x))
    exact hxy ▸ y.2
  have hWi : W.inverseImage π.left = C := by
    let f : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom V.X X.X := π.left
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T
    funext x
    apply propext
    change (W.inverseImage f).objects.prop T x ↔ C.objects.prop T x
    rw [W.mem_inverseImage_iff f T x]
    constructor
    · intro _
      exact allObjects_of_inclusion_isIso C full T x
    · intro _
      exact allObjects_of_inclusion_isIso W hWiso T ((π.left.app T).toFunctor.obj x)
  have hpull :
      rationalChowFlatPullback hV hX π flat r pure d
        (closedSubstackFundamentalChowClass X hX W d) =
      closedSubstackFundamentalChowClass V hV (W.inverseImage π.left) (d + (r : ℤ)) :=
    rationalChowFlatPullback_closedSubstackFundamentalChowClass hV hX π flat pure W
  rw [hc]
  exact hpull.trans (congrArg
    (fun D => closedSubstackFundamentalChowClass V hV D (d + (r : ℤ))) hWi)

end HodgeAtoms.Stack
