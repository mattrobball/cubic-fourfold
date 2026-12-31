module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_basis_eq_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_eq_pushforward_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_comp_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_inverse_image_component_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.preserves_rat_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Vanishing of fundamental classes of dimension `k` transports along a fibrewise
equivalence of stacks. See the node sketch. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.glue_equiv_transport"]
theorem localizationGlueVanishingEquiv
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (k : ℤ) (hk : 0 ≤ k)
    (hvan : ∀ W : {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K X hX k) :
    ∀ W : {W : IntegralSubstack.IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K Y hY k := by
  intro W'
  let eF : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom X.X Y.X :=
    CategoryTheory.Over.Hom.left e
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eF.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨S⟩⟩ => (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp heEquiv S
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eF
  -- the inverse equivalence over `Spec K`, as in `equivalence_invariance_inverse`
  let ē : StackOver.Hom Y X := StackOver.Hom.mk' E.inv fun T y => by
    rw [← e.str_app T ((E.inv.app (.mk (op T))).toFunctor.obj y)]
    have happ : E.inv.app (.mk (op T)) =
        (eF.app (.mk (op T))).toFunctor.inv.toCatHom :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app eF (.mk (op T))
    have hcounit : (eF.app (.mk (op T))).toFunctor.obj
        ((E.inv.app (.mk (op T))).toFunctor.obj y) ⟶ y := by
      rw [happ]
      exact (eF.app (.mk (op T))).toFunctor.asEquivalence.counit.app y
    exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
      ((Y.toBase.app (.mk (op T))).toFunctor.map hcounit)
  have hēleft : ē.left = E.inv := by
    dsimp only [ē]
    exact StackOver.Hom.toStrongTrans_mk' E.inv _
  have hēEquiv : ē.left.IsFiberwiseEquiv := by
    refine (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
      fun T => ?_
    rw [hēleft]
    change ((Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eF).inv.app
      (.mk (op T))).toFunctor.IsEquivalence
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    exact (eF.app (.mk (op T))).toFunctor.asEquivalence.symm.isEquivalence_functor
  obtain ⟨heProper, heFlat, heDim⟩ := equiv_isProper_flat_pureDimensionZero hX hY e heEquiv
  obtain ⟨hēProper, hēFlat, hēDim⟩ := equiv_isProper_flat_pureDimensionZero hY hX ē hēEquiv
  have hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor) := by
    rw [hēleft]
    have hEhom : E.hom = eF := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom eF
    exact ⟨eqToIso (show E.inv ≫ eF = E.inv ≫ E.hom by rw [hEhom]) ≪≫ E.counit⟩
  have hcomp' : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left) ≫ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left)) ≅ 𝟙 X.X.toSchPseudofunctor) := by
    rw [hēleft]
    have hEhom : E.hom = eF := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom eF
    exact ⟨eqToIso (show eF ≫ E.inv = E.hom ≫ E.inv by rw [hEhom]) ≪≫ E.unit.symm⟩
  -- the unique inverse-image component of `W'` along `e`
  obtain ⟨Z, hZdim, hZcomp, huniq, _⟩ :=
    exists_unique_inverseImageComponent_of_isEquivalence hX hY e heEquiv ē hēEquiv hcomp
      hēProper k W'.1 W'.2.1 hk
  haveI := inverse_image_components_finite hX hY e heFlat W'.1
  haveI : Fintype {Z' : IntegralSubstack.IntegralClosedSubstack X //
      IsInverseImageComponent e W'.1 Z'} := Fintype.ofFinite _
  have hbasis : flatPullbackBasisCycle hX hY e heFlat 0 heDim k W'.1 W'.2.1 hk
        (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim k W'.1 W'.2.1 hk) =
      Finsupp.single ⟨Z, flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim k W'.1
        W'.2.1 hk Z hZcomp, by omega⟩ 1 := by
    rw [flatPullbackBasisCycle_apply hX hY e heFlat 0 heDim k W'.1 W'.2.1 hk
      (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim k W'.1 W'.2.1 hk)]
    rw [Finset.sum_eq_single ⟨Z, hZcomp⟩]
    · have hchoose : Classical.choose
          (inverse_image_length_exists hX hY e W'.1 Z hZcomp) = 1 :=
        inverse_image_length_unique e W'.1 Z
          (Classical.choose_spec (inverse_image_length_exists hX hY e W'.1 Z hZcomp))
          (hasFlatPullbackLength_one_of_isEquivalence hX hY e heEquiv ē hēEquiv hcomp
            W'.1 Z hZcomp)
      rw [hchoose]
    · intro b _ hb
      exfalso
      exact hb (Subtype.ext (huniq b.1 b.2))
    · intro habs
      simp at habs
  -- cast helpers for the `k + 0 = k` reindexing
  have hval : ∀ {a b : ℤ} (h : a = b)
      (i : {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}),
      (cast (congrArg (fun d : ℤ => {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) h) i).1 = i.1 := by
    intro a b h i
    cases h
    rfl
  have hcastsingle : ∀ {a b : ℤ} (h : a = b)
      (i : {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}) (c : ℚ),
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h)
          (Finsupp.single i c) =
        Finsupp.single (cast (congrArg (fun d : ℤ =>
          {W : IntegralSubstack.IntegralClosedSubstack X //
            W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) h) i) c := by
    intro a b h i c
    cases h
    rfl
  have hpushcast : ∀ {a b : ℤ} (h : a = b)
      (β : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 a),
      cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h)
          ((cyclePushforward hX hY e heProper a) β) =
        (cyclePushforward hX hY e heProper b)
          (cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) β) := by
    intro a b h β
    cases h
    rfl
  have hRcast : ∀ {a b : ℤ} (h : a = b)
      (β : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a),
      β ∈ rationalEquivalenceSubspace K Y hY a →
      cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h) β ∈
        rationalEquivalenceSubspace K Y hY b := by
    intro a b h β hβ
    cases h
    exact hβ
  -- pushforward along `e` of `[Z]` is `[W']`
  have hpush2 : (cyclePushforward hX hY e heProper k) (Finsupp.single ⟨Z, hZdim, hk⟩ 1) =
      Finsupp.single W' 1 := by
    have hcomp2 := cyclePushforward_comp_flatPullback_of_isEquivalence hX hY e heEquiv
      heProper heFlat heDim k (Finsupp.single W' 1)
    have hsingle : (flatPullbackCycleMap hX hY e heFlat 0 heDim
          (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) k)
          (Finsupp.single W' 1) =
        flatPullbackBasisCycle hX hY e heFlat 0 heDim k W'.1 W'.2.1 hk
          (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim k W'.1 W'.2.1 hk) := by
      have happ := flatPullbackCycleMap_apply hX hY e heFlat 0 heDim
        (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) k
        (Finsupp.single W' 1)
      simpa using happ
    rw [hsingle, hbasis] at hcomp2
    have hcastZ : cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
        (show k + ((0 : ℕ) : ℤ) = k by simp))
        (Finsupp.single ⟨Z, flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim k
          W'.1 W'.2.1 hk Z hZcomp, by omega⟩ (1 : ℚ)) =
        Finsupp.single ⟨Z, hZdim, hk⟩ 1 := by
      rw [hcastsingle (show k + ((0 : ℕ) : ℤ) = k by simp)]
      congr 1
      apply Subtype.ext
      exact hval (show k + ((0 : ℕ) : ℤ) = k by simp) _
    have hcastEq : cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2)
        (show k + ((0 : ℕ) : ℤ) = k by simp))
        ((cyclePushforward hX hY e heProper (k + ((0 : ℕ) : ℤ)))
          (Finsupp.single ⟨Z, flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim k
            W'.1 W'.2.1 hk Z hZcomp, by omega⟩ 1)) =
        (cyclePushforward hX hY e heProper k) (Finsupp.single ⟨Z, hZdim, hk⟩ 1) := by
      rw [hpushcast (show k + ((0 : ℕ) : ℤ) = k by simp), hcastZ]
    rw [hcastEq] at hcomp2
    exact hcomp2
  -- `[W']` is the flat pullback of `[Z]` along `ē`, up to reindexing
  have hfull := flatPullbackCycleMap_eq_cyclePushforward_inv_of_isEquivalence hY hX ē
    hēEquiv hēProper hēFlat hēDim e heEquiv hcomp' heProper k
    (Finsupp.single ⟨Z, hZdim, hk⟩ 1)
  rw [hpush2] at hfull
  have hmem : flatPullbackCycleMap hY hX ē hēFlat 0 hēDim
        (flat_pullback_dimension_over_field K hY hX ē hēFlat 0 hēDim) k
        (Finsupp.single ⟨Z, hZdim, hk⟩ 1) ∈
      rationalEquivalenceSubspace K Y hY (k + ((0 : ℕ) : ℤ)) :=
    flat_pullback_preserves_rat_equiv K hY hX ē hēFlat 0 hēDim k (hvan ⟨Z, hZdim, hk⟩)
  rw [← hfull]
  exact hRcast (show k + ((0 : ℕ) : ℤ) = k by simp) _ hmem

end HodgeAtoms.Stack
