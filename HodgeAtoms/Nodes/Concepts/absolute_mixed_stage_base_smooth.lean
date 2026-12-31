module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.api
public import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.edidinGrahamMixedQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.equivalence_invariance.inverse
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- An empty scheme has no geometric points in its scheme stack. -/
theorem geometricPoint_isEmpty_of_isEmpty_scheme {Y : Scheme.{u}} (hY : IsEmpty ↥Y) :
    IsEmpty (GeometricPoint (schemeStack Y)) := by
  refine ⟨fun x => ?_⟩
  letI := x.instField
  letI := x.instIsAlgClosed
  let K := x.K
  let T : Scheme.{u} := Spec (CommRingCat.of K)
  let obj := (x.point.app (.mk (op T))).toFunctor.obj
    (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩)
  let f : T ⟶ Y := obj.down.as
  exact hY.false (f.base (IsLocalRing.closedPoint K))

/-- A stable pair whose representation dimension is smaller than the rank has an empty
quotient scheme: the quotient of the empty torsor is empty. -/
theorem pairQuotient_isEmpty_of_dimension_lt {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (h : a.pair.dimension < r) :
    IsEmpty ↥a.pair.quotient.left := by
  letI := a.pair.action
  refine ⟨fun b => ?_⟩
  have hemptyU := pair_openTorsor_isEmpty_of_dimension_lt (k := k) (r := r) a h
  have hsurj : Surjective a.pair.openTorsor.π.left :=
    a.pair.openTorsor.isTorsor.isSurjective
  obtain ⟨u, _hu⟩ := hsurj.surj b
  exact (hemptyU.false u).elim

/-- The mixed stage for the base action of the absolute Edidin–Graham mixed-space datum of
a stable pair is a smooth algebraic stack of dimension `dim V - r` (the dimension of the
quotient scheme `B = U/T`). -/
theorem absoluteMixedStageBase_smoothAlgebraicStack {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    {q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    SmoothAlgebraicStackOfDimension
      (a.mixed (Q := (absoluteEdidinGrahamMixedSpaces q).base)
        (absoluteEdidinGrahamMixedSpaces q).baseAction)
      (0 + a.pair.dimension - r) := by
  rw [absoluteEdidinGrahamMixedSpaces_mixed_baseAction (q := q) a]
  set BT := quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k)))) with hBTdef
  set P := StackOver.twoFibreProduct (𝟙 (StackOver.toOver BT)) a.classifying with hP
  have hB0 : StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom)) =
      (⟨schemeStack a.pair.quotient.left,
      schemeStackMap a.pair.quotient.hom⟩ : StackOver (Spec (CommRingCat.of k))) := by
    unfold StackOver.ofAlgSpace
    congr 1
  have hpair := pair_quotient_smoothOfRelativeDimension (k := k) (r := r) a
  -- the second projection is a fiberwise equivalence
  have he : (StackOver.twoFibreProductSnd (𝟙 (StackOver.toOver BT)) a.classifying).left.IsFiberwiseEquiv := by
    exact TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd_id
      (Z := BT.X) (g := a.classifying.left)
  obtain ⟨e', he'⟩ := equivalence_invariance_inverse
    (StackOver.twoFibreProductSnd (𝟙 (StackOver.toOver BT)) a.classifying) he
  -- algebraic stack
  have hAlgBT : IsAlgebraicStack BT.X := by
    haveI : Smooth (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))).hom := by
      haveI : SmoothOfRelativeDimension r
          (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))).hom :=
        splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
      exact SmoothOfRelativeDimension.smooth r _
    exact quotientStackByGroupScheme_isArtin
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hAlgB : IsAlgebraicStack (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X := by
    rw [hB0]
    exact (schemeStack_isDeligneMumford _).isAlgebraicStack
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]
    show IsAlgebraicStack (twoFibreProductStack
      (Over.Hom.left (𝟙 (StackOver.toOver BT))) (Over.Hom.left a.classifying))
    exact twoFibreProduct_isAlgebraicStack _ _ hAlgBT hAlgBT hAlgB
  · haveI : SmoothOfRelativeDimension (a.pair.dimension - r) a.pair.quotient.hom := hpair
    exact IsSmoothOver.ofFiberwiseEquiv e' he' (by
      rw [hB0]
      exact schemeStack_smoothOver a.pair.quotient.hom
        (SmoothOfRelativeDimension.smooth (a.pair.dimension - r) a.pair.quotient.hom))
  · by_cases hlt : a.pair.dimension < r
    · -- empty geometric points
      have hEmptyY : IsEmpty ↥a.pair.quotient.left :=
        pairQuotient_isEmpty_of_dimension_lt (k := k) (r := r) a hlt
      have hEmptyS : IsEmpty (GeometricPoint (schemeStack a.pair.quotient.left)) :=
        geometricPoint_isEmpty_of_isEmpty_scheme hEmptyY
      have hEmptyB : IsEmpty (GeometricPoint (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X) := by
        rw [hB0]
        exact hEmptyS
      exact hasDimensionAt_of_isFiberwiseEquiv e' he' (fun x => (hEmptyB.false x).elim)
    · have hge : r ≤ a.pair.dimension := Nat.le_of_not_lt hlt
      have hdim : ((a.pair.dimension - r : ℕ) : ℤ) = 0 + (a.pair.dimension : ℤ) - r := by
        omega
      rw [← hdim]
      refine hasDimensionAt_of_isFiberwiseEquiv e' he' ?_
      rw [hB0]
      exact smoothSchemeStack_hasDimensionAt a.pair.quotient.hom hpair

end HodgeAtoms.Stack
