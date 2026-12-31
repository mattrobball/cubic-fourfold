module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.localHomotopy.unshift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pushforward_base_change_shift.api
import Mathlib.Tactic.CategoryTheory.Slice

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback derivedPushforwardBaseChange)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
attribute [local instance 3000] Scheme.Modules.rightDerivedPushforward_commShift
attribute [local instance] schemeDerivedPullbackCommShift_gen
attribute [local instance] schemeDerivedAdjunction_commShift_gen

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- If a map out of a direct image restricts to a given map on an affine open, then its shift by one
restricts to the shift of that map. -/
theorem shiftedPushforwardMap_baseChange {C P Y X : Scheme.{u}} (i : C ⟶ P) (i' : Y ⟶ X) (a : X ⟶ P)
    (k : Y ⟶ C) (h : CommSq k i' i a) {L : C.Modules} {T : P.Modules} {L' : Y.Modules} {T' : X.Modules}
    (ℓ : (pullback k).obj L ≅ L') (t : (pullback a).obj T ≅ T') {m m' n n' : ℤ} (hm : 1 + m' = m)
    (hn : 1 + n' = n) (κ : R[i].obj ((D[C, m]).obj L) ⟶ (D[P, n]).obj T)
    (κ' : R[i'].obj ((D[Y, m]).obj L') ⟶ (D[X, n]).obj T')
    (hκ : (directImageBaseChange i i' a k h m ℓ) ≫
      κ' = L[a].map κ ≫ isSchemeAffinePullSingle a n t) :
    (directImageBaseChange i i' a k h m' ℓ) ≫
        shiftedPushforwardMap i' hm hn κ' =
      L[a].map (shiftedPushforwardMap i hm hn κ) ≫ isSchemeAffinePullSingle a n' t := by
  have hi := shiftedPushforwardMap_eq i hm hn κ
  have hi' := shiftedPushforwardMap_eq i' hm hn κ'
  rw [← rightDerivedPushforward_commShiftIso_eq_stacks i 1] at hi
  rw [← rightDerivedPushforward_commShiftIso_eq_stacks i' 1] at hi'
  rw [hi, hi']
  slice_lhs 1 3 => rw [← directImageBaseChange_shift i i' a k h hm ℓ]
  simp only [Category.assoc, Functor.map_comp]
  slice_lhs 4 5 => rw [← Functor.map_comp, hκ, Functor.map_comp]
  slice_rhs 4 5 => rw [isSchemeAffinePullSingle_shift a hn t]
  slice_rhs 3 4 => rw [Functor.commShiftIso_hom_naturality (L[a]) κ (1 : ℤ)]
  simp only [Category.assoc]

end HodgeAtoms
