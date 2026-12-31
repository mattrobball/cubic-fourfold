module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_restriction
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.monomial_one

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# The descent of the weight-one summand on a stack with trivial action, restricted to a stack over it
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- On a stack with trivial torus action, a descent of the weight-one summand which makes the
inclusion of the summand equivariant is the one given by the equality of the action map with the
projection. -/
theorem weightOne_descentIso_eq {k : Type} [Field k] {r : ℕ}
    (L : FppfSliceStack (Spec (CommRingCat.of k))) (hL : IsDeligneMumford (OnBase L).X)
    {K : DerivedCategory (DifferentialStackModules (OnBase L).X)}
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, r)).X
      hL (trivialDmStackGroupAction Spl(k, r) L) K
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, r) (OnBase L) hL)
      (smallEtaleHasDerivedCategory _))
    (W : SplitTorusWeightSummandsObjData r L hL K desc)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, r)).X
      hL (trivialDmStackGroupAction Spl(k, r) L) (W.summand 1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, r) (OnBase L) hL)
      (smallEtaleHasDerivedCategory _))
    (hd : IsEquivariantDerivedHom hL (trivialDmStackGroupAction Spl(k, r) L) d desc (W.split 1).i)
    (h : groupSchemeActionProjectionPseudofunctor (Spl(k, r)).X (OnBase L) =
      (trivialDmStackGroupAction Spl(k, r) L).smul) :
    d.descentIso = (dmEtaleDerivedTwoMorphism hL
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL) (eqToIso h)).app
        (W.summand 1) := by
  classical
  let T := Spl(k, r)
  let P := groupSchemeActionProjectionPseudofunctor T.X (OnBase L)
  let A := (trivialDmStackGroupAction T L).smul
  have hP := groupSchemeActionProduct_isDeligneMumford T (OnBase L) hL
  let U := dmStackDerivedPullback P hL hP
  let V := dmStackDerivedPullback A hL hP
  let i := (W.split 1).i
  let j := (W.split 1).r
  have hi : i ≫ derivedWeightProjector r L hL K desc 1 = i := by
    rw [← W.split_r_i, ← Category.assoc, (W.split 1).retract, Category.id_comp]
  have hone : splitTorusMonomialMultiplication (OnBase L)
      (1 : TauCeti.SplitTorus.characterGroup (Fin r)) = 𝟙 _ := by
    simpa using splitTorusMonomialMultiplication_one (OnBase L)
  have hm := ((derivedWeightProjector_comp_and_monomial r L hL desc).2 1).1
  rw [hone, derivedUnitAction_id, Category.comp_id] at hm
  have hinv : U.map i ≫ (trivialActionDescentAut r L hL K desc).hom = U.map i := by
    calc
      _ = U.map (i ≫ derivedWeightProjector r L hL K desc 1) ≫
          (trivialActionDescentAut r L hL K desc).hom := by rw [hi]
      _ = U.map (i ≫ derivedWeightProjector r L hL K desc 1) := by
          rw [U.map_comp, Category.assoc]
          exact congrArg (U.map i ≫ ·) hm
      _ = _ := by rw [hi]
  have hAut : (trivialActionDescentAut r L hL K desc).hom =
      desc.descentIso.hom ≫ (dmStackDerivedPullbackEqualityAppIso A P h.symm hL hP K).hom := by
    rw [trivialActionDescentAut_def r L hL K desc]
    simp only [Iso.trans_hom]
    rfl
  have hd' : U.map i ≫ desc.descentIso.hom = d.descentIso.hom ≫ V.map i :=
    (isEquivariantDerivedHom_iff hL _ d desc i).mp hd
  rw [hAut, dmStackDerivedPullbackEqualityAppIso_symm h, Iso.symm_hom,
    ← Category.assoc, hd', Iso.comp_inv_eq, dmStackDerivedPullbackEqualityAppIso_naturality] at hinv
  have hret : V.map i ≫ V.map j = 𝟙 _ := by
    rw [← V.map_comp, (W.split 1).retract, V.map_id]
  apply Iso.ext
  have he : ∀ (a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase L)).X
      (OnBase L).X) (e : P = a), ((dmEtaleDerivedTwoMorphism hL hP (eqToIso e)).app
        (W.summand 1)).hom = (dmStackDerivedPullbackEqualityAppIso P a e hL hP (W.summand 1)).hom := by
    intro a e
    subst a
    rw [dmStackDerivedPullbackEqualityAppIso_rfl]
    exact dmEtaleDerivedTwoMorphism_refl_app hL hP P _
  rw [he A h]
  have cancel : ∀ (x y : U.obj (W.summand 1) ⟶ V.obj (W.summand 1)),
      x ≫ V.map i = y ≫ V.map i → x = y := by
    intro x y e
    exact (Category.comp_id x).symm.trans ((congrArg (x ≫ ·) hret.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.map j) e).trans
        ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) hret).trans (Category.comp_id y))))))
  exact cancel _ _ hinv

end HodgeAtoms
