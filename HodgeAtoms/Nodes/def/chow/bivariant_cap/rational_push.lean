module

public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap


import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

variable {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] {g : W ⟶ P}
    [LocallyOfFiniteType g.left] {p : ℤ}
    {c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p}

open HodgeAtoms.Chow.StacksHomotopyBridge

/-- The inverse rational equivalence is the extension of the cycle comparison. -/
theorem schemeRationalChow_symm_apply (X : Over S₀) [LocallyOfFiniteType X.hom] (k : ℤ)
    (x : rationalChowGroup (schemeOverStack X).X k) :
    letI : X.left.Over S₀ := ⟨X.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType X.hom)
    haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    (schemeRationalChow X k).symm x =
      LinearMap.baseChange ℚ (AddMonoidHom.toIntLinearMap
        ((tauCeti_chowEquiv X.hom k).toAddMonoidHom.comp (chowGroupSchemeStackHom ℂ X.left k))) x := by
  rw [schemeRationalChow_eq, chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom]
  rfl

/-- The rational equivalence from scheme classes to stack classes respects proper pushforward. -/
theorem schemeRationalChow_push (X Y : Over S₀) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (q : X ⟶ Y) [IsProper q.left] (k : ℤ) (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    (hp : IsProperMorphismDMStacks hX hY (schemeOverStackMap q))
    (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ X.hom k) :
    chowProperPushforward ℂ k hX hY (schemeOverStackMap q) hp (schemeRationalChow X k z) =
      schemeRationalChow Y k ((Stacks.Chow.properChowPushforward C₀ X.hom Y.hom q.left (Over.w q) k
        (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ z) := by
  let : X.left.Over S₀ := ⟨X.hom⟩
  let : Y.left.Over S₀ := ⟨Y.hom⟩
  have : LocallyOfFiniteType (X.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType X.hom)
  have : LocallyOfFiniteType (Y.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType Y.hom)
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  apply (schemeRationalChow Y k).symm.injective
  rw [LinearEquiv.symm_apply_apply, schemeRationalChow_symm_apply]
  have H := HodgeAtoms.trrScheme_push X Y q k hX hY (schemeOverStackMap q)
    (schemeOverStackMap_left q) hp (schemeRationalChow X k z)
  exact H.trans (congrArg _ ((schemeRationalChow_symm_apply X k _).symm.trans
    ((schemeRationalChow X k).symm_apply_apply z)))

/-- Rational extension of proper naturality for bivariant classes of schemes. -/
theorem rationalCap_proper {X Y : Scheme.{0}} (u : X ⟶ P.left) [LocallyOfFiniteType u]
    (q : Y ⟶ X) [IsProper q]
    (q' : pullback g.left (q ≫ u) ⟶ pullback g.left u) [IsProper q']
    (sq : IsPullback (pullback.snd g.left (q ≫ u)) q' q (pullback.snd g.left u))
    (hf : q' ≫ pullback.fst g.left u = pullback.fst g.left (q ≫ u))
    (k : ℤ) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ ((q ≫ u) ≫ P.hom) k) :
    (c.cap u k).toIntLinearMap.baseChange ℚ
      ((Stacks.Chow.properChowPushforward C₀ ((q ≫ u) ≫ P.hom) (u ≫ P.hom) q
        (Category.assoc _ _ _).symm k (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ z) =
    (Stacks.Chow.properChowPushforward C₀ (pullback.fst g.left (q ≫ u) ≫ W.hom)
      (pullback.fst g.left u ≫ W.hom) q' (by rw [← Category.assoc, hf]) (k - p)
      (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ
      ((c.cap (q ≫ u) k).toIntLinearMap.baseChange ℚ z) := by
  exact HodgeAtoms.trrRational_square _ _ _ _ (c.proper_naturality u q q' sq hf k _ _) z

end HodgeAtoms.Stack
