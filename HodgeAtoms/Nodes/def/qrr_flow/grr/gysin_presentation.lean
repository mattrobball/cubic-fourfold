module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_transport

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
public import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_map
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.def.chow.bivariant_cap.fundamental
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A scheme proper over a separated finite type scheme again presents a
separated stack of finite type. -/
theorem schemeStack_dm_comp {P Q : Over S₀}
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (j : Q.left ⟶ P.left) [IsProper j] (hj : j ≫ P.hom = Q.hom) :
    IsSeparatedDMFiniteType (schemeOverStack Q) := by
  have : IsSeparated P.hom := schemeStack_isSeparated_of_isSeparatedStack P hP.2.1
  have : LocallyOfFiniteType P.hom := locallyOfFiniteType_of_schemeOverStack hP
  have : QuasiCompact P.hom := schemeStack_quasiCompact_of_isFiniteTypeStack P hP.2.2
  have : IsSeparated Q.hom := hj ▸ (inferInstance : IsSeparated (j ≫ P.hom))
  have : LocallyOfFiniteType Q.hom := hj ▸ (inferInstance : LocallyOfFiniteType (j ≫ P.hom))
  have : QuasiCompact Q.hom := hj ▸ (inferInstance : QuasiCompact (j ≫ P.hom))
  exact schemeStackSeparatedDMFiniteType Q

/-- Present the centre of the stack refined Gysin operation by the scheme
pullback, compatibly with both projections. -/
@[blueprint "HodgeAtoms.Stack.schemeGysin_presentation"]
theorem schemeGysin_presentation {P : Over S₀} {Y Z : Scheme.{0}}
    (k : Y ⟶ P.left) (i : Z ⟶ P.left) [AlgebraicGeometry.IsClosedImmersion i]
    (hY : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (k ≫ P.hom))))
    (f : StackOver.Hom (schemeOverStack (Over.mk (i ≫ P.hom))) (schemeOverStack P))
    (hf : f.left = schemeStackMap i)
    (g : StackOver.Hom (schemeOverStack (Over.mk (k ≫ P.hom))) (schemeOverStack P))
    (hg : g.left = schemeStackMap k)
    (hT : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g f)) :
    let D : Over S₀ := Over.mk (pullback.fst i k ≫ i ≫ P.hom)
    ∃ (hD : IsSeparatedDMFiniteType (schemeOverStack D))
      (d : StackOver.Hom (schemeOverStack D) (StackOver.twoFibreProduct g f)),
      d.left.IsFiberwiseEquiv ∧ IsProperMorphismDMStacks hD hT d ∧
      d.left.vcomp (StackOver.twoFibreProductFst g f).left = schemeStackMap (pullback.snd i k) ∧
      d.left.vcomp (StackOver.twoFibreProductSnd g f).left = schemeStackMap (pullback.fst i k) := by
  intro D
  have hw : pullback.snd i k ≫ k ≫ P.hom = D.hom := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]; rfl
  have hp : IsProper (pullback.snd i k) := inferInstance
  have hD := schemeStack_dm_comp (Q := D) hY (pullback.snd i k) hw
  let a : D ⟶ Over.mk (i ≫ P.hom) := Over.homMk (pullback.fst i k) rfl
  let b : D ⟶ Over.mk (k ≫ P.hom) := Over.homMk (pullback.snd i k) hw
  have hsq : IsTwoCartesian (schemeOverStackMap b).left (schemeOverStackMap a).left g.left f.left := by
    rw [schemeOverStackMap_left, schemeOverStackMap_left, hg, hf]
    exact schemePullbackIsTwoCartesian (IsPullback.of_hasPullback i k).flip
  obtain ⟨d,hd,⟨ha⟩,⟨hb⟩⟩ := isTwoCartesian_equiv_twoFibreProduct f g
    (schemeOverStackMap a) (schemeOverStackMap b) hsq
  exact ⟨hD,d,hd,(equiv_isProper_flat_pureDimensionZero hD hT d hd).1,
    (HodgeAtoms.hom_schemeStack_eq_of_iso hb).trans (schemeOverStackMap_left b),
    (HodgeAtoms.hom_schemeStack_eq_of_iso ha).trans (schemeOverStackMap_left a)⟩
end HodgeAtoms.Stack
