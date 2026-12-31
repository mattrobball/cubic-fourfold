module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_extra_mark_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_chart_unit

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- On an étale stable map chart with the extra-mark fibre description,
the derived unit on the target stack is invertible on every shifted vector
bundle. The chart is specified by its two Cartesian legs. -/
theorem contractionUnit_of_extraMarkChart
    (V : SmoothProjectiveComplexVariety) (n : ℕ) (S : Over (Spec (.of ℂ)))
    [IsLocallyNoetherian S.left]
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap n S ξ.obj β)
    (hn : 0 < n) (hβn : β ≠ 0 ∨ 4 ≤ n)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hζ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (δ : S.left ⟶ ζ.obj.of.obj.curve.total)
    (hδ : δ ≫ ζ.obj.of.obj.curve.toBase = 𝟙 S.left)
    (hmodel : extraMarkFiberDescription hn
      (PrestableMap.const (q := 𝟙 S.left) ξ.obj.of.obj.curve (𝟙 _) (by simp))
      (PrestableMap.const (q := 𝟙 S.left) ζ.obj.of.obj.curve (𝟙 _) (by simp))
      (Iso.refl S.left) ρ hbase δ hδ)
    {X Y : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X Y)
    (a : StackInGroupoids.Hom (schemeStack ζ.obj.of.obj.curve.total) Y)
    (k : StackInGroupoids.Hom (schemeStack ξ.obj.of.obj.curve.total) X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hP : IsDeligneMumford (twoFibreProductStack f a))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (Q : TwoCartesianSquare f a)
    (apex : Q.apex = (schemeStack ξ.obj.of.obj.curve.total).toSchPseudofunctor)
    (fst : HEq Q.fst k) (snd : HEq Q.snd (schemeStackMap ρ))
    (W : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (hW : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) W) (j : ℤ) :
    IsIso ((derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism f hY hX)).derivedAdj.unit.app
        ((DerivedCategory.singleFunctor _ j).obj W)) := by
  have hp : IsProper (ρ ≫ ζ.obj.of.obj.curve.toBase) := by rw [hbase]; infer_instance
  have : IsProper ρ := IsProper.of_comp ρ ζ.obj.of.obj.curve.toBase
  have hu := extraMarkStructureSheafUnit V n S ξ β hβ hn hβn ζ hζ ρ hbase hmap δ hδ hmodel
  let sq := TwoCartesianSquareAt.mk Q apex fst snd
  let e := twoFibreProductLift.{0, 1, 0, 1} f a k (schemeStackMap ρ) sq.comm
  have : ∀ b, (e.app b).toFunctor.IsEquivalence :=
    twoCartesianSquareAt_lift_app_isEquivalence Q k (schemeStackMap ρ) apex fst snd
  exact contractionUnit_single_isIso_of_schemeCover f a hX hY
    (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _) hP hf ha hs
    ρ e.equivalenceOfIsEquivalence (twoFibreProductLift_sndIso f a k (schemeStackMap ρ) sq.comm)
    hu W hW j

end HodgeAtoms.Stack
