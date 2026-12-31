module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_stable_range_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_stable_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false

/-- The expansion model is unchanged on replacing both targets by the base. -/
theorem forgettingConstantModel {S W : Scheme.{0}} {p : W ⟶ S} {n : ℕ}
    (F : PrestableMap p (n+1)) (G : PrestableMap p n)
    (r : F.curve.total ⟶ G.curve.total) (hb : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hx : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl _) r hb δ hδ) :
    extraMarkFiberDescription (Nat.succ_pos n)
      (PrestableMap.const (q := 𝟙 S) F.curve (𝟙 _) (by simp))
      (PrestableMap.const (q := 𝟙 S) G.curve (𝟙 _) (by simp))
      (Iso.refl S) r hb δ hδ := by
  have h := (extraMarkFiberDescription_iff (Nat.succ_pos n) F G (Iso.refl _) r hb δ hδ).mp hx
  refine (extraMarkFiberDescription_iff (Nat.succ_pos n) (PrestableMap.const (q := 𝟙 S) F.curve (𝟙 _) (by simp)) (PrestableMap.const (q := 𝟙 S) G.curve (𝟙 _) (by simp)) (Iso.refl S) r hb δ hδ).mpr
    ⟨Category.id_comp _, ?_, h.2.2⟩
  simp only [PrestableMap.const_map, Iso.refl_hom, Category.comp_id, hb]

/-- For any family of `(n + 1)`-marked stable maps to `V` of degree `β` in the stable range
over a locally Noetherian complex base `S`, if the chosen forgetting contraction realizes
the pullback of a representable morphism `f : X ⟶ Y` of Deligne–Mumford stacks along a
representable surjective étale map `a` from the contracted curve (with Deligne–Mumford
two-fibre product), then the derived adjunction unit of `f` is invertible at every shifted
finite locally free sheaf on `Y`. -/
theorem forgettingAtlasFamily
    (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed V n β
    letI := degreeStableMapProperty_isClosed V (n + 1) β
    let Mn1 := (degreeStableMapProperty V (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange V n β hStable).2.val
    ∀ (S : Over (Spec (.of ℂ))) (η : Mn1.obj ⟨op S⟩) [IsLocallyNoetherian S.left],
      let ζ := (d.1.app ⟨op S⟩).toFunctor.obj η
      let r := d.2.2.2 S η
      ∀ {X Y : StackInGroupoids.{0}}
        (f : StackInGroupoids.Hom X Y)
        (a : StackInGroupoids.Hom (schemeStack ζ.obj.of.obj.curve.total) Y)
        (k : StackInGroupoids.Hom (schemeStack η.obj.of.obj.curve.total) X)
        (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
        (_hP : IsDeligneMumford (twoFibreProductStack f a))
        (_hf : IsRepresentableWith (fun _ _ _ => True) f)
        (_ha : IsRepresentableWith (HoldsViaSome @Etale) a)
        (_hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
        (Q : TwoCartesianSquare f a)
        (_apex : Q.apex = (schemeStack η.obj.of.obj.curve.total).toSchPseudofunctor)
        (_fst : HEq Q.fst k) (_snd : HEq Q.snd (schemeStackMap r))
        (W : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
        (_hW : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) W)
        (j : ℤ),
        IsIso ((derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hY hX)).derivedAdj.unit.app
            ((DerivedCategory.singleFunctor _ j).obj W)) := by
  have := degreeStableMapProperty_isClosed V n β
  have := degreeStableMapProperty_isClosed V (n + 1) β
  intro Mn1 d S η _ ζ r X Y f a k hX hY hP hf ha hs Q apex fst snd W hW j
  obtain ⟨hbase, hmap, -, hx, -⟩ := forgettingStableRangeContraction V n β hStable S η
  let F := η.obj.of.obj
  let G := ζ.obj.of.obj
  let δ : S.left ⟶ G.curve.total := F.curve.marking 0 ≫ r
  have hδ : δ ≫ G.curve.toBase = 𝟙 S.left := by
    rw [Category.assoc, hbase, F.curve.marking_comp_toBase]
  have hmodel := forgettingConstantModel F G r hbase δ hδ hx
  have : IsGrothendieckProjective V.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  have hβ : homologicalDegreeSubstackCondition V.scheme V.structureMap (n + 1) S η.obj β :=
    (homologicalDegreeSubstackCondition_iff V.scheme V.structureMap (n + 1) S η.obj β).mpr
      (degreeStableMapProperty_degree η.property)
  have hζ : homologicalDegreeSubstackCondition V.scheme V.structureMap n S ζ.obj β :=
    (homologicalDegreeSubstackCondition_iff V.scheme V.structureMap n S ζ.obj β).mpr
      (degreeStableMapProperty_degree ζ.property)
  let ξs : (stableMapSlicePseudofunctor V.structureMap (n + 1)).obj (LocallyDiscrete.mk (op S)) :=
    ObjectProperty.FullSubcategory.mk η.obj (degreeStableMapProperty_stable η.property)
  let ζs : (stableMapSlicePseudofunctor V.structureMap n).obj (LocallyDiscrete.mk (op S)) :=
    ObjectProperty.FullSubcategory.mk ζ.obj (degreeStableMapProperty_stable ζ.property)
  exact contractionUnit_of_extraMarkChart V (n + 1) S ξs β hβ (Nat.succ_pos n)
    (hStable.imp_right (by omega)) ζs hζ r hbase hmap δ hδ hmodel
    f a k hX hY hP hf ha hs Q apex fst snd W hW j

end HodgeAtoms.Stack
