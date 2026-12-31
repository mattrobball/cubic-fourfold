module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.cone_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.smooth_charts_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.chart_fibre_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.normal_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.smooth_chart_str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralPushforwardCylinder
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TensorProduct Bicategory Order
open Opposite TauCeti.AlgebraicGeometry.Spaces

open scoped Pseudofunctor.StrongTrans Classical Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A contracting cone stack over a Deligne–Mumford stack, with charts from a
relative cone embedding chart model whose local inclusions and equivariant chart
restrictions compare it with the model, has dimension `b` at every geometric point
when the base `B` of the morphism `p` is smooth algebraic of pure dimension `b`. This
is the chart half of the intrinsic cone pure-dimension theorem, stated for an abstract
cone stack rather than for the package chosen from the big flat site. -/
theorem coneOfCharts_hasDimensionAt {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B b) (hX : IsDeligneMumford X.X)
    (p : StackOver.Hom X B)
    (joint : ∀ (T : Scheme) (t : StackInGroupoids.Hom (schemeStack T) X.X) (x : T),
      ∃ (W : RelativeConeEmbeddingChart p.left) (R : SpaceRep W.toSource t)
        (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    {C : StackInGroupoids.{0}} (πC : StackInGroupoids.Hom C X.X)
    (actC : HodgeAtoms.Cones.PointedContractingA1Action X.X C πC X.toBase)
    (chartModel : CotangentNormalSheafCharts p.left X.toBase)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    (incl : HodgeAtoms.Cones.EquivariantMorphism actC chartModel.action)
    (hrestr : ∀ c : RelativeConeEmbeddingChart p.left,
      EquivariantConeChartRestriction incl c.toSource (chartModel.ground c)
        (chartModel.baseOver c) (localInclusions.j c)) :
    ∀ x : GeometricPoint (⟨C, πC.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).X,
      HasDimensionAt (⟨C, πC.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) x b := by
  intro x
  classical
  -- a small family of charts of the cone, indexed by the points of an étale atlas of `X`
  obtain ⟨X0, atlas, hatEt, hatSurj⟩ := hX.exists_etale_atlas
  have hatSm : IsRepresentableWith (HoldsViaSome @Smooth) atlas := by
    refine ⟨hatEt.1, hatEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, h⟩ := hatEt.2.2 T t
    refine ⟨R, π, ?_⟩
    haveI : Etale _ := h
    infer_instance
  obtain ⟨W, qW, cW, r, hqW, hmem, hiso⟩ :=
    exists_small_chart_cover p.left (fun c => c) joint X0 atlas
  have hchart := fun z : X0 =>
    exists_smooth_chart_of_cone chartModel localInclusions incl (cW z) (hrestr (cW z))
  choose q hqSm hqSurj hqStr hqFib using hchart
  have hsurj : ∀ (K' : Type) [Field K'] [IsAlgClosed K']
      (x' : C.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K'))⟩),
      ∃ (z : X0) (a : Spec (CommRingCat.of K') ⟶ _),
        Nonempty (((q z).app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
          (show ULift.{1} (Discrete (Spec (CommRingCat.of K') ⟶ _)) from ⟨⟨a⟩⟩) ≅ x') := by
    intro K' _ _ x'
    obtain ⟨a, ⟨ia⟩⟩ := exists_point_lift_of_smooth_surjective atlas hatSm hatSurj K'
      ((πC.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj x')
    obtain ⟨w, hw⟩ := hmem (a default)
    haveI := hqW (a default)
    obtain ⟨m, hm⟩ :=
      Stacks.AlgebraicGeometry.exists_lift_of_etale_of_isAlgClosed (qW (a default)) a w hw
    have e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (hiso (a default)).some
      ⟨op (Spec (CommRingCat.of K'))⟩)).app
      (show ULift.{1} (Discrete (Spec (CommRingCat.of K') ⟶ W (a default))) from ⟨⟨m⟩⟩)
    have e0 : (atlas.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
          (show ULift.{1} (Discrete (Spec (CommRingCat.of K') ⟶ X0)) from ⟨⟨a⟩⟩) =
        (atlas.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
          (show ULift.{1} (Discrete (Spec (CommRingCat.of K') ⟶ X0)) from
            ⟨⟨m ≫ qW (a default)⟩⟩) := by
      rw [hm]
    obtain ⟨s, hs⟩ := hqSurj (a default) K' x' (m ≫ r (a default))
      ⟨ia.symm ≪≫ eqToIso e0 ≪≫ e⟩
    exact ⟨a default, s, hs⟩
  -- the ambient schemes of the charts are smooth over `K`
  have hground : ∀ z : X0, ∃ gP : (cW z).P ⟶ Spec (CommRingCat.of K),
      Smooth gP ∧ chartModel.ground (cW z) = (cW z).i ≫ gP := by
    intro z
    refine ⟨B.str (((cW z).toTarget.app ⟨op (cW z).P⟩).toFunctor.obj
      (show ULift.{1} (Discrete ((cW z).P ⟶ (cW z).P)) from ⟨⟨𝟙 _⟩⟩)),
      smooth_str_of_smooth_chart B hB.1 hB.2.1 (cW z).toTarget (cW z).smooth, ?_⟩
    let one : (schemeStack (cW z).U).toSchPseudofunctor.obj ⟨op (cW z).U⟩ :=
      (show ULift.{1} (Discrete ((cW z).U ⟶ (cW z).U)) from ⟨⟨𝟙 _⟩⟩)
    have h1 : X.str (((cW z).toSource.app ⟨op (cW z).U⟩).toFunctor.obj one) =
        chartModel.ground (cW z) := by
      have i := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (chartModel.baseOver (cW z))
        ⟨op (cW z).U⟩)).app one
      exact (Discrete.eq_of_hom i.hom).trans
        (congrArg (fun z => z.down.as) (schemeStackMap_app_id (chartModel.ground (cW z))))
    have ov := (cW z).overTarget
    dsimp only at ov
    have i2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ov ⟨op (cW z).U⟩)).app one
    have h2 := StacksBridge.str_eq_of_hom B i2.hom
    have h3 := StackOver.Hom.str_app p (cW z).U
      (((cW z).toSource.app ⟨op (cW z).U⟩).toFunctor.obj one)
    have h4 := str_schemeStack_app B (cW z).toTarget (𝟙 (cW z).U ≫ (cW z).i)
    rw [← h1, ← h3]
    refine h2.symm.trans (h4.trans ?_)
    rw [Category.id_comp]
  have hstr : ∀ z : X0, letI := (cW z).isClosedImmersion
      (⟨C, πC.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).str
        (((q z).app ⟨op (cW z).i.normalCone⟩).toFunctor.obj
          (show ULift.{1} (Discrete ((cW z).i.normalCone ⟶ (cW z).i.normalCone)) from
            ⟨⟨𝟙 _⟩⟩)) =
        (cW z).i.normalConeToBase ≫ chartModel.ground (cW z) := by
    intro z
    obtain ⟨i⟩ := hqStr z
    exact Discrete.eq_of_hom i.hom
  have hLFT : ∀ z : X0, letI := (cW z).isClosedImmersion
      LocallyOfFiniteType ((⟨C, πC.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).str
        (((q z).app ⟨op (cW z).i.normalCone⟩).toFunctor.obj
          (show ULift.{1} (Discrete ((cW z).i.normalCone ⟶ (cW z).i.normalCone)) from
            ⟨⟨𝟙 _⟩⟩))) := by
    intro z
    letI := (cW z).isClosedImmersion
    obtain ⟨gP, hsm, hg⟩ := hground z
    letI : (cW z).P.Over (Spec (CommRingCat.of K)) := ⟨gP⟩
    haveI : Smooth ((cW z).P ↘ Spec (CommRingCat.of K)) := hsm
    have := normalCone_locallyOfFiniteType (k := K) (cW z).i
    rw [hstr z, hg]
    exact this
  -- the dimension at `x`
  obtain ⟨z, s, ⟨φ0⟩⟩ := hsurj x.K ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
    (show ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ Spec (CommRingCat.of x.K))) from
      ⟨⟨𝟙 _⟩⟩))
  letI := (cW z).isClosedImmersion
  obtain ⟨R, -⟩ := (hqSm z).2.2 (Spec (CommRingCat.of x.K)) x.point
  obtain ⟨φ', ξ, ⟨k⟩, hdim⟩ := hqFib z x.K x.point s φ0 R
  obtain ⟨a, ha, hY⟩ := hasDimensionAt_of_smooth_charts
    (⟨C, πC.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K)))
    (fun z : X0 => letI := (cW z).isClosedImmersion; (cW z).i.normalCone) q hqSm hsurj
    (Or.inl hLFT) x z s φ' R ξ ⟨k⟩ _ hdim
  -- the ambient dimension, read on the smooth base
  obtain ⟨gP, hsm, -⟩ := hground z
  letI : (cW z).P.Over (Spec (CommRingCat.of K)) := ⟨gP⟩
  haveI : Smooth ((cW z).P ↘ Spec (CommRingCat.of K)) := hsm
  obtain ⟨y, φ, hy⟩ := exists_point_fibre_dimension_chart_toTarget chartModel (cW z)
    (s ≫ (cW z).i.normalConeToBase)
  obtain ⟨R', -⟩ := (cW z).smooth.2.2 (Spec (CommRingCat.of x.K)) y
  let d : Limits.CategoricalPullback ((cW z).toTarget.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
      (y.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor :=
    ⟨(show ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ (cW z).P)) from
        ⟨⟨(s ≫ (cW z).i.normalConeToBase) ≫ (cW z).i⟩⟩),
      (show ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ Spec (CommRingCat.of x.K))) from
        ⟨⟨𝟙 _⟩⟩), φ⟩
  have hξ' := R'.objOf_pointOf_iso d
  obtain ⟨a', ha', hab⟩ := dimAt_scheme_of_representable_smooth hB (cW z).toTarget (cW z).smooth
    (⟨x.K, y⟩ : GeometricPoint B.X) ((s ≫ (cW z).i.normalConeToBase) ≫ (cW z).i) φ R'
    (R'.pointOf d) hξ' _ (hy R' (R'.pointOf d) hξ')
  have haa : a = a' := by
    have h1 := normalCone_topologicalKrullDimAt (k := K) (cW z).i
      (s.base (IsLocalRing.closedPoint x.K))
    have h2 : ((a : ℕ∞) : WithBot ℕ∞) = ((a' : ℕ∞) : WithBot ℕ∞) := by
      rw [← ha, ← ha']
      exact h1
    exact_mod_cast h2
  rw [haa, hab] at hY
  exact hY

end HodgeAtoms.Stack

