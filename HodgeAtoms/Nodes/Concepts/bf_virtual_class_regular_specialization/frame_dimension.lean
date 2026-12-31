module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.chart_fibre_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
public section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Read the dimension directly on the chosen cotangent model. -/
theorem regularSpecialization_frameDimension
    {k : Type} [Field k] {B : StackOver (Spec (.of k))} {b : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B b)
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    (c : RelativeConeEmbeddingChart p) [AlgebraicGeometry.IsClosedImmersion c.i]
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    (V : FiniteLocallyFreeSheaf c.U) (d : c.i.conormal.obj ⟶ V.obj)
    (hd : IsChartCotangentDifferential hB.1 a c V.obj d)
    {K : Type} [Field K] [IsAlgClosed K] (u : Spec (CommRingCat.of K) ⟶ c.U) :
    ∃ n : ℕ, TauCeti.topologicalKrullDimAt c.P (c.i (u (IsLocalRing.closedPoint K))) =
      ((n : ℕ∞) : WithBot ℕ∞) ∧ (n : ℤ) - V.rank (u (IsLocalRing.closedPoint K)) = b := by
  have hS := hB.1
  have hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  have hp : IsRepresentableWith (fun _ _ _ => True) c.toTarget := hS.diagonal c.P c.toTarget
  let R := ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
  let := derivedSheafLocallySmall.{1} R
  let loc : HasDerivedCategory.{1} (SheafOfModules.{1} R) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))
  have hΩ := @smoothSchemeCotangentDegreeZero B.X hS c.P c.toTarget hP c.smooth hp a loc
  have hV : V.obj = (Scheme.Modules.pullback c.i).obj hΩ.choose := by
    have h := hd
    exact congrArg Sigma.fst h.eq_model
  obtain ⟨y, φ, h⟩ := exists_point_fibre_dimension_of_cotangent_model hS c.toTarget hP c.smooth hp
    a hΩ.choose hΩ.choose_spec.1 hΩ.choose_spec.2 (u ≫ c.i)
  have hrank : V.rank (u (IsLocalRing.closedPoint K)) =
      FiniteLocallyFreeSheaf.rank (⟨hΩ.choose, hΩ.choose_spec.1⟩ : FiniteLocallyFreeSheaf c.P)
        ((u ≫ c.i) (IsLocalRing.closedPoint K)) := by
    change _ = FiniteLocallyFreeSheaf.rank _ (c.i (u (IsLocalRing.closedPoint K)))
    conv_rhs => rw [← FiniteLocallyFreeSheaf.rank_pullback_apply]
    exact congrFun (congrArg DFunLike.coe (FiniteLocallyFreeSheaf.rank_eq_of_iso
      (eqToIso (hV.trans (FiniteLocallyFreeSheaf.pullback_obj_obj c.i
        (⟨hΩ.choose, hΩ.choose_spec.1⟩ : FiniteLocallyFreeSheaf c.P)).symm)))) _
  rw [hrank]
  obtain ⟨R', -⟩ := c.smooth.2.2 (Spec (CommRingCat.of K)) y
  let d : Limits.CategoricalPullback (c.toTarget.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor :=
    ⟨(show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.P)) from
        ⟨⟨u ≫ c.i⟩⟩),
      (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
        ⟨⟨𝟙 _⟩⟩), φ⟩
  have hξ' := R'.objOf_pointOf_iso d
  obtain ⟨a', ha', hab⟩ := dimAt_scheme_of_representable_smooth hB c.toTarget c.smooth
    (⟨K, y⟩ : GeometricPoint B.X) (u ≫ c.i) φ R'
    (R'.pointOf d) hξ' _ (h R' (R'.pointOf d) hξ')
  exact ⟨a', ha', hab⟩

end HodgeAtoms.Stack
