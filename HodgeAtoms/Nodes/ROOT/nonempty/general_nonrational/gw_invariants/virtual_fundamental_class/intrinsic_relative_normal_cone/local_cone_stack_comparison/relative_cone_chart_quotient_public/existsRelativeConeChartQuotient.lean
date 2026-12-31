module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.IsRelativeConeChartQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.quotient_factorization_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent.api
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.Algebra.Category.Grp.IsSheafFor

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack


namespace RelativeConeChartQuotientPresentation

variable {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {c : RelativeConeEmbeddingChart p} (P : RelativeConeChartQuotientPresentation c)







end RelativeConeChartQuotientPresentation

/-- The cotangent descent data on a relative embedding chart supplies the
presentation used to define its relative cone chart quotient. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient.0.HodgeAtoms.Stack.existsRelativeConeChartQuotientPresentation"]
private theorem existsRelativeConeChartQuotientPresentation :
    ∀ {S X : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {p : StackInGroupoids.Hom X S} (c : RelativeConeEmbeddingChart p)
    (a : SmoothAtlas S.toSchPseudofunctor),
    ∃ P : RelativeConeChartQuotientPresentation c,
      P.algebraicBase = hS ∧ P.smoothAtlas = a := by
  intro S X hS p c a
  let _ := c.isClosedImmersion
  have sheaf (F : QuasicoherentSheaf c.U) :
      Presheaf.IsSheaf (Scheme.fppfTopology.over c.U)
        ((linearFunctionalsPresheaf c.U).obj (op F)) := by
    let L := (linearFunctionalsPresheaf c.U).obj (op F)
    have : (L ⋙ forget AddCommGrpCat).IsRepresentable :=
      (relativeSpecSymmetricAlgebraRepresentableBy F).isRepresentable
    have hL : Presieve.IsSheaf (Scheme.fppfTopology.over c.U) (L ⋙ forget AddCommGrpCat) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    intro E T R hR
    exact (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff (R : Presieve T) L).mp (hL R hR) (op E)
  -- The model equality determines both the pulled-back module and its differential.
  refine ⟨⟨hS, a, ⟨_, ?_⟩, (Scheme.Hom.conormal c.i).property, _, ⟨rfl⟩,
    sheaf _, sheaf _⟩, rfl, rfl⟩
  let R := ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
  let _ := derivedSheafLocallySmall.{1} R
  let loc : HasDerivedCategory.{1} (SheafOfModules.{1} R) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))
  have hΩ := @smoothSchemeCotangentDegreeZero S hS c.P c.toTarget
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)) c.smooth
    (hS.diagonal c.P c.toTarget) a loc
  let E : FiniteLocallyFreeSheaf c.P := ⟨_, hΩ.choose_spec.1⟩
  have hE := ((FiniteLocallyFreeSheaf.pullback c.i).obj E).property
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hE
  exact Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hE

set_option linter.style.haveILetI false in
/-- Every presentation's normal-cone quotient is a stack on the fppf site of
its chart. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient.0.HodgeAtoms.Stack.relativeConeChartQuotientPresentation_quotient_isStack"]
private theorem relativeConeChartQuotientPresentation_quotient_isStack
    {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {c : RelativeConeEmbeddingChart p}
    (P : RelativeConeChartQuotientPresentation c) :
    P.quotient.IsStack (Scheme.fppfTopology.over c.U) := by
  obtain ⟨H, j, hmono, heq⟩ := RelativeConeChartQuotientPresentation.quotient_conePoint P
  letI := hmono
  rw [heq]
  apply quotientFactorization_isStack

/-- The geometric quotient on one relative embedding chart, constructed using the degree-one
normal-cone embedding and the dual of the relative conormal differential. -/
@[blueprint "relative_cone_chart_quotient"]
theorem existsRelativeConeChartQuotient :
    ∀ {S X : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {p : StackInGroupoids.Hom X S} (c : RelativeConeEmbeddingChart p)
    (a : SmoothAtlas S.toSchPseudofunctor),
    ∃ Q, IsRelativeConeChartQuotient hS c a Q := by
  intro S X hS p c a
  obtain ⟨P, hBase, hAtlas⟩ := existsRelativeConeChartQuotientPresentation hS c a
  refine ⟨P.quotient, ?_⟩
  exact ⟨⟨P, hBase, hAtlas, rfl⟩,
    relativeConeChartQuotientPresentation_quotient_isStack P⟩




end HodgeAtoms.Stack
