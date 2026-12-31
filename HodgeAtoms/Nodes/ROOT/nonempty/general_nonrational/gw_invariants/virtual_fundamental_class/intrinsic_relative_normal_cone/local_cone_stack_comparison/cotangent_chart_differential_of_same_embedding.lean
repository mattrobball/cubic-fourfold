module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Being the chosen cotangent model of a chart is a condition on its embedding data only. -/
private theorem exists_embeddingModel {S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor) :
    ∃ M : ∀ (P U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack P) S)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) t) (i : U ⟶ P)
        (closed : IsClosedImmersion i) (V : U.Modules)
        (_ : (@Scheme.Hom.conormal _ _ i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ V), Prop,
      ∀ {X : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
        (c : RelativeConeEmbeddingChart p) (V : c.U.Modules)
        (d : (@Scheme.Hom.conormal _ _ c.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶ V),
        IsChartCotangentDifferential hS a c V d ↔
          M c.P c.U c.toTarget c.smooth c.i c.isClosedImmersion V d := by
  refine ⟨fun P U t smooth i closed V d =>
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    have hp : IsRepresentableWith (fun _ _ _ => True) t := hS.diagonal P t
    let R := ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
    letI := derivedSheafLocallySmall.{u + 1} R
    letI loc : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} R) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} R)))
    have hΩ := @smoothSchemeCotangentDegreeZero S hS P t hP smooth hp a loc
    let Ω := hΩ.choose
    have model := Classical.choice hΩ.choose_spec.2
    have hd := @conormalDifferentialOnSmoothCharts S hS P U t hP smooth
      hp a loc i closed Ω model
    have differential := hd.choose
    (⟨V, d⟩ : Σ M : U.Modules, (@Scheme.Hom.conormal _ _ i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ M) =
      ⟨(Scheme.Modules.pullback i).obj Ω, differential⟩, ?_⟩
  intro X p c V d
  exact ⟨fun h => h.eq_model, fun h => ⟨h⟩⟩

/-- The chosen cotangent model of an embedding chart depends only on its embedding into the
smooth ambient scheme over the target, not on the source stack or the map to it. -/
@[blueprint "cotangent_chart_differential_of_same_embedding"]
theorem isChartCotangentDifferential_of_same_embedding {X X' S : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X S} {p' : StackInGroupoids.Hom X' S}
    {hS : IsAlgebraicStack S} {a : SmoothAtlas S.toSchPseudofunctor}
    {U P : Scheme.{u}}
    {toSource : StackInGroupoids.Hom (schemeStack U) X}
    {etale : IsRepresentableWith (HoldsViaSome @Etale) toSource}
    {toSource' : StackInGroupoids.Hom (schemeStack U) X'}
    {etale' : IsRepresentableWith (HoldsViaSome @Etale) toSource'}
    {toTarget : StackInGroupoids.Hom (schemeStack P) S}
    {smooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget}
    {i : U ⟶ P} {closed : IsClosedImmersion i}
    {over : _} {over' : _}
    {V : U.Modules}
    {d : (@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ V}
    (h : IsChartCotangentDifferential hS a
      (⟨U, toSource, etale, P, toTarget, smooth, i, closed, over⟩ :
        RelativeConeEmbeddingChart p) V d) :
    IsChartCotangentDifferential hS a
      (⟨U, toSource', etale', P, toTarget, smooth, i, closed, over'⟩ :
        RelativeConeEmbeddingChart p') V d := by
  obtain ⟨M, hM⟩ := exists_embeddingModel hS a
  have h₁ := (hM (⟨U, toSource, etale, P, toTarget, smooth, i, closed, over⟩ :
    RelativeConeEmbeddingChart p) V d).mp h
  exact (hM (⟨U, toSource', etale', P, toTarget, smooth, i, closed, over'⟩ :
    RelativeConeEmbeddingChart p') V d).mpr h₁

end HodgeAtoms.Stack
