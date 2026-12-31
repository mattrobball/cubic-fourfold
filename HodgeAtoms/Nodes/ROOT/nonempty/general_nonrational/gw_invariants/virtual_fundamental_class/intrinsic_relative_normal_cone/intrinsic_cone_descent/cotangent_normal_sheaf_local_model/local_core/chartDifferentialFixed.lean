module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_choose_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal
universe u

attribute [local instance] HasDerivedCategory.standard

theorem chartCotangentModel_fixed_law
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (hp : IsRepresentableWith (fun _ _ _ => True) t)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {loc : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))}
    (j : U ⟶ P) [closed : AlgebraicGeometry.IsClosedImmersion j]
    {V : U.Modules}
    {d : (@Scheme.Hom.conormal _ _ j (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ V}
    (hΩ : ∃ Ω : P.Modules, Scheme.Modules.isFiniteLocallyFree P Ω ∧
      Nonempty (uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((@DerivedCategory.homologyFunctor _ _ _ loc (0 : ℤ)).obj
          ((@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S t hP hS
            (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S)
              (f := t) hP hS a) loc)))))
    (heq : (⟨V, d⟩ : Σ M : U.Modules, (@Scheme.Hom.conormal _ _ j
      (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ M) =
      ⟨(Scheme.Modules.pullback j).obj hΩ.choose,
        (@conormalDifferentialOnSmoothCharts S hS P U t hP hsm hp a loc j closed hΩ.choose
          (Classical.choice hΩ.choose_spec.2)).choose⟩) :
    ∃ d₀ : j.conormal.obj ⟶ (Scheme.Modules.pullback j).obj hΩ.choose,
      @IsSmoothChartConormalDifferential S hS P U t hP a loc j closed hΩ.choose
        (Classical.choice hΩ.choose_spec.2) d₀ ∧
      (⟨V,d⟩ : Σ M : U.Modules, j.conormal.obj ⟶ M) =
        ⟨(Scheme.Modules.pullback j).obj hΩ.choose, d₀⟩ :=
  ⟨_, @isSmoothChartConormalDifferential_choose S hS P U t hP hsm hp a loc j closed hΩ.choose
    (Classical.choice hΩ.choose_spec.2), heq⟩

theorem chartDifferential_fixed
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p)
    (V : c.U.Modules)
    (d : (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶ V)
    (h : IsChartCotangentDifferential hS a c V d) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
    let R := ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
    letI := derivedSheafLocallySmall.{1} R
    letI loc : HasDerivedCategory.{1} (SheafOfModules.{1} R) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))
    let hΩ := @smoothSchemeCotangentDegreeZero S hS c.P c.toTarget hP c.smooth
      (hS.diagonal c.P c.toTarget) a loc
    letI := c.isClosedImmersion
    ∃ d₀ : c.i.conormal.obj ⟶ (Scheme.Modules.pullback c.i).obj hΩ.choose,
      @IsSmoothChartConormalDifferential S hS c.P c.U c.toTarget hP a loc c.i c.isClosedImmersion
        hΩ.choose (Classical.choice hΩ.choose_spec.2) d₀ ∧
      (⟨V,d⟩ : Σ M : c.U.Modules, c.i.conormal.obj ⟶ M) =
        ⟨(Scheme.Modules.pullback c.i).obj hΩ.choose, d₀⟩ :=
  @chartCotangentModel_fixed_law S hS c.P c.U c.toTarget
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)) c.smooth
    (hS.diagonal c.P c.toTarget) a _ c.i c.isClosedImmersion V d _ h.eq_model

end CotangentLocal
end HodgeAtoms.Stack
