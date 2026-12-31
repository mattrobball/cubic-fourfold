module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDifferentialFixed
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal
set_option cleanup.letToHave false in
/-- A differential identified with the chosen chart differential is normalized
on the canonical pullback, without transporting any other chart data. -/
theorem chartDifferential_canonical
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p)
    {V : QuasicoherentSheaf c.U}
    (d : @Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion) ⟶ V)
    (h : IsChartCotangentDifferential hS a c V.obj d.hom) :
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
    ∀ (hG : ((Scheme.Modules.pullback c.i).obj hΩ.choose).IsQuasicoherent)
      (d₀ : c.i.conormal ⟶ (⟨_, hG⟩ : QuasicoherentSheaf c.U)),
    V = ⟨_, hG⟩ → HEq d₀ d →
    @IsSmoothChartConormalDifferential S hS c.P c.U c.toTarget hP a loc c.i c.isClosedImmersion
      hΩ.choose hΩ.choose_spec.2.some d₀.hom := by
  refine fun hG d₀ hv he => ?_
  subst V
  have hdd := eq_of_heq he
  subst d
  obtain ⟨δ, hδ, hpair⟩ := chartDifferential_fixed hS a c _ d₀.hom h
  have heq : d₀.hom = δ := eq_of_heq (Sigma.mk.inj hpair).2
  rw [heq]
  exact hδ

end CotangentLocal
end HodgeAtoms.Stack
