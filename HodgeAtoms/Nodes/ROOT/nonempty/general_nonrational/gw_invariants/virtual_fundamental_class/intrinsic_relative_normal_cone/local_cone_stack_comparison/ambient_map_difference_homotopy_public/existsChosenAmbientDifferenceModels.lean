module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.exists_smooth_chart_conormal_compatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy_public.IsChosenAmbientDifferenceModels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "RepresentableProof" sm:arg =>
  (show IsRepresentableWith (fun _ _ _ => True) _ from
    ⟨sm.1, sm.2.1, fun T t => by
      obtain ⟨R, _⟩ := sm.2.2 T t
      exact ⟨R, trivial⟩⟩)

set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))




set_option backward.isDefEq.respectTransparency false in
theorem existsChosenAmbientDifferenceModels
    {B : Scheme.{0}} (S : StackOver B) (hS : IsAlgebraicStack S.X)
    (P P' U U' : Over B)
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q₀ q₁ : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Smooth q₀.left] [Smooth q₁.left]
    (overS₀ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₀.left).vcomp p) ≅ p')
    (overS₁ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₁.left).vcomp p) ≅ p')
    (sq₀ : i' ≫ q₀ = h ≫ i) (sq₁ : i' ≫ q₁ = h ≫ i)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    ∃ M, IsChosenAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h q₀ q₁ overS₀ overS₁ sq₀ sq₁ a M := by
  have hr : IsRepresentableWith (fun _ _ _ => True) p := RepresentableProof hp
  have hr' : IsRepresentableWith (fun _ _ _ => True) p' := RepresentableProof hp'
  let RP := ringCatSheaf (SmallRing P.left)
  let RP' := ringCatSheaf (SmallRing P'.left)
  have := derivedSheafLocallySmall.{1} RP
  have := derivedSheafLocallySmall.{1} RP'
  let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
  let locP' : HasDerivedCategory.{1} (SheafOfModules.{1} RP') := DerivedInstance RP'
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
  let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left)
  obtain ⟨Ω, hΩ_flf, ⟨model⟩⟩ := @smoothSchemeCotangentDegreeZero S.X hS P.left p hP hp hr a locP
  obtain ⟨Ω', hΩ'_flf, ⟨model'⟩⟩ := @smoothSchemeCotangentDegreeZero S.X hS P'.left p' hP' hp' hr' a locP'
  obtain ⟨d, chartIso, hcompat⟩ := @existsSmoothChartConormalCompatible S.X hS P.left U.left p hP
    hp hr a locP i.left _ Ω model
  obtain ⟨d', chartIso', hcompat'⟩ := @existsSmoothChartConormalCompatible S.X hS P'.left U'.left p' hP'
    hp' hr' a locP' i'.left _ Ω' model'
  exact ⟨⟨Ω, Ω', chartIso, chartIso', d, d', _, _⟩,
    ⟨hΩ_flf, hΩ'_flf, model, model', hcompat, hcompat', rfl, rfl⟩⟩



end HodgeAtoms.Stack
