module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasDerivedRestriction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismTheta

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A modification of a smooth map acts on the restriction of a lisse-étale
module by the chart arrow with identity underlying map and that modification. -/
@[blueprint "smooth_restriction_automorphism"]
theorem smoothRestrictionAutomorphism_exists {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hX : IsDeligneMumford X) (τ : p ≅ p) :
    let restriction := smoothAtlasModuleRestriction p hp hX
    let F := restriction.choose
    let chartData := restriction.choose_spec.2.2.2
    let c := chartData.choose
    let hobj := chartData.choose_spec.choose_spec.choose
    ∃ θ : F ≅ F, ∀ E (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor @Etale),
      let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth :=
        ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
      let β : W ⟶ W :=
        ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
          (show EtaleSiteHom W W from 𝟙 W).iso⟩
      let f : c.obj U ⟶ c.obj U :=
        eqToHom (hobj U) ≫ β ≫ eqToHom (hobj U).symm
      HEq (⇑((θ.hom.app E).val.app (op U))) (⇑(E.val.map f.op)) := by
  intro restriction F chartData c hobj
  let hmap := chartData.choose_spec.choose_spec.choose_spec.1
  let hrest := chartData.choose_spec.choose_spec.choose_spec.2
  let η := hrest.choose
  have hF := hrest.choose_spec.2.1
  letI : c.IsContinuous (etaleTopology X.toSchPseudofunctor)
      (chartEtaleTopology Z.toSchPseudofunctor @Smooth) := chartData.choose_spec.choose
  have hscope : ∃ θ : SheafOfModules.pushforward.{u + 1}
        ((structureSheafComparison X).hom ≫ η) ≅
        SheafOfModules.pushforward.{u + 1} ((structureSheafComparison X).hom ≫ η),
      ∀ E (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor @Etale),
      let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth :=
        ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
      let β : W ⟶ W :=
        ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
          (show EtaleSiteHom W W from 𝟙 W).iso⟩
      let f : c.obj U ⟶ c.obj U :=
        eqToHom (hobj U) ≫ β ≫ eqToHom (hobj U).symm
      HEq (⇑((θ.hom.app E).val.app (op U))) (⇑(E.val.map f.op)) :=
    ⟨thetaIso hp τ c hobj hmap ((structureSheafComparison X).hom ≫ η),
      fun E U => thetaNatTrans_heq hp τ c hobj hmap ((structureSheafComparison X).hom ≫ η) E U⟩
  have key : ∀ (G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤
        DifferentialStackModules X),
      G = SheafOfModules.pushforward.{u + 1} ((structureSheafComparison X).hom ≫ η) →
      ∃ θ : G ≅ G, ∀ E (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor @Etale),
      let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth :=
        ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩
      let β : W ⟶ W :=
        ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v τ ≪≫
          (show EtaleSiteHom W W from 𝟙 W).iso⟩
      let f : c.obj U ⟶ c.obj U :=
        eqToHom (hobj U) ≫ β ≫ eqToHom (hobj U).symm
      HEq (⇑((θ.hom.app E).val.app (op U))) (⇑(E.val.map f.op)) := by
    intro G hG
    rw [hG]
    exact hscope
  exact key F hF

/-- The induced automorphism of derived smooth restriction is obtained by
localizing the natural automorphism of exact restriction on modules. -/
@[blueprint "smooth_derived_restriction_automorphism"]
def smoothDerivedRestrictionAutomorphism {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hX : IsDeligneMumford X) (τ : p ≅ p)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)] :
    smoothAtlasDerivedRestriction p hp hX ≅ smoothAtlasDerivedRestriction p hp hX := by
  let R := chartStructureSheaf Z.toSchPseudofunctor @Smooth
  letI := HasDerivedCategory.standard (SheafOfModules.{u + 1} R)
  let h := smoothAtlasModuleRestriction p hp hX
  let F := h.choose
  letI : F.Additive := h.choose_spec.1
  letI : Limits.PreservesFiniteLimits F := h.choose_spec.2.1
  letI : Limits.PreservesFiniteColimits F := h.choose_spec.2.2.1
  let θ : F ≅ F := (smoothRestrictionAutomorphism_exists hp hX τ).choose
  let c := ComplexShape.up ℤ
  change F.mapDerivedCategory ≅ F.mapDerivedCategory
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} R) c) _ _ _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex θ c) DerivedCategory.Q)

end HodgeAtoms.Stack
