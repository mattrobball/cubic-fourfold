module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_module_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_concrete_rep
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_naturality
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_spaceRep_given_iso
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The base change of the stack projective bundle to a scheme is the scheme projective
bundle of the dual native test module, with its structure projection. -/
@[blueprint "stack_projective_bundle_chart_representation"]
theorem stackProjectiveBundle_chart {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let M := (projectiveBundleTestModule hY F hF x).dual
    let D : SheafOfModules T.ringCatSheaf := M.obj
    haveI : D.IsLocallyFree := M.property.1
    letI : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
    ∃ (R : SpaceRep (stackProjectiveBundleProj Y hY F hF).left x) (e : R.space ≅ yoneda.obj M.obj.projectiveBundle),
      R.toBase = e.hom ≫ yoneda.map M.obj.projectiveBundleπ := by
  obtain ⟨hIso⟩ := stack_projective_bundle_chart_module_iso Y hY F hF x
  obtain ⟨hAlg, equiv, hEquiv, hFormula⟩ :=
    stack_projective_bundle_chart_concrete_rep Y hY F hF x
  obtain ⟨nat, _hNatId, _hNatComp, hProj⟩ :=
    stack_projective_bundle_chart_yoneda_naturality Y hY F hF x equiv hEquiv hFormula
  let X := Y.X.toSchPseudofunctor
  let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
  let xObj := E.functor.obj x
  let tObj : X.CoGrothendieck := ⟨T, xObj⟩
  letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
    projectiveBundleTestDual_quasiCoherent hY F hF tObj
  let R₀ := ({ space := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle
               isAlgebraicSpace := hAlg
               equiv := equiv
               isEquivalence := hEquiv
               naturality := nat } :
              SpaceRep (stackProjectiveBundleProj Y hY F hF).left x)
  have hBase : R₀.toBase =
      yoneda.map (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ := by
    ext b p
    exact hProj b (ULift.up (Discrete.mk p))
  exact stack_projective_bundle_chart_spaceRep_given_iso Y hY F hF x R₀ (Iso.refl _) hBase hIso

end HodgeAtoms.Stack
