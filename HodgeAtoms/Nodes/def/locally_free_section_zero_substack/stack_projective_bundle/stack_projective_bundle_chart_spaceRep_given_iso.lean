module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_cartesian_map_of_iso.api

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

/-- Given a representation of the base change along `x` by the scheme projective bundle
of the dual native test module at the Yoneda test object of `x`, and an isomorphism from
that module to the dual native test module of `x`, the same base change is represented
by the scheme projective bundle of the latter module. -/
@[blueprint "stack_projective_bundle_chart_spaceRep_given_iso"]
theorem stack_projective_bundle_chart_spaceRep_given_iso {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let M := (projectiveBundleTestModule hY F hF x).dual
    let D : SheafOfModules T.ringCatSheaf := M.obj
    haveI : D.IsLocallyFree := M.property.1
    letI : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    (R₀ : SpaceRep (stackProjectiveBundleProj Y hY F hF).left x) →
    (e₀ : R₀.space ≅ yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) →
    (R₀.toBase = e₀.hom ≫ yoneda.map (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ) →
    ((projectiveBundleTestDual hY F hF tObj).obj ≅ M.obj) →
    ∃ (R : SpaceRep (stackProjectiveBundleProj Y hY F hF).left x) (e : R.space ≅ yoneda.obj M.obj.projectiveBundle),
      R.toBase = e.hom ≫ yoneda.map M.obj.projectiveBundleπ := by
  intro M D X E xObj tObj R₀ e₀ h₀ hIso
  haveI : D.IsLocallyFree := M.property.1
  haveI : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  haveI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
    projectiveBundleTestDual_quasiCoherent hY F hF tObj
  have key : ∃ k : (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle ≅ M.obj.projectiveBundle,
      k.hom ≫ M.obj.projectiveBundleπ =
        (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ := by
    let eB : (Scheme.Modules.pullback (𝟙 T)).obj M.obj ≅
        (projectiveBundleTestDual hY F hF tObj).obj :=
      { hom := (Scheme.Modules.pullbackId T).hom.app M.obj ≫ hIso.inv
        inv := hIso.hom ≫ (Scheme.Modules.pullbackId T).inv.app M.obj
        hom_inv_id := by simp [Category.assoc]
        inv_hom_id := by simp [Category.assoc] }
    obtain ⟨k, ⟨hkCart, -⟩, -⟩ :=
      projectiveBundleMapOfIso_existsUnique (𝟙 T) M.obj (projectiveBundleTestDual hY F hF tObj).obj eB
    haveI : IsIso k := hkCart.isIso_fst_of_isIso
    exact ⟨asIso k, by rw [asIso_hom, hkCart.w]; simp⟩
  obtain ⟨k, hk⟩ := key
  refine ⟨R₀, e₀ ≪≫ yoneda.mapIso k, ?_⟩
  have hmap : yoneda.map k.hom ≫ yoneda.map M.obj.projectiveBundleπ =
      yoneda.map (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ := by
    rw [← CategoryTheory.Functor.map_comp, hk]
  have hhom : (e₀ ≪≫ yoneda.mapIso k).hom =
      e₀.hom ≫ yoneda.map k.hom := by simp
  rw [hhom, CategoryTheory.Category.assoc, hmap, ← h₀]

end HodgeAtoms.Stack
