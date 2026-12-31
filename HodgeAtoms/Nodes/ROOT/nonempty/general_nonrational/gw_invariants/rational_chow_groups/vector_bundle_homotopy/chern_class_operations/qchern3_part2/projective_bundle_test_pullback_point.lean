module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A comparison of the two native modules on a test scheme induces the
canonical isomorphism of the test projective schemes, over the test scheme. -/
@[blueprint "projective_bundle_test_pullback_point"]
def projectiveBundleTestPullbackPoint
    {Y X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    {r : ℕ} (hG : EtaleModuleHasRank G r) (hF : EtaleModuleHasRank F r)
    (y : Y.toSchPseudofunctor.CoGrothendieck)
    (θ : projectiveBundleTestModule hY G hG (projectiveBundlePoint y) ≅
      projectiveBundleTestModule hX F hF
        (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map p).obj y))) :
    let x := (Pseudofunctor.CoGrothendieck.map p).obj y
    { e : (projectiveBundleTestFun hY G hG).obj y ≅ (projectiveBundleTestFun hX F hF).obj x //
      e.hom ≫ (projectiveBundleTestπ hX F hF).app x = (projectiveBundleTestπ hY G hG).app y } := by
  intro x
  let D := (projectiveBundleTestDual hX F hF x).obj
  let D' := (projectiveBundleTestDual hY G hG y).obj
  let v : D ≅ D' :=
    (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)
  let e : (Scheme.Modules.pullback (𝟙 y.base)).obj D ≅ D' :=
    (Scheme.Modules.pullbackId y.base).app D ≪≫ v
  let hD : D.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hX F hF x
  let hD' : D'.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hY G hG y
  let k := @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base) D D'
    hD hD' e.hom (IsIso.epi_of_iso e.hom)
  have hpb : IsPullback k D'.projectiveBundleπ D.projectiveBundleπ (𝟙 y.base) :=
    @projectiveBundleMap_ofIso_isPullback y.base y.base (𝟙 y.base) D D' hD hD' e
  let hId : IsIso (𝟙 y.base) := ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  have hk : IsIso k := hpb.isIso_fst_of_isIso (inst := hId)
  refine ⟨@asIso _ _ _ _ k hk, ?_⟩
  change k ≫ D.projectiveBundleπ = D'.projectiveBundleπ
  exact hpb.w.trans (Category.comp_id _)

/-- The underlying scheme map of `projectiveBundleTestPullbackPoint` is the
projective-bundle map of the dualized comparison isomorphism. -/
theorem projectiveBundleTestPullbackPoint_val_hom
    {Y X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    {r : ℕ} (hG : EtaleModuleHasRank G r) (hF : EtaleModuleHasRank F r)
    (y : Y.toSchPseudofunctor.CoGrothendieck)
    (θ : projectiveBundleTestModule hY G hG (projectiveBundlePoint y) ≅
      projectiveBundleTestModule hX F hF
        (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map p).obj y))) :
    (projectiveBundleTestPullbackPoint p hY hX G F hG hF y θ).val.hom =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
        (projectiveBundleTestDual hX F hF
          ((Pseudofunctor.CoGrothendieck.map p).obj y)).obj
        (projectiveBundleTestDual hY G hG y).obj
        (projectiveBundleTestDual_quasiCoherent hX F hF _)
        (projectiveBundleTestDual_quasiCoherent hY G hG y)
        (((Scheme.Modules.pullbackId y.base).app _ ≪≫
          (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom)
        (IsIso.epi_of_iso
          (((Scheme.Modules.pullbackId y.base).app _ ≪≫
            (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom)) := by
  rfl

end HodgeAtoms.Stack
