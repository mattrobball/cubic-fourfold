module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestPoint
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_incl_injective

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The tautological inclusion of a Deligne-Mumford stack over a field is injective on
the fibre at any test point of its projective bundle. -/
theorem stackTautologicalIncl_app_injective {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (z : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    Function.Injective ((stackTautologicalLineSubbundle Y hY F hF).inclusion.val.app (op z)) := by
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
  let ψ := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF
  let y := stackProjTestPoint Y hY F_et hF_et z
  let E' := projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)
  let s' := stackProjTestSection Y hY F_et hF_et z
  have h1 : Function.Injective
      (((Scheme.Modules.pullback s'.1).map (schemeTautologicalIncl E')).val.app (op ⊤)) :=
    schemeTautologicalIncl_pullback_app_injective E' s'.1
  haveI htoBig_iso : IsIso
      (((Scheme.Modules.pullbackId y.base).inv.app (F.pullback y).obj).val.app (op ⊤)) :=
    ((PresheafOfModules.evaluation _ (op ⊤)).mapIso
      ((SheafOfModules.forget _).mapIso
        ((Scheme.Modules.pullbackId y.base).app (F.pullback y).obj).symm)).isIso_hom
  haveI htoCar_iso : IsIso ((F.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))) :=
    ((PresheafOfModules.evaluation _ (op (Over.mk (𝟙 y)))).mapIso
      (F.pullbackIso y).symm).isIso_hom
  let αtail := (((Scheme.Modules.pullbackComp s'.1 _).app E'.obj) ≪≫
    ((Scheme.Modules.pullbackCongr s'.2).app E'.obj) ≪≫
    ((Scheme.Modules.pullbackId z.base).app E'.obj) ≪≫
    ((Scheme.Modules.isFiniteLocallyFree z.base).ι.mapIso (ψ y)))
  haveI htail_iso : IsIso
      ((Scheme.Modules.pullbackComp s'.1 _).hom.app E'.obj ≫
        (Scheme.Modules.pullbackCongr s'.2).hom.app E'.obj ≫
        (Scheme.Modules.pullbackId z.base).hom.app E'.obj ≫
        (ψ y).hom.hom) := αtail.isIso_hom
  haveI htail_app_iso : IsIso
      (((Scheme.Modules.pullbackComp s'.1 _).hom.app E'.obj ≫
        (Scheme.Modules.pullbackCongr s'.2).hom.app E'.obj ≫
        (Scheme.Modules.pullbackId z.base).hom.app E'.obj ≫
        (ψ y).hom.hom).val.app (op ⊤)) :=
    ((PresheafOfModules.evaluation _ (op ⊤)).mapIso
      ((SheafOfModules.forget _).mapIso αtail)).isIso_hom
  haveI hpre_app_iso : IsIso
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s'.1
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E'))))).val.app (op ⊤)) :=
    ((PresheafOfModules.evaluation _ (op ⊤)).mapIso
      ((SheafOfModules.forget _).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s'.1
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E'))))))).isIso_hom
  have hcomp_inj : Function.Injective
      ((tautologicalInclAtPoint Y hY F hF z).val.app (op ⊤)) := by
    have hdecomp : (tautologicalInclAtPoint Y hY F hF z).val.app (op ⊤) =
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s'.1
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E'))))).val.app (op ⊤) ≫
        ((Scheme.Modules.pullback s'.1).map (schemeTautologicalIncl E')).val.app (op ⊤) ≫
        ((Scheme.Modules.pullbackComp s'.1 _).hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr s'.2).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId z.base).hom.app E'.obj ≫
          (ψ y).hom.hom).val.app (op ⊤) := by
      simp only [tautologicalInclAtPoint, Category.assoc]
      rfl
    rw [hdecomp]
    exact (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullbackComp s'.1 _).hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr s'.2).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId z.base).hom.app E'.obj ≫
          (ψ y).hom.hom).val.app (op ⊤))).1.comp
      (h1.comp (ConcreteCategory.bijective_of_isIso
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s'.1
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E'))))).val.app (op ⊤))).1)
  refine (ConcreteCategory.bijective_of_isIso
    ((F.pullbackIso y).inv.app (op (Over.mk (𝟙 y))))).1.comp ?_
  refine (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackId y.base).inv.app (F.pullback y).obj).val.app
      (op ⊤))).1.comp ?_
  exact hcomp_inj

end HodgeAtoms.Stack
