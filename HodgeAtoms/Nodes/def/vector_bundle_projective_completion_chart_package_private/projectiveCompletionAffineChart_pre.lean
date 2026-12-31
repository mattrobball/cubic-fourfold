module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitQuotient
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundle_section_eq_of_quotient
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeSection_eq
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeTautologicalIncl_pullback_dual
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorInternalHom
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeDegreeOneQuotient_universalQuotient
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_2
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_rank_one_isIso
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotOf_transport_eHom
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotOf_transport_helper

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionAffineChart_aux1
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs.api
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)

/-- Pre-assembly for `projectiveCompletionAffineChart_exists_eHom`: the normalized quotient
(`pullbackId.inv` composed with `projectiveCompletionGraphQuotOf ... eHom`, built from the
graph inclusion of `eHom` by dualizing) is epi, and is split by the exhibited dual-projection
morphism, whose composite with the normalized quotient is the identity on the dual of the
trivial object; the composite of `s` with the comparison to relative Proj, followed by the
relative-Proj projection, is the identity on the base; and the section induced by the dual
quotient equals the relative-Proj section of the normalized quotient (with the exhibited epi
proof), followed by the inverse comparison, all for the data spelled out in the statement. -/
theorem projectiveCompletionAffineChart_pre_aux
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
      (InvertibleSheaf.trivial x.base) ⟶ E.pullback x) :
    ∃ hq : Epi ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)),
    (((FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback x ⊞ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)) ⟶ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x).hom.op).hom) ≫ ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)) = 𝟙 ((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj)) ∧
    ((s.1 ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)))).hom) ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection x.base (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj = 𝟙 x.base) ∧
    (projectiveCompletionSectionOfQuot X hX E hE x eHom (projectiveCompletionGraphQuotOf_epi X hX E hE x eHom) = @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient _ _ (⟨((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj), by
      have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).obj =
          ((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj) := by
        simp only [dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]
        rfl
      rw [← hobj]
      exact (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).property⟩) ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)) hq ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)))).inv) := by
  classical
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let Fₑ := stackFiniteLocallyFree_toEtale F
  let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let M := projectiveBundleTestModule hX Fₑ hFₑ (projectiveBundlePoint x)
  let D := dualQuasicoherent M
  let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let testToF := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
  let y := projectiveCompletionPointOfSection X hX E hE x s
  let a := projectiveCompletionCoordAAtPoint X hX E hE y
  let graphIncl : O ⟶ F.pullback x := biprod.lift eHom (𝟙 O)
  let g : O ⟶ M := graphIncl ≫ testToF.inv
  let q := projectiveCompletionGraphQuotOf X hX E hE x eHom
  let ODual := dualQuasicoherent O
  let L : InvertibleSheaf x.base := ⟨ODual.obj, by
    have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).obj = ODual.obj := by
      simp only [ODual, dualQuasicoherent, InvertibleSheaf.dual_obj,
        SheafOfModules.dual]
      rfl
    rw [← hobj]
    exact (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).property⟩
  let eL : L.obj ≅ 𝟙_ x.base.Modules :=
    SheafOfModules.dualIso (R := x.base.sheaf)
        (InvertibleSheaf.trivialObjIsoUnit x.base) ≪≫
      TauCeti.ihomUnitIso (𝟙_ x.base.Modules) (𝟙_ x.base.Modules)
  let q₀ : D.obj ⟶ L.obj := (Scheme.Modules.pullbackId x.base).inv.app D.obj ≫ q
  let p : L.obj ⟶ D.obj :=
    (FiniteLocallyFreeSheaf.dualFunctor.map
      (biprod.snd : E.pullback x ⊞ O ⟶ O).op).hom ≫
    (FiniteLocallyFreeSheaf.dualFunctor.map testToF.hom.op).hom
  have hqdef : q = (Scheme.Modules.pullbackId x.base).hom.app D.obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map testToF.inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom :=
      projectiveCompletionGraphQuotOf_eq X hX E hE x eHom
  have hq₀ : q₀ =
      (FiniteLocallyFreeSheaf.dualFunctor.map testToF.inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom := by
    show (Scheme.Modules.pullbackId x.base).inv.app D.obj ≫ q = _
    rw [hqdef]
    exact Iso.inv_hom_id_app_assoc _ _ _
  have hpq : p ≫ q₀ = 𝟙 L.obj := by
    have step1 := projectiveCompletionDualMap_hom_inv_hom testToF
    have step2 := projectiveCompletionDualMap_snd_lift_id eHom
    have hassoc : p ≫ q₀ =
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback x ⊞ O ⟶ O).op).hom ≫
          ((FiniteLocallyFreeSheaf.dualFunctor.map testToF.hom.op).hom ≫
            ((FiniteLocallyFreeSheaf.dualFunctor.map testToF.inv.op).hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.lift eHom (𝟙 O)).op).hom)) := by
      rw [hq₀]
      dsimp only [p]
      exact Category.assoc _ _ _
    have hmid : (FiniteLocallyFreeSheaf.dualFunctor.map testToF.hom.op).hom ≫
        ((FiniteLocallyFreeSheaf.dualFunctor.map testToF.inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.lift eHom (𝟙 O)).op).hom) =
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.lift eHom (𝟙 O)).op).hom :=
      ((reassoc_of% step1) _).trans (Category.id_comp _)
    exact hassoc.trans ((congrArg (fun k =>
      (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback x ⊞ O ⟶ O).op).hom ≫ k)
      hmid).trans step2)
  let q₀Split : SplitEpi q₀ := ⟨p, hpq⟩
  letI : Epi q₀ := q₀Split.epi
  let sScheme := s.1
  let eD := projectiveBundleIsoRelativeProj D
  let sTau := sScheme ≫ eD.hom
  have hsTau : sTau ≫
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection
        x.base D.obj = 𝟙 x.base := by
    have h1 : sTau ≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection
          x.base D.obj = sScheme ≫ Scheme.Modules.projectiveBundleπ D.obj := by
      show (sScheme ≫ (projectiveBundleIsoRelativeProj D).hom) ≫
          ((gradedSymmetricAlgebra x.base).obj D).obj.relativeProjToBase =
        sScheme ≫ Scheme.Modules.projectiveBundleπ D.obj
      erw [Category.assoc, projectiveBundleIsoRelativeProj_toBase]
    exact h1.trans s.2
  have hGraph : projectiveCompletionSectionOfQuot X hX E hE x eHom
      (projectiveCompletionGraphQuotOf_epi X hX E hE x eHom) =
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient
          L q₀ ≫ eD.inv := by
    rw [projectiveCompletionSectionOfQuot_eq]
    exact projectiveCompletionGraphSection_schemeSection_eq M q
      (projectiveCompletionGraphQuotOf_epi X hX E hE x eHom)
  exact ⟨(⟨p, hpq⟩ : SplitEpi q₀).epi, hpq, hsTau, hGraph⟩


end ProjectiveCompletionData

end HodgeAtoms.Stack
