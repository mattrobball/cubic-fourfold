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

/-- The pulled-back tautological inclusion, followed by the norm identification, is the
graph inclusion transported along the first-coordinate identification, for a section in the
affine chart whose tautological inclusion factors through the graph inclusion. -/
theorem projectiveCompletionAffineChart_hw_aux
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
      (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (hinc : tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)
        (projectiveCompletionPointOfSection X hX E hE x s) =
      projectiveCompletionCoordAAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x s) ≫
        (biprod.lift eHom (𝟙 _)).hom) :
    let M := projectiveBundleTestModule hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)
    let g : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ M :=
      biprod.lift eHom (𝟙 _) ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX
          (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE)
          x).inv
    let w : (Scheme.Modules.pullback s.1).obj
          (schemeTautologicalLine (dualQuasicoherent M)).obj ≅
        ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
          (InvertibleSheaf.trivial x.base)).obj :=
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s.1
          ((InvertibleSheaf.toFiniteLocallyFree
              (Scheme.Modules.projectiveBundle (dualQuasicoherent M).obj)).obj
            (schemeTautologicalLine (dualQuasicoherent M))))).symm ≪≫
        @asIso _ _ _ _ (projectiveCompletionCoordAAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x s)) hs
    let norm :=
      (Scheme.Modules.pullbackComp s.1
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent M).obj)).hom.app M.obj ≫
      (Scheme.Modules.pullbackCongr s.2).hom.app M.obj ≫
      (Scheme.Modules.pullbackId x.base).hom.app M.obj
    (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl M) ≫ norm =
      w.hom ≫ g.hom := by
  intro M g w norm
  classical
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let Fₑ := stackFiniteLocallyFree_toEtale F
  let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let testToF := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
  let y := projectiveCompletionPointOfSection X hX E hE x s
  let a := projectiveCompletionCoordAAtPoint X hX E hE y
  let graphIncl : O ⟶ F.pullback x := biprod.lift eHom (𝟙 O)
  let sScheme := s.1
  let h_eq : ((projectiveCompletionTaut X hX E hE).line.pullback y).obj =
      (Scheme.Modules.pullback sScheme).obj
        (schemeTautologicalLine (dualQuasicoherent M)).obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj sScheme
      ((InvertibleSheaf.toFiniteLocallyFree
          (Scheme.Modules.projectiveBundle (dualQuasicoherent M).obj)).obj
        (schemeTautologicalLine (dualQuasicoherent M)))
  have hw : (Scheme.Modules.pullback sScheme).map (schemeTautologicalIncl M) ≫ norm =
      w.hom ≫ g.hom := by
    have key : eqToHom h_eq ≫ (Scheme.Modules.pullback sScheme).map
        (schemeTautologicalIncl M) ≫ norm ≫ testToF.hom.hom =
        a ≫ graphIncl.hom := hinc
    have hw' : w.hom = eqToHom h_eq.symm ≫ a := rfl
    have hg : g.hom ≫ testToF.hom.hom = graphIncl.hom := by
      show (graphIncl ≫ testToF.inv).hom ≫ testToF.hom.hom = graphIncl.hom
      rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
        show testToF.inv.hom ≫ testToF.hom.hom = 𝟙 _ from
          (ObjectProperty.FullSubcategory.comp_hom _ _ _).symm.trans
            ((congrArg (fun f => f.hom) testToF.inv_hom_id).trans
              (ObjectProperty.FullSubcategory.id_hom _ _)),
        Category.comp_id]
    have hinv' : testToF.hom.hom ≫ testToF.inv.hom = 𝟙 _ :=
      (ObjectProperty.FullSubcategory.comp_hom _ _ _).symm.trans
        ((congrArg (fun f => f.hom) testToF.hom_inv_id).trans
          (ObjectProperty.FullSubcategory.id_hom _ _))
    have hL : ((Scheme.Modules.pullback sScheme).map (schemeTautologicalIncl M) ≫ norm) ≫
        testToF.hom.hom = eqToHom h_eq.symm ≫ (a ≫ graphIncl.hom) := by
      have key2 : eqToHom h_eq ≫ ((Scheme.Modules.pullback sScheme).map
          (schemeTautologicalIncl M) ≫ norm) ≫ testToF.hom.hom =
          a ≫ graphIncl.hom := by
        simp only [Category.assoc] at key ⊢
        exact key
      have h := congrArg (fun k => eqToHom h_eq.symm ≫ k) key2
      erw [← Category.assoc, (eqToHom_trans h_eq.symm h_eq).trans (eqToHom_refl _ (h_eq.symm.trans h_eq)),
        Category.id_comp] at h
      exact h
    have hR : (w.hom ≫ g.hom) ≫ testToF.hom.hom =
        eqToHom h_eq.symm ≫ (a ≫ graphIncl.hom) := by
      erw [Category.assoc, hg, hw', Category.assoc]
    have hcon := congrArg (fun k => k ≫ testToF.inv.hom) (hL.trans hR.symm)
    erw [Category.assoc ((Scheme.Modules.pullback sScheme).map (schemeTautologicalIncl M) ≫ norm)
        testToF.hom.hom testToF.inv.hom,
      Category.assoc (w.hom ≫ g.hom) testToF.hom.hom testToF.inv.hom,
      hinv', Category.comp_id, Category.comp_id] at hcon
    exact hcon
  exact hw

/-- First half of the pre-assembly for `projectiveCompletionAffineChart_exists_eHom`: the pulled-back tautological inclusion along a section in the affine chart factors through the graph inclusion, giving the identification of the pulled-back dual quotient. -/
theorem projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux2a1
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
      (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (hinc : tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)
        (projectiveCompletionPointOfSection X hX E hE x s) =
      projectiveCompletionCoordAAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x s) ≫
        (biprod.lift eHom (𝟙 _)).hom) :
    let M := projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)
    let D := dualQuasicoherent M
    let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
    let L : InvertibleSheaf x.base := ⟨(dualQuasicoherent O).obj, by
      have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).obj =
          (dualQuasicoherent O).obj := by
        simp only [dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]
        rfl
      rw [← hobj]
      exact (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).property⟩
    let q₀ : D.obj ⟶ L.obj :=
      (Scheme.Modules.pullbackId x.base).inv.app D.obj ≫
        projectiveCompletionGraphQuotOf X hX E hE x eHom
    ∃ ψ : (dualQuasicoherent O).obj ≅
        (Scheme.Modules.pullback s.1).obj (schemeTautologicalO1 D).obj,
      q₀ ≫ ψ.hom =
        (Scheme.Modules.pullbackId x.base).inv.app D.obj ≫
          (Scheme.Modules.pullbackComp s.1
              (Scheme.Modules.projectiveBundleπ D.obj) ≪≫
            Scheme.Modules.pullbackCongr s.2).inv.app D.obj ≫
          (Scheme.Modules.pullback s.1).map (schemeDegreeOneQuotient M) := by
  intro M D O L q₀
  classical
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let Fₑ := stackFiniteLocallyFree_toEtale F
  let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let testToF := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
  let y := projectiveCompletionPointOfSection X hX E hE x s
  let a := projectiveCompletionCoordAAtPoint X hX E hE y
  let graphIncl : O ⟶ F.pullback x := biprod.lift eHom (𝟙 O)
  let g : O ⟶ M := graphIncl ≫ testToF.inv
  let q := projectiveCompletionGraphQuotOf X hX E hE x eHom
  let ODual := dualQuasicoherent O
  let sScheme := s.1
  let eD := projectiveBundleIsoRelativeProj D
  let h_eq : ((projectiveCompletionTaut X hX E hE).line.pullback y).obj =
      (Scheme.Modules.pullback sScheme).obj
        (schemeTautologicalLine (dualQuasicoherent M)).obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj sScheme
      ((InvertibleSheaf.toFiniteLocallyFree
          (Scheme.Modules.projectiveBundle (dualQuasicoherent M).obj)).obj
        (schemeTautologicalLine (dualQuasicoherent M)))
  let w : (Scheme.Modules.pullback sScheme).obj
        (schemeTautologicalLine (dualQuasicoherent M)).obj ≅ O.obj :=
    (eqToIso h_eq).symm ≪≫ @asIso _ _ _ _ a hs
  let norm :=
    (Scheme.Modules.pullbackComp sScheme
      (Scheme.Modules.projectiveBundleπ (dualQuasicoherent M).obj)).hom.app M.obj ≫
    (Scheme.Modules.pullbackCongr s.2).hom.app M.obj ≫
    (Scheme.Modules.pullbackId x.base).hom.app M.obj
  have hw : (Scheme.Modules.pullback sScheme).map (schemeTautologicalIncl M) ≫ norm =
      w.hom ≫ g.hom :=
    projectiveCompletionAffineChart_hw_aux X hX E hE x s hs eHom hinc
  obtain ⟨ψ, hψ⟩ :=
    (schemeTautologicalIncl_pullback_factor_iff M g sScheme s.2).mpr ⟨w, hw⟩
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
  have hq0 : q₀ = (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom := by
    have hmap : FiniteLocallyFreeSheaf.dualFunctor.map g.op =
        FiniteLocallyFreeSheaf.dualFunctor.map testToF.inv.op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op := by
      rw [show g.op = testToF.inv.op ≫ graphIncl.op from op_comp, Functor.map_comp]
    rw [hq₀, hmap, ObjectProperty.FullSubcategory.comp_hom]
  have hψ' : q₀ ≫ ψ.hom =
      (Scheme.Modules.pullbackId x.base).inv.app D.obj ≫
        (Scheme.Modules.pullbackComp sScheme
            (Scheme.Modules.projectiveBundleπ D.obj) ≪≫
          Scheme.Modules.pullbackCongr s.2).inv.app D.obj ≫
          (Scheme.Modules.pullback sScheme).map (schemeDegreeOneQuotient M) := by
    rw [hq0]
    exact hψ
  exact ⟨ψ, hψ'⟩

/-- Second half of the pre-assembly for `projectiveCompletionAffineChart_exists_eHom`: from the identification of the pulled-back dual quotient, the section of the relative projective bundle equals the graph section. -/
theorem projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux2a2
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
      (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (hinc : tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)
        (projectiveCompletionPointOfSection X hX E hE x s) =
      projectiveCompletionCoordAAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x s) ≫
        (biprod.lift eHom (𝟙 _)).hom)
    (hq : Epi ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)))
    (hpq : ((FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback x ⊞ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)) ⟶ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x).hom.op).hom) ≫ ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)) = 𝟙 ((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj))
    (hsTau : (s.1 ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)))).hom) ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection x.base (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj = 𝟙 x.base)
    (ψ : (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj ≅ (Scheme.Modules.pullback s.1).obj (schemeTautologicalO1 (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)))).obj)
    (hψ' : (((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ projectiveCompletionGraphQuotOf X hX E hE x eHom) ≫ ψ.hom = (Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (Scheme.Modules.pullbackComp s.1 (Scheme.Modules.projectiveBundleπ (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj) ≪≫ Scheme.Modules.pullbackCongr s.2).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (Scheme.Modules.pullback s.1).map (schemeDegreeOneQuotient (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))))) :
    let M := projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)
    let D := dualQuasicoherent M
    let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
    let L : InvertibleSheaf x.base := ⟨(dualQuasicoherent O).obj, by
      have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).obj =
          (dualQuasicoherent O).obj := by
        simp only [dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]
        rfl
      rw [← hobj]
      exact (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).property⟩
    let q₀ : D.obj ⟶ L.obj :=
      (Scheme.Modules.pullbackId x.base).inv.app D.obj ≫
        projectiveCompletionGraphQuotOf X hX E hE x eHom
    let sTau := s.1 ≫ (projectiveBundleIsoRelativeProj D).hom
    let sTauGraph :=
      @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient
        _ _ L q₀ hq
    sTau = sTauGraph := by
  intro M D O L q₀ sTau sTauGraph
  classical
  let sScheme := s.1
  let eD := projectiveBundleIsoRelativeProj D
  let testToF := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX
    (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x
  let eL : L.obj ≅ 𝟙_ x.base.Modules :=
    SheafOfModules.dualIso (R := x.base.sheaf)
        (InvertibleSheaf.trivialObjIsoUnit x.base) ≪≫
      TauCeti.ihomUnitIso (𝟙_ x.base.Modules) (𝟙_ x.base.Modules)
  let p : L.obj ⟶ D.obj :=
    (FiniteLocallyFreeSheaf.dualFunctor.map
      (biprod.snd : E.pullback x ⊞ O ⟶ O).op).hom ≫
    (FiniteLocallyFreeSheaf.dualFunctor.map testToF.hom.op).hom
  letI : Epi q₀ := hq
  let A := (gradedSymmetricAlgebra x.base).obj D
  have h : sScheme = sTau ≫ eD.inv := by
    exact (Category.comp_id sScheme).symm.trans
      ((congrArg (fun k => sScheme ≫ k) (Iso.hom_inv_id eD)).symm.trans
        (Category.assoc _ _ _).symm)
  have ht : sTau ≫ A.obj.relativeProjToBase = 𝟙 x.base := by
    have h1 : sTau ≫ A.obj.relativeProjToBase =
        sScheme ≫ Scheme.Modules.projectiveBundleπ D.obj := by
      dsimp only [sTau, A, eD]
      erw [Category.assoc, projectiveBundleIsoRelativeProj_toBase]
    exact h1.trans s.2
  have hO : (schemeTautologicalO1 D).obj =
      (Scheme.Modules.pullback eD.hom).obj (A.obj.relativeProjTwistingSheaf 1) :=
    InvertibleSheaf.pullback_obj_obj eD.hom
      ⟨A.obj.relativeProjTwistingSheaf 1,
        A.obj.isInvertible_relativeProjTwistingSheaf
          (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩
  have hG :
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
        x.base D.obj 1).obj = A.obj.relativeProjTwistingSheaf 1 :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf_obj
      x.base D.obj 1
  let isoMid : (Scheme.Modules.pullback eD.inv).obj (schemeTautologicalO1 D).obj ≅
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
        x.base D.obj 1).obj :=
    (Scheme.Modules.pullback eD.inv).mapIso (eqToIso hO) ≪≫
      ((Scheme.Modules.pullbackComp eD.inv eD.hom ≪≫
        Scheme.Modules.pullbackCongr (Iso.inv_hom_id eD) ≪≫
          Scheme.Modules.pullbackId _).app (A.obj.relativeProjTwistingSheaf 1)) ≪≫
      (eqToIso hG).symm
  let iso1 : (Scheme.Modules.pullback sScheme).obj (schemeTautologicalO1 D).obj ≅
      (Scheme.Modules.pullback sTau).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
          x.base D.obj 1).obj :=
    (Scheme.Modules.pullbackCongr h).app (schemeTautologicalO1 D).obj ≪≫
      (Scheme.Modules.pullbackComp sTau eD.inv).symm.app (schemeTautologicalO1 D).obj ≪≫
      (Scheme.Modules.pullback sTau).mapIso isoMid
  have hquot : q₀ ≫ (ψ ≪≫ iso1).hom =
      (Scheme.Modules.pullbackCompIsoId hsTau).inv.app D.obj ≫
        (Scheme.Modules.pullback sTau).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
            x.base D.obj) := by
    have step1 : q₀ ≫ (ψ ≪≫ iso1).hom = (q₀ ≫ ψ.hom) ≫ iso1.hom := by
      erw [Iso.trans_hom, Category.assoc]
    exact (step1.trans (congrArg (fun k => k ≫ iso1.hom) hψ')).trans
      (schemeQuotPullback_applied M eD rfl sScheme sTau s.2 (by rfl) h hsTau hO hG)
  let α₁ : (Scheme.Modules.pullback sTau).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
          x.base D.obj 1).obj ≅ L.obj := (ψ ≪≫ iso1).symm
  have hα₁ : (Scheme.Modules.pullbackCompIsoId hsTau).inv.app D.obj ≫
        (Scheme.Modules.pullback sTau).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
            x.base D.obj) ≫ α₁.hom = q₀ := by
    have step1 : (Scheme.Modules.pullbackCompIsoId hsTau).inv.app D.obj ≫
          (Scheme.Modules.pullback sTau).map
            (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
              x.base D.obj) ≫ α₁.hom =
        (q₀ ≫ (ψ ≪≫ iso1).hom) ≫ (ψ ≪≫ iso1).symm.hom :=
      (Category.assoc ((Scheme.Modules.pullbackCompIsoId hsTau).inv.app D.obj)
        ((Scheme.Modules.pullback sTau).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
            x.base D.obj)) α₁.hom).symm.trans
        (congrArg (fun k => k ≫ α₁.hom) hquot.symm)
    exact step1.trans ((Category.assoc q₀ (ψ ≪≫ iso1).hom (ψ ≪≫ iso1).inv).trans
      ((congrArg (fun k => q₀ ≫ k) (Iso.hom_inv_id (ψ ≪≫ iso1))).trans
        (Category.comp_id q₀)))
  have hsTauGraph : sTauGraph ≫
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection
        x.base D.obj = 𝟙 x.base :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_projection
      L q₀
  let α₂ := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso
    L q₀
  have hα₂ : (Scheme.Modules.pullbackCompIsoId hsTauGraph).inv.app D.obj ≫
        (Scheme.Modules.pullback sTauGraph).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
            x.base D.obj) ≫ α₂.hom = q₀ :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullback_universalQuotient_sectionOfQuotient
      L q₀
  have hsEq : sTau = sTauGraph :=
    projectiveBundle_section_eq_of_quotient D L eL q₀ p hpq sTau sTauGraph
      hsTau hsTauGraph α₁ α₂ hα₁ hα₂
  exact hsEq

/-- Pre-assembly of the post-assembly for `projectiveCompletionAffineChart_exists_eHom`: the section of the relative projective bundle induced by the normalized dual quotient equals the graph section. -/
theorem projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux2a
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
      (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (hinc : tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)
        (projectiveCompletionPointOfSection X hX E hE x s) =
      projectiveCompletionCoordAAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x s) ≫
        (biprod.lift eHom (𝟙 _)).hom)
    (hq : Epi ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)))
    (hpq : ((FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback x ⊞ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)) ⟶ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x).hom.op).hom) ≫ ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)) = 𝟙 ((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj))
    (hsTau : (s.1 ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)))).hom) ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection x.base (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj = 𝟙 x.base) :
    let M := projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)
    let D := dualQuasicoherent M
    let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
    let L : InvertibleSheaf x.base := ⟨(dualQuasicoherent O).obj, by
      have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).obj =
          (dualQuasicoherent O).obj := by
        simp only [dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]
        rfl
      rw [← hobj]
      exact (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).property⟩
    let q₀ : D.obj ⟶ L.obj :=
      (Scheme.Modules.pullbackId x.base).inv.app D.obj ≫
        projectiveCompletionGraphQuotOf X hX E hE x eHom
    let sTau := s.1 ≫ (projectiveBundleIsoRelativeProj D).hom
    let sTauGraph :=
      @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient
        _ _ L q₀ hq
    sTau = sTauGraph := by
  intro M D O L q₀ sTau sTauGraph
  obtain ⟨ψ, hψ'⟩ := projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux2a1 X hX E hE x s hs
    eHom hinc
  exact projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux2a2 X hX E hE x s hs eHom hinc hq
    hpq hsTau ψ hψ'

/-- Post-assembly for `projectiveCompletionAffineChart_exists_eHom`: from the packaged
equations and the graph inclusion equation, the section is the one induced by the dual
quotient. -/
theorem projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
      (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (hinc : tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)
        (projectiveCompletionPointOfSection X hX E hE x s) =
      projectiveCompletionCoordAAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x s) ≫
        (biprod.lift eHom (𝟙 _)).hom)
    (hq : Epi ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)))
    (hpq : ((FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback x ⊞ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)) ⟶ ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x).hom.op).hom) ≫ ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)) = 𝟙 ((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj))
    (hsTau : (s.1 ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)))).hom) ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection x.base (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj = 𝟙 x.base)
    (hGraph : projectiveCompletionSectionOfQuot X hX E hE x eHom (projectiveCompletionGraphQuotOf_epi X hX E hE x eHom) = @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient _ _ (⟨((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj), by
      have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).obj =
          ((dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base))).obj) := by
        simp only [dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]
        rfl
      rw [← hobj]
      exact (InvertibleSheaf.dual (InvertibleSheaf.trivial x.base)).property⟩) ((Scheme.Modules.pullbackId x.base).inv.app (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj ≫ (projectiveCompletionGraphQuotOf X hX E hE x eHom)) hq ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent (projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)))).inv) :
    s.1 = projectiveCompletionSectionOfQuot X hX E hE x eHom
      (projectiveCompletionGraphQuotOf_epi X hX E hE x eHom) := by
  classical
  let D := dualQuasicoherent (projectiveBundleTestModule hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))
  let eD := projectiveBundleIsoRelativeProj D
  have hsEq := projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux2a X hX E hE x s hs eHom
    hinc hq hpq hsTau
  exact ((Category.assoc s.1 eD.hom eD.inv).trans
    ((congrArg (fun k => s.1 ≫ k) (Iso.hom_inv_id eD)).trans
      (Category.comp_id s.1))).symm.trans
    ((congrArg (fun k => k ≫ eD.inv) hsEq).trans hGraph.symm)

end ProjectiveCompletionData

end HodgeAtoms.Stack
