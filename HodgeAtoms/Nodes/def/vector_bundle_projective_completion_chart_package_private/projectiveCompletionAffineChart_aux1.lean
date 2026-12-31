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
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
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

/-- The dual graph quotient associated to a map `eHom : 𝒪_x ⟶ E_x` is an epimorphism. -/
theorem projectiveCompletionGraphQuotOf_epi
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ E.pullback x) :
    Epi (projectiveCompletionGraphQuotOf X hX E hE x eHom) := by
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let M := projectiveBundleTestModule hX
    (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF)
    (projectiveBundlePoint x)
  let D := dualQuasicoherent M
  let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let testToF := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
  let graphIncl : O ⟶ E.pullback x ⊞ O := biprod.lift eHom (𝟙 O)
  let sec := FiniteLocallyFreeSheaf.dualFunctor.map
    (biprod.snd : E.pullback x ⊞ O ⟶ O).op
  let q1 := (Scheme.Modules.pullbackId x.base).hom.app D.obj
  let q2 := (FiniteLocallyFreeSheaf.dualFunctor.map testToF.inv.op).hom
  let q3 := (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom
  have hgi : graphIncl ≫ (biprod.snd : E.pullback x ⊞ O ⟶ O) = 𝟙 O := by
    show biprod.lift eHom (𝟙 O) ≫ biprod.snd = 𝟙 O
    exact biprod.lift_snd eHom (𝟙 O)
  have hsection : sec.hom ≫ q3 = 𝟙 _ := by
    show (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback x ⊞ O ⟶ O).op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom = 𝟙 _
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← CategoryTheory.Functor.map_comp, ← op_comp, hgi]
    simp
  haveI : IsIso q1 :=
    inferInstanceAs (IsIso (((Scheme.Modules.pullbackId x.base).app D.obj).hom))
  haveI : IsIso q2 := by
    show IsIso (FiniteLocallyFreeSheaf.dualFunctor.map testToF.inv.op).hom
    infer_instance
  haveI : IsSplitEpi q3 := IsSplitEpi.mk' ⟨sec.hom, hsection⟩
  let q3Split : SplitEpi q3 := ⟨sec.hom, hsection⟩
  rw [projectiveCompletionGraphQuotOf_eq]
  exact epi_comp' (f := q1) (g := q2 ≫ q3) (inferInstance : Epi q1)
    (epi_comp' (f := q2) (g := q3) (inferInstance : Epi q2) q3Split.epi)

theorem projectiveCompletionDualMap_hom_inv_hom {T : Scheme.{u}}
    {A B : FiniteLocallyFreeSheaf T} (i : A ≅ B) :
    (FiniteLocallyFreeSheaf.dualFunctor.map i.hom.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map i.inv.op).hom = 𝟙 _ := by
  rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, ← op_comp, i.inv_hom_id,
    op_id]
  simp

theorem projectiveCompletionDualMap_snd_lift_id {T : Scheme.{u}}
    {A B : FiniteLocallyFreeSheaf T} (f : B ⟶ A) :
    (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : A ⊞ B ⟶ B).op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.lift f (𝟙 B)).op).hom = 𝟙 _ := by
  rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, ← op_comp, biprod.lift_snd,
    op_id]
  simp

theorem projectiveCompletionTautInclAtPoint_eq_lift
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s) :
    ∃ eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ E.pullback x,
      tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
          (stackFiniteLocallyFree_biprod_unit_rank E hE)
          (projectiveCompletionPointOfSection X hX E hE x s) =
        projectiveCompletionCoordAAtPoint X hX E hE
            (projectiveCompletionPointOfSection X hX E hE x s) ≫
          (biprod.lift eHom (𝟙 _)).hom := by
  classical
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let y := projectiveCompletionPointOfSection X hX E hE x s
  let a := projectiveCompletionCoordAAtPoint X hX E hE y
  let b := projectiveCompletionCoordBAtPoint X hX E hE y
  haveI : IsIso a := hs
  let eHomCore : ((InvertibleSheaf.toFiniteLocallyFree (stackProjTestPoint X hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)) y).base).obj
        (InvertibleSheaf.trivial (stackProjTestPoint X hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)) y).base)).obj ⟶
      (E.pullback (stackProjTestPoint X hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)) y)).obj := (asIso a).inv ≫ b
  let eHomCast : ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base)).obj ⟶ (E.pullback x).obj :=
    eHomCore
  let eHom : O ⟶ E.pullback x := ObjectProperty.homMk eHomCast
  refine ⟨eHom, ?_⟩
  have hgs : (biprod.lift eHom (𝟙 O)).hom ≫ (biprod.snd : F.pullback x ⟶ O).hom = 𝟙 O.obj :=
    (ObjectProperty.FullSubcategory.comp_hom _ _ _).symm.trans
      ((congrArg (fun f => f.hom) (biprod.lift_snd eHom (𝟙 O))).trans
        (ObjectProperty.FullSubcategory.id_hom _ _))
  have hgf : (biprod.lift eHom (𝟙 O)).hom ≫ (biprod.fst : F.pullback x ⟶ E.pullback x).hom =
      eHom.hom :=
    (ObjectProperty.FullSubcategory.comp_hom _ _ _).symm.trans
      (congrArg (fun f => f.hom) (biprod.lift_fst eHom (𝟙 O)))
  have hae : a ≫ eHom.hom = b := by
    show a ≫ ((asIso a).inv ≫ b) = b
    exact Iso.hom_inv_id_assoc (asIso a) b
  have hsnd : tautologicalInclAtPoint X hX F hF y ≫ (biprod.snd : F.pullback x ⟶ O).hom =
      (a ≫ (biprod.lift eHom (𝟙 O)).hom) ≫ (biprod.snd : F.pullback x ⟶ O).hom := by
    exact (Category.comp_id a).symm.trans
      ((congrArg (fun k => a ≫ k) hgs.symm).trans (Category.assoc _ _ _).symm)
  have hfst : tautologicalInclAtPoint X hX F hF y ≫ (biprod.fst : F.pullback x ⟶ E.pullback x).hom =
      (a ≫ (biprod.lift eHom (𝟙 O)).hom) ≫ (biprod.fst : F.pullback x ⟶ E.pullback x).hom := by
    exact (projectiveCompletionCoordBAtPoint_eq X hX E hE y).symm.trans
      (hae.symm.trans
        ((congrArg (fun k => a ≫ k) hgf.symm).trans (Category.assoc _ _ _).symm))
  have hFLF : ObjectProperty.homMk (tautologicalInclAtPoint X hX F hF y) =
      ObjectProperty.homMk a ≫ (biprod.lift eHom (𝟙 O) : O ⟶ E.pullback x ⊞ O) := by
    apply @biprod.hom_ext _ (inferInstance : Category (FiniteLocallyFreeSheaf x.base)) _
      (E.pullback x) O _ _ _ _ _ _
    · apply ObjectProperty.hom_ext
      exact hfst
    · apply ObjectProperty.hom_ext
      exact hsnd
  have hcc := congrArg (fun f => f.hom) hFLF
  erw [ObjectProperty.FullSubcategory.comp_hom] at hcc
  exact hcc


end ProjectiveCompletionData

end HodgeAtoms.Stack
