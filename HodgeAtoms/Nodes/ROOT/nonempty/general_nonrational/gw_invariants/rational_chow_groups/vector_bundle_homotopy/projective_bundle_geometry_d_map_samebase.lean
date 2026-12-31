module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.finiteLocallyFree_pullbackComp_unitality
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section StackProjectiveBundleSameBaseMap

variable {S : Scheme.{u}}
  (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
  (E' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
  (hE' : ∀ (y : Y.X.toSchPseudofunctor.CoGrothendieck) (t : y.base), (E'.pullback y).rank t = r')
  (φ : E'.carrier ⟶ F.carrier)

local notation "F_et" => stackFiniteLocallyFree_toEtale F
local notation "hF_et" => stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
local notation "E'_et" => stackFiniteLocallyFree_toEtale E'
local notation "hE'_et" => stackFiniteLocallyFree_toEtale_hasRank hY E' r' hE'

/-- The canonical scheme-level test-module map `E'_y ⟶ F_y` induced by
`φ : E'.carrier ⟶ F.carrier` over the same stack. -/
def stackProjTestSameBaseTheta (y : Y.X.toSchPseudofunctor.CoGrothendieck) :
    projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y) ⟶
      projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y) :=
  (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY E' hE' y).hom ≫
    stackFiniteLocallyFree_pullbackHom φ y ≫
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF y).inv

/-- The value of `stackProjTestSameBaseTheta`: comparison isomorphism, extracted morphism,
comparison inverse. -/
theorem stackProjTestSameBaseTheta_apply (y : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackProjTestSameBaseTheta Y hY F hF E' hE' φ y =
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY E' hE' y).hom ≫
        stackFiniteLocallyFree_pullbackHom φ y ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF y).inv := by
  dsimp only [stackProjTestSameBaseTheta]

/-- `stackProjTestSameBaseTheta` intertwines the native pullback comparison isomorphisms. -/
theorem stackProjTestSameBaseTheta_natural
    {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y) :
    stackProjTestSameBaseTheta Y hY F hF E' hE' φ y' ≫
        (stackProjNativeComparison Y.X hY F_et hF_et a).inv =
      (stackProjNativeComparison Y.X hY E'_et hE'_et a).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map
          (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y) := by
  have hcompF := congrArg Iso.hom
    (stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY F hF a)
  have hcompE' := congrArg Iso.hom
    (stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY E' hE' a)
  have htrans_φ := stackFiniteLocallyFree_pullbackHom_trans φ a
  have ht := htrans_φ
  dsimp only [stackProjTestSameBaseTheta]
  exact natural_square_abstract (FiniteLocallyFreeSheaf.pullback a.base)
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY E' hE' y)
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY E' hE' y')
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF y)
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF y')
    (stackProjNativeComparison Y.X hY E'_et hE'_et a)
    (stackProjNativeComparison Y.X hY F_et hF_et a)
    (stackFiniteLocallyFree_trans E' a) (stackFiniteLocallyFree_trans F a)
    (stackFiniteLocallyFree_pullbackHom φ y) (stackFiniteLocallyFree_pullbackHom φ y')
    (by simp only [Iso.trans_hom, Functor.mapIso_hom] at hcompE'; exact hcompE')
    (by simp only [Iso.trans_hom, Functor.mapIso_hom] at hcompF; exact hcompF) ht

/-- Dual naturality in `FiniteLocallyFreeSheaf` for `stackProjTestSameBaseTheta` (exact analogue of
`projectiveBundleTestNativePullback_coreFLF` for an arbitrary morphism). -/
private theorem stackProjTestSameBaseTheta_coreFLF
    {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y) :
    let θ := stackProjTestSameBaseTheta Y hY F hF E' hE' φ
    (FiniteLocallyFreeSheaf.pullbackComp (𝟙 y'.base) a.base).inv.app
        (projectiveBundleTestModule hY F_et hF_et
          (projectiveBundlePoint y)).dual ≫
      (FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).map
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
          (projectiveBundleTestModule hY F_et hF_et
            (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY F_et hF_et a).op).symm).hom ≫
      ((FiniteLocallyFreeSheaf.pullbackId y'.base).hom.app
          (projectiveBundleTestModule hY F_et hF_et
            (projectiveBundlePoint y')).dual ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (θ y').op) =
    (FiniteLocallyFreeSheaf.pullbackComp a.base (𝟙 y.base)).inv.app
        (projectiveBundleTestModule hY F_et hF_et
          (projectiveBundlePoint y)).dual ≫
      (FiniteLocallyFreeSheaf.pullback a.base).map
        ((FiniteLocallyFreeSheaf.pullbackId y.base).hom.app
          (projectiveBundleTestModule hY F_et hF_et
            (projectiveBundlePoint y)).dual ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (θ y).op) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY E'_et hE'_et a).op).symm).hom := by
  intro θ
  have hθinv := stackProjTestSameBaseTheta_natural Y hY F hF E' hE' φ a
  have hθdual :
      FiniteLocallyFreeSheaf.dualFunctor.map
          (stackProjNativeComparison Y.X hY F_et hF_et a).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (θ y').op =
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback a.base).map (θ y)).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (stackProjNativeComparison Y.X hY E'_et hE'_et a).inv.op := by
    have h := congrArg (fun f => FiniteLocallyFreeSheaf.dualFunctor.map f.op) hθinv
    conv_lhs => erw [← Functor.map_comp, ← CategoryTheory.op_comp]
    conv_rhs => erw [← Functor.map_comp, ← CategoryTheory.op_comp]
    exact h
  have hnat : (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY F_et hF_et
          (projectiveBundlePoint y))).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback a.base).map (θ y)).op =
    (FiniteLocallyFreeSheaf.pullback a.base).map
        (FiniteLocallyFreeSheaf.dualFunctor.map (θ y).op) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y))).hom :=
    (FiniteLocallyFreeSheaf.pullbackDualIso_naturality a.base (θ y)).symm
  have hdualSymm : (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (stackProjNativeComparison Y.X hY F_et hF_et a).op).symm.hom =
      FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjNativeComparison Y.X hY F_et hF_et a).inv.op := by
    simp only [Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.op_inv, Iso.op_hom]
  have hdualSymmG : (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (stackProjNativeComparison Y.X hY E'_et hE'_et a).op).symm.hom =
      FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjNativeComparison Y.X hY E'_et hE'_et a).inv.op := by
    simp only [Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.op_inv, Iso.op_hom]
  have s1 : (FiniteLocallyFreeSheaf.pullbackComp (𝟙 y'.base) a.base).inv.app
          (projectiveBundleTestModule hY F_et hF_et
            (projectiveBundlePoint y)).dual ≫
        (FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).map
          (FiniteLocallyFreeSheaf.pullbackDualIso a.base
            (projectiveBundleTestModule hY F_et hF_et
              (projectiveBundlePoint y)) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackProjNativeComparison Y.X hY F_et hF_et a).op).symm).hom ≫
        ((FiniteLocallyFreeSheaf.pullbackId y'.base).hom.app
            (projectiveBundleTestModule hY F_et hF_et
              (projectiveBundlePoint y')).dual ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (θ y').op) =
      eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hY F_et hF_et
                (projectiveBundlePoint y)).dual) (Category.id_comp a.base)) ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso a.base
            (projectiveBundleTestModule hY F_et hF_et
              (projectiveBundlePoint y))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (stackProjNativeComparison Y.X hY F_et hF_et a).inv.op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (θ y').op) := by
        erw [NatTrans.naturality_assoc]
        simp only [Functor.id_map]
        rw [← Category.assoc, finiteLocallyFree_pullbackComp_inv_id_app]
        exact rfl
  have s2 : eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hY F_et hF_et
                (projectiveBundlePoint y)).dual) (Category.id_comp a.base)) ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso a.base
            (projectiveBundleTestModule hY F_et hF_et
              (projectiveBundlePoint y))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (stackProjNativeComparison Y.X hY F_et hF_et a).inv.op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (θ y').op) =
      eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hY F_et hF_et
                (projectiveBundlePoint y)).dual) (Category.id_comp a.base)) ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso a.base
            (projectiveBundleTestModule hY F_et hF_et
              (projectiveBundlePoint y))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback a.base).map (θ y)).op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (stackProjNativeComparison Y.X hY E'_et hE'_et a).inv.op) := by
        exact whisker_eq _ ((Category.assoc _ _ _).trans
          ((whisker_eq _ hθdual).trans (Category.assoc _ _ _).symm))
  have s3 : eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hY F_et hF_et
                (projectiveBundlePoint y)).dual) (Category.id_comp a.base)) ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso a.base
            (projectiveBundleTestModule hY F_et hF_et
              (projectiveBundlePoint y))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback a.base).map (θ y)).op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (stackProjNativeComparison Y.X hY E'_et hE'_et a).inv.op) =
      eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hY F_et hF_et
                (projectiveBundlePoint y)).dual) (Category.id_comp a.base)) ≫
        ((FiniteLocallyFreeSheaf.pullback a.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map (θ y).op) ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (stackProjNativeComparison Y.X hY E'_et hE'_et a).inv.op)) := by
        exact whisker_eq _ ((eq_whisker hnat _).trans (Category.assoc _ _ _))
  have s4 : eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hY F_et hF_et
                (projectiveBundlePoint y)).dual) (Category.id_comp a.base)) ≫
        ((FiniteLocallyFreeSheaf.pullback a.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map (θ y).op) ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (stackProjNativeComparison Y.X hY E'_et hE'_et a).inv.op)) =
      (FiniteLocallyFreeSheaf.pullbackComp a.base (𝟙 y.base)).inv.app
          (projectiveBundleTestModule hY F_et hF_et
            (projectiveBundlePoint y)).dual ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map
          ((FiniteLocallyFreeSheaf.pullbackId y.base).hom.app
            (projectiveBundleTestModule hY F_et hF_et
              (projectiveBundlePoint y)).dual ≫
            FiniteLocallyFreeSheaf.dualFunctor.map (θ y).op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
          (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y)) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackProjNativeComparison Y.X hY E'_et hE'_et a).op).symm).hom := by
        have hid := finiteLocallyFree_pullbackComp_inv_map_pullbackId_app a.base
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual
        refine Eq.symm ?_
        exact ((whisker_eq _ (eq_whisker (Functor.map_comp _ _ _) _)).trans
          ((whisker_eq _ (Category.assoc _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (eq_whisker hid _))))
  exact s1.trans (s2.trans (s3.trans s4))

/-- The pointwise comparison `pullbackId ≫ (dual θ)` is an epimorphism of schemes modules when
the dual of every extracted morphism is an epimorphism. -/
private theorem stackProjTestSameBaseDualEpi_epi
    (hEpi : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom)
    (y : Y.X.toSchPseudofunctor.CoGrothendieck) :
    Epi ((Scheme.Modules.pullbackId y.base).hom.app
      (projectiveBundleTestDual hY F_et hF_et y).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op).hom) := by
  let θ := stackProjTestSameBaseTheta Y hY F hF E' hE' φ y
  have : Epi (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom := by
    dsimp only [θ, stackProjTestSameBaseTheta]
    have h1 : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF y).inv.op).hom :=
      inferInstanceAs (IsIso ((Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF y).symm.op)).hom)
    have h2 : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY E' hE' y).hom.op).hom :=
      inferInstanceAs (IsIso ((Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY E' hE' y).op)).hom)
    exact epi_dualMap_comp3 _ _ _ h2 (hEpi y) h1
  exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId y.base).app _))) this

/-- The pointwise scheme-level projective bundle map induced by `φ : E'.carrier ⟶ F.carrier`
when the dual of every extracted morphism is an epimorphism. -/
def stackProjTestSameBaseMap
    (hEpi : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom)
    (y : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (projectiveBundleTestDual hY E'_et hE'_et y).obj.projectiveBundle ⟶
      (projectiveBundleTestDual hY F_et hF_et y).obj.projectiveBundle :=
  let θ := stackProjTestSameBaseTheta Y hY F hF E' hE' φ y
  have hθEpi := stackProjTestSameBaseDualEpi_epi Y hY F hF E' hE' φ hEpi y
  @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
    (projectiveBundleTestDual hY F_et hF_et y).obj
    (projectiveBundleTestDual hY E'_et hE'_et y).obj
    (projectiveBundleTestDual_quasiCoherent hY F_et hF_et y)
    (projectiveBundleTestDual_quasiCoherent hY E'_et hE'_et y)
    ((Scheme.Modules.pullbackId y.base).hom.app
      (projectiveBundleTestDual hY F_et hF_et y).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom)
    hθEpi

/-- The value of `stackProjTestSameBaseMap`: the scheme-level projective bundle map for the
comparison morphism `pullbackId ≫ dual θ`, for some proof that this morphism is an epi. -/
theorem stackProjTestSameBaseMap_apply
    (hEpi : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom)
    (y : Y.X.toSchPseudofunctor.CoGrothendieck) :
    ∃ h : Epi ((Scheme.Modules.pullbackId y.base).hom.app
        (projectiveBundleTestDual hY F_et hF_et y).obj ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op).hom),
      stackProjTestSameBaseMap Y hY F hF E' hE' φ hEpi y =
        @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
          (projectiveBundleTestDual hY F_et hF_et y).obj
          (projectiveBundleTestDual hY E'_et hE'_et y).obj
          (projectiveBundleTestDual_quasiCoherent hY F_et hF_et y)
          (projectiveBundleTestDual_quasiCoherent hY E'_et hE'_et y)
          ((Scheme.Modules.pullbackId y.base).hom.app
              (projectiveBundleTestDual hY F_et hF_et y).obj ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map
              (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op).hom)
          h :=
  ⟨stackProjTestSameBaseDualEpi_epi Y hY F hF E' hE' φ hEpi y, by
    dsimp only [stackProjTestSameBaseMap]⟩

/-- `stackProjTestSameBaseMap` commutes with the projections to `y.base`. -/
theorem stackProjTestSameBaseMap_proj
    (hEpi : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom)
    (y : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackProjTestSameBaseMap Y hY F hF E' hE' φ hEpi y ≫
        (projectiveBundleTestDual hY F_et hF_et y).obj.projectiveBundleπ =
      (projectiveBundleTestDual hY E'_et hE'_et y).obj.projectiveBundleπ := by
  exact (@Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ y.base y.base (𝟙 y.base) _ _
    (projectiveBundleTestDual_quasiCoherent hY F_et hF_et y)
    (projectiveBundleTestDual_quasiCoherent hY E'_et hE'_et y) _
    (stackProjTestSameBaseDualEpi_epi Y hY F hF E' hE' φ hEpi y)).trans (Category.comp_id _)

/-- `stackProjTestSameBaseMap` commutes with the transition maps of the test projective
bundles. -/
theorem stackProjTestSameBaseMap_natural
    (hEpi : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom)
    {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y) :
    stackProjTestSameBaseMap Y hY F hF E' hE' φ hEpi y' ≫
        projectiveBundleTestMap hY F_et hF_et a =
      projectiveBundleTestMap hY E'_et hE'_et a ≫
        stackProjTestSameBaseMap Y hY F hF E' hE' φ hEpi y := by
  have hθEpi : ∀ z, Epi ((Scheme.Modules.pullbackId z.base).hom.app
      (projectiveBundleTestDual hY F_et hF_et z).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ z).op).hom) := fun z =>
    stackProjTestSameBaseDualEpi_epi Y hY F hF E' hE' φ hEpi z
  have hcoreFLF := stackProjTestSameBaseTheta_coreFLF Y hY F hF E' hE' φ a
  dsimp only at hcoreFLF
  have hfg : a.base ≫ 𝟙 y.base = 𝟙 y'.base ≫ a.base := by
    simp only [Category.comp_id, Category.id_comp, Pseudofunctor.CoGrothendieck.map_map_base]
  have htestMapF : projectiveBundleTestMap hY F_et hF_et a =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y'.base a.base
        (projectiveBundleTestDual hY F_et hF_et y).obj
        (projectiveBundleTestDual hY F_et hF_et y').obj
        (projectiveBundleTestDual_quasiCoherent hY F_et hF_et y)
        (projectiveBundleTestDual_quasiCoherent hY F_et hF_et y')
        (projectiveBundleTestDualIso hY F_et hF_et a).hom
        (IsIso.epi_of_iso _) := rfl
  have htestMapE' : projectiveBundleTestMap hY E'_et hE'_et a =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y'.base a.base
        (projectiveBundleTestDual hY E'_et hE'_et y).obj
        (projectiveBundleTestDual hY E'_et hE'_et y').obj
        (projectiveBundleTestDual_quasiCoherent hY E'_et hE'_et y)
        (projectiveBundleTestDual_quasiCoherent hY E'_et hE'_et y')
        (projectiveBundleTestDualIso hY E'_et hE'_et a).hom
        (IsIso.epi_of_iso _) := rfl
  have hεφF : Epi (projectiveBundleTestDualIso hY F_et hF_et a).hom := IsIso.epi_of_iso _
  have hεφE : Epi (projectiveBundleTestDualIso hY E'_et hE'_et a).hom := IsIso.epi_of_iso _
  have hεψ := hθEpi y
  have hεψ' := hθEpi y'
  have hεcL : Epi ((Scheme.Modules.pullbackComp (𝟙 y'.base) a.base).inv.app
        (projectiveBundleTestDual hY F_et hF_et y).obj ≫
      (Scheme.Modules.pullback (𝟙 y'.base)).map
        (projectiveBundleTestDualIso hY F_et hF_et a).hom ≫
      ((Scheme.Modules.pullbackId y'.base).hom.app
          (projectiveBundleTestDual hY F_et hF_et y').obj ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y').op).hom)) :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv
      ((Scheme.Modules.pullbackComp (𝟙 y'.base) a.base).app _)))
      (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (((Scheme.Modules.pullback (𝟙 y'.base)).mapIso
        (projectiveBundleTestDualIso hY F_et hF_et a)).isIso_hom)) hεψ')
  have hεcR : Epi ((Scheme.Modules.pullbackComp a.base (𝟙 y.base)).inv.app
        (projectiveBundleTestDual hY F_et hF_et y).obj ≫
      (Scheme.Modules.pullback a.base).map
        ((Scheme.Modules.pullbackId y.base).hom.app
            (projectiveBundleTestDual hY F_et hF_et y).obj ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op).hom) ≫
      (projectiveBundleTestDualIso hY E'_et hE'_et a).hom) :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv
      ((Scheme.Modules.pullbackComp a.base (𝟙 y.base)).app _)))
      (epi_comp' (@Functor.map_epi _ _ _ _ (Scheme.Modules.pullback a.base) _ _ _ _ hεψ) hεφE)
  have hL : stackProjTestSameBaseMap Y hY F hF E' hE' φ hEpi y' ≫
        projectiveBundleTestMap hY F_et hF_et a =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y'.base (𝟙 y'.base ≫ a.base)
        (projectiveBundleTestDual hY F_et hF_et y).obj
        (projectiveBundleTestDual hY E'_et hE'_et y').obj
        (projectiveBundleTestDual_quasiCoherent hY F_et hF_et _)
        (projectiveBundleTestDual_quasiCoherent hY E'_et hE'_et y')
        ((Scheme.Modules.pullbackComp (𝟙 y'.base) a.base).inv.app _ ≫
          (Scheme.Modules.pullback (𝟙 y'.base)).map
            (projectiveBundleTestDualIso hY F_et hF_et a).hom ≫
          ((Scheme.Modules.pullbackId y'.base).hom.app _ ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y').op).hom)) hεcL := by
    rw [htestMapF]
    exact @projectiveBundleMap_comp_pullback_universe y.base y'.base y'.base (𝟙 y'.base)
      a.base _ _ _ _ _ _ _ _ hεφF hεψ' hεcL
  have hR : projectiveBundleTestMap hY E'_et hE'_et a ≫
        stackProjTestSameBaseMap Y hY F hF E' hE' φ hEpi y =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y'.base (a.base ≫ 𝟙 y.base)
        (projectiveBundleTestDual hY F_et hF_et y).obj
        (projectiveBundleTestDual hY E'_et hE'_et y').obj
        (projectiveBundleTestDual_quasiCoherent hY F_et hF_et _)
        (projectiveBundleTestDual_quasiCoherent hY E'_et hE'_et y')
        ((Scheme.Modules.pullbackComp a.base (𝟙 y.base)).inv.app _ ≫
          (Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullbackId y.base).hom.app _ ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op).hom) ≫
          (projectiveBundleTestDualIso hY E'_et hE'_et a).hom) hεcR := by
    rw [htestMapE']
    exact @projectiveBundleMap_comp_pullback_universe y.base y.base y'.base a.base (𝟙 y.base)
      _ _ _ _ _ _ _ _ hεψ hεφE hεcR
  rw [hL, hR]
  refine @projectiveBundleMap_congr_pullback_universe y.base y'.base _ _ hfg _ _ _ _ _ _ hεcL hεcR ?_
  -- Reduce the `Modules` identity to `hcoreFLF` via `HEq` transport across `pullback_obj_obj`.
  have hdualIsoF : projectiveBundleTestDualIso hY F_et hF_et a =
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY F_et hF_et a).op).symm) := rfl
  have hdualIsoE' : projectiveBundleTestDualIso hY E'_et hE'_et a =
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y)).dual)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
          (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY E'_et hE'_et a).op).symm) := rfl
  have heq_comp : ∀ {C : Type (u + 1)} [Category.{u} C] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
      {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ : Y₁ ⟶ Z₁} {g₂ : Y₂ ⟶ Z₂},
      f₁ ≍ f₂ → g₁ ≍ g₂ → f₁ ≫ g₁ ≍ f₂ ≫ g₂ := by
    intro _ _ _ _ _ _ _ _ hX hY hZ _ _ _ _ hf hg
    cases hX; cases hY; cases hZ; rw [eq_of_heq hf, eq_of_heq hg]
  have eqToHom_comp_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y Z : C} (h : X = Y) (f : Y ⟶ Z),
      eqToHom h ≫ f ≍ f := by
    intro _ _ _ _ _ h f; cases h; simp
  have hFLF := congrArg (fun f => f.hom) hcoreFLF
  have hmoveL : (((FiniteLocallyFreeSheaf.pullbackComp (𝟙 y'.base) a.base).inv.app
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual ≫
      (FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).map
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY F_et hF_et a).op).symm).hom ≫
      ((FiniteLocallyFreeSheaf.pullbackId y'.base).hom.app
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y')).dual ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y').op)).hom) ≍
      (Scheme.Modules.pullbackComp (𝟙 y'.base) a.base).inv.app
          (projectiveBundleTestDual hY F_et hF_et y).obj ≫
        (Scheme.Modules.pullback (𝟙 y'.base)).map
          (projectiveBundleTestDualIso hY F_et hF_et a).hom ≫
        ((Scheme.Modules.pullbackId y'.base).hom.app
            (projectiveBundleTestDual hY F_et hF_et y').obj ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y').op).hom) := by
    set_option backward.isDefEq.respectTransparency false in
    simp only [hdualIsoF, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.op_inv, Iso.op_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      eqToIso.hom, eqToIso.inv, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Functor.map_comp,
      eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    generalize ha : FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base ≫ a.base)
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual = ha
    generalize hb : (show (Scheme.Modules.pullback a.base ⋙
          Scheme.Modules.pullback (𝟙 y'.base)).obj
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual.obj =
        ((FiniteLocallyFreeSheaf.pullback a.base ⋙
          FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).obj
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual).obj from
          (congrArg (Scheme.Modules.pullback (𝟙 y'.base)).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
              (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual).symm).trans
            (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
              ((FiniteLocallyFreeSheaf.pullback a.base).obj
                (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual)).symm) = hb
    generalize hc : congrArg (Scheme.Modules.pullback (𝟙 y'.base)).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual).symm = hc
    generalize hd : FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y')).dual = hd
    generalize he : FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
        ((FiniteLocallyFreeSheaf.pullback a.base).obj
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual) = he
    generalize hf : (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y')).dual).symm = hf
    cases ha; cases hb; cases hc; cases hd; cases he; cases hf
    have hself : ∀ {X : y'.base.Modules} (h : X = X), eqToHom h = 𝟙 X := fun h => by cases h; rfl
    simp only [ObjectProperty.ι_map, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, eqToHom_map, hself,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, NatTrans.naturality,
      Category.assoc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.op_inv, Iso.op_hom, ObjectProperty.FullSubcategory.comp_hom]
    exact eqToHom_comp_heq _ _
  have hmoveR : (((FiniteLocallyFreeSheaf.pullbackComp a.base (𝟙 y.base)).inv.app
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual ≫
      (FiniteLocallyFreeSheaf.pullback a.base).map
        ((FiniteLocallyFreeSheaf.pullbackId y.base).hom.app
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY E'_et hE'_et a).op).symm).hom).hom) ≍
      (Scheme.Modules.pullbackComp a.base (𝟙 y.base)).inv.app
          (projectiveBundleTestDual hY F_et hF_et y).obj ≫
        (Scheme.Modules.pullback a.base).map
          ((Scheme.Modules.pullbackId y.base).hom.app
              (projectiveBundleTestDual hY F_et hF_et y).obj ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op).hom) ≫
        (projectiveBundleTestDualIso hY E'_et hE'_et a).hom := by
    set_option backward.isDefEq.respectTransparency false in
    simp only [hdualIsoE', ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.op_inv, Iso.op_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      eqToIso.hom, eqToIso.inv, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Functor.map_comp,
      eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    generalize ha : FiniteLocallyFreeSheaf.pullback_obj_obj (a.base ≫ 𝟙 y.base)
        (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual = ha
    generalize hb : (show (Scheme.Modules.pullback (𝟙 y.base) ⋙
          Scheme.Modules.pullback a.base).obj
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual.obj =
        ((FiniteLocallyFreeSheaf.pullback (𝟙 y.base) ⋙
          FiniteLocallyFreeSheaf.pullback a.base).obj
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual).obj from
          (congrArg (Scheme.Modules.pullback a.base).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base)
              (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual).symm).trans
            (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
              ((FiniteLocallyFreeSheaf.pullback (𝟙 y.base)).obj
                (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual)).symm) = hb
    generalize hc : (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (projectiveBundleTestModule hY E'_et hE'_et (projectiveBundlePoint y)).dual).symm = hc
    generalize hd : congrArg (Scheme.Modules.pullback a.base).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base)
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual) = hd
    generalize he : FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        ((FiniteLocallyFreeSheaf.pullback (𝟙 y.base)).obj
          (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint y)).dual) = he
    cases ha; cases hb; cases hc; cases hd; cases he
    have hself : ∀ {X : y'.base.Modules} (h : X = X), eqToHom h = 𝟙 X := fun h => by cases h; rfl
    simp only [ObjectProperty.ι_map, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, eqToHom_map, hself,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, NatTrans.naturality,
      Category.assoc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.op_inv, Iso.op_hom, ObjectProperty.FullSubcategory.comp_hom]
    exact eqToHom_comp_heq _ _
  have hboth :
      ((Scheme.Modules.pullbackComp (𝟙 y'.base) a.base).inv.app
          (projectiveBundleTestDual hY F_et hF_et y).obj ≫
        (Scheme.Modules.pullback (𝟙 y'.base)).map
          (projectiveBundleTestDualIso hY F_et hF_et a).hom ≫
        ((Scheme.Modules.pullbackId y'.base).hom.app
            (projectiveBundleTestDual hY F_et hF_et y').obj ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y').op).hom)) ≍
      ((Scheme.Modules.pullbackComp a.base (𝟙 y.base)).inv.app
          (projectiveBundleTestDual hY F_et hF_et y).obj ≫
        (Scheme.Modules.pullback a.base).map
          ((Scheme.Modules.pullbackId y.base).hom.app
              (projectiveBundleTestDual hY F_et hF_et y).obj ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF E' hE' φ y).op).hom) ≫
        (projectiveBundleTestDualIso hY E'_et hE'_et a).hom) :=
    hmoveL.symm.trans ((heq_of_eq hFLF).trans hmoveR)
  have key : ∀ {f g : y'.base ⟶ y.base} (hfg' : g = f) {E₀ : y.base.Modules}
      {F' : y'.base.Modules} {t : (Scheme.Modules.pullback f).obj E₀ ⟶ F'}
      {s : (Scheme.Modules.pullback g).obj E₀ ⟶ F'}, t ≍ s →
      (Scheme.Modules.pullbackCongr hfg').hom.app E₀ ≫ t = s := by
    intro f g hfg' E₀ F' t s hts
    cases hfg'
    simp [Scheme.Modules.pullbackCongr]
    exact eq_of_heq hts
  exact key hfg hboth


end StackProjectiveBundleSameBaseMap

end HodgeAtoms.Stack
