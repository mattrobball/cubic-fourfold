module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_restrict

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

open Opposite MonoidalClosed

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- Naturality of the homomorphisms obtained from a fixed `φ` by pullback along
chart maps: restriction commutes with applying `homOn`. -/
private theorem coefficientChartSection_of_hom_naturality (U : Charts X) (Ω : Y.Modules)
    (fB : ∀ V : Charts X, V.U ⟶ Y) (πB : ∀ V : Charts X, V.U ⟶ T) :
    let vOf : ∀ {V : Charts X}, (V ⟶ U) → (V.U ⟶ U.U) :=
      fun {V} r => AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
    let fU := fB U
    let πU := πB U
    ∀ (_hΩOf : ∀ {V : Charts X} (r : V ⟶ U), vOf r ≫ fU = fB V)
      (_hJOf : ∀ {V : Charts X} (r : V ⟶ U), vOf r ≫ πU = πB V)
      (φ : (Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J),
    ∃ (homOn : ∀ {V : Charts X} (_r : V ⟶ U),
        ((Scheme.Modules.pullback (fB V)).obj Ω ⟶
          (Scheme.Modules.pullback (πB V)).obj J)),
      (∀ {V : Charts X} (r : V ⟶ U),
        let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
        ∃ (hΩ : v ≫ fU = fB V)
          (hJ' : v ≫ πU = πB V),
          homOn r =
            (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
              (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
              (Scheme.Modules.pullback v).map φ ≫
              (Scheme.Modules.pullbackComp v πU).hom.app J ≫
              (Scheme.Modules.pullbackCongr hJ').hom.app J) ∧
      ∀ {A' A : Over U} (k : A' ⟶ A),
        let a := AlgSpace.ofScheme.preimage (A'.left.chart.inv ≫ k.left.hom.φ ≫ A.left.chart.hom)
        ∀ (hα : a ≫ fB A.left = fB A'.left) (hβ : a ≫ πB A.left = πB A'.left)
          (x : ((Scheme.Modules.pullback (fB A.left)).obj Ω).presheaf.obj (op ⊤)),
          Scheme.Modules.bigSectionsRestrict J
            (Over.homMk a hβ : Over.mk (πB A'.left) ⟶ Over.mk (πB A.left))
            ((homOn A.hom).app ⊤ x) =
          (homOn A'.hom).app ⊤ (Scheme.Modules.bigSectionsRestrict Ω
            (Over.homMk a hα : Over.mk (fB A'.left) ⟶ Over.mk (fB A.left)) x) := by
  intro vOf fU πU hΩOf hJOf φ
  have haOf : ∀ {A' A : Over U} (k : A' ⟶ A),
      AlgSpace.ofScheme.preimage (A'.left.chart.inv ≫ k.left.hom.φ ≫ A.left.chart.hom) ≫
        vOf A.hom = vOf A'.hom := by
    intro A' A k
    apply AlgSpace.ofScheme.map_injective
    have hwφ : k.left.hom.φ ≫ A.hom.hom.φ = A'.hom.hom.φ :=
      congrArg (fun g => g.hom.φ) (Over.w k)
    simp only [Functor.map_comp, Functor.map_preimage, vOf, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← Category.assoc k.left.hom.φ A.hom.hom.φ U.chart.hom, hwφ]
  let homOn : ∀ {V : Charts X} (r : V ⟶ U),
      ((Scheme.Modules.pullback (fB V)).obj Ω ⟶
        (Scheme.Modules.pullback (πB V)).obj J) :=
    fun {V} r =>
      (Scheme.Modules.pullbackCongr (hΩOf r)).inv.app Ω ≫
        (Scheme.Modules.pullbackComp (vOf r) fU).inv.app Ω ≫
        (Scheme.Modules.pullback (vOf r)).map φ ≫
        (Scheme.Modules.pullbackComp (vOf r) πU).hom.app J ≫
        (Scheme.Modules.pullbackCongr (hJOf r)).hom.app J
  refine ⟨@homOn, ?_, ?_⟩
  · intro V r
    exact ⟨hΩOf r, hJOf r, rfl⟩
  intro A' A k a hα hβ x
  exact coefficientChartSection_of_hom_pullbackCongr fU πU Ω J φ (vOf A.hom) (vOf A'.hom)
    a (haOf k) (hΩOf A.hom).symm (hΩOf A'.hom).symm
    (hJOf A.hom).symm (hJOf A'.hom).symm x

/-- Inverse direction: every homomorphism between the scheme pullbacks comes from a
section of the coefficient sheaf, by the same evaluation formula. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_of_hom"]
theorem coefficientChartSection_of_hom (U : Charts X) :
    let Ω : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong : (ofAlgSpace X).toSchPseudofunctor.StrongTrans
        (schemeStack Y).toSchPseudofunctor := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong : (ofAlgSpace X).toSchPseudofunctor.StrongTrans
        (schemeStack T).toSchPseudofunctor := HodgeAtoms.Stack.ofPresheafHom π.hom
    let F := coefficientSheaf q b J hJ X bX π hπ f hf
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
    let O : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        CommRingCat.{u + 1} :=
      ⟨_, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    ∀ φ : ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J),
      ∃ s : F.val.obj (op U),
        ∀ {V : Charts X} (r : V ⟶ U),
          let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
          ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
            (hJ' : v ≫ πU = schemeChartToBase V πStrong),
            let homOnV :=
              (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
                (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
                (Scheme.Modules.pullback v).map φ ≫
                (Scheme.Modules.pullbackComp v πU).hom.app J ≫
                (Scheme.Modules.pullbackCongr hJ').hom.app J
            ∀ x : M.val.obj (op V),
              ((SheafOfModules.ihomObjEquiv (R := O) M N U s).val.app
                (op (Over.mk r)) x).down = homOnV.app ⊤ x.down := by
  intro Ω fStrong πStrong F fU πU O M N φ
  obtain ⟨homOn, hformula, hnat⟩ :=
    coefficientChartSection_of_hom_naturality J X U Ω
      (fun V => schemeChartToBase V fStrong) (fun V => schemeChartToBase V πStrong)
      (fun {V} r => chartRealizationRestrictionBaseCompatibility _ Y (op U) (op V) r.op fStrong)
      (fun {V} r => chartRealizationRestrictionBaseCompatibility _ T (op U) (op V) r.op πStrong) φ
  have hres : ∀ {A' A : Over U} (k : A' ⟶ A) (x : (M.over U).val.obj (op A)),
      ((N.over U).val.map k.op (ULift.up ((homOn A.hom).app ⊤ x.down))).down =
        (homOn A'.hom).app ⊤ (((M.over U).val.map k.op x).down) := by
    intro A' A k x
    have hα := chartRealizationRestrictionBaseCompatibility _ Y (op A.left) (op A'.left) k.left.op fStrong
    have hβ := chartRealizationRestrictionBaseCompatibility _ T (op A.left) (op A'.left) k.left.op πStrong
    have stepM := coefficientChartSection_of_hom_restrict X Y f Ω
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q) U k hα x
    have stepN := coefficientChartSection_of_hom_restrict X T π J hJ U k hβ
      (ULift.up ((homOn A.hom).app ⊤ x.down))
    exact stepN.trans ((hnat k hα hβ x.down).trans
      (congrArg ((homOn A'.hom).app ⊤) stepM.symm))
  let happ : ∀ (A : Over U), (M.over U).val.obj (op A) ⟶ (N.over U).val.obj (op A) :=
    fun A => ConcreteCategory.ofHom (C := ModuleCat _)
      ⟨⟨fun x => ULift.up ((homOn A.hom).app ⊤ x.down), by
        intro x y
        exact congrArg ULift.up (map_add (((homOn A.hom).app ⊤).hom) x.down y.down)⟩, by
        intro r x
        exact congrArg ULift.up (Scheme.Modules.Hom.app_smul (homOn A.hom)
          (((representedGlobalSectionsEvaluation A.left.U).toRingHom.comp
            (globalFunctionsMap A.left.chart.inv.hom)) r)
          x.down)⟩
  let m : M.over U ⟶ N.over U := by
    refine ⟨{ app := fun A => happ A.unop, naturality := ?_ }⟩
    intro A B k
    ext x
    apply ULift.ext
    exact (hres k.unop x).symm
  refine ⟨(SheafOfModules.ihomObjEquiv (R := O) M N U).symm m, ?_⟩
  intro V r
  obtain ⟨hΩ, hJ', hr⟩ := hformula r
  refine ⟨hΩ, hJ', fun x => ?_⟩
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun g => g.app ⊤ x.down) hr

end HodgeAtoms.Stack
