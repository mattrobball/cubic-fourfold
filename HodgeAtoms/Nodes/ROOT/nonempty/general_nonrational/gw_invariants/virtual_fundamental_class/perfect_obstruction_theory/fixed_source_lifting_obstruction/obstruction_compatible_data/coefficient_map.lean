module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.HilbertCycleOfClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_indexed_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change.api
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.canonical_cohomology_pullback
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.module_pullback_transport
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.square_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_eval
public section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)
theorem obstructionCompatiblePhiOfIdeal
    {R : Type u} [CommRing R] {Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q]
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (b₁ : T₁' ⟶ Spec (CommRingCat.of R)) (b₂ : T₂' ⟶ Spec (CommRingCat.of R))
    {X₁ X₁' X₂ X₂' : AlgSpace.{u}}
    (j₁ : X₁ ⟶ X₁') (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₁' : X₁' ⟶ AlgSpace.ofScheme.obj T₁')
    (sq₁ : IsPullback j₁ π₁ π₁' (AlgSpace.ofScheme.map i₁))
    (pr₁ : IsProperHom π₁.hom) (fl₁ : HoldsViaSome @Flat π₁'.hom)
    (j₂ : X₂ ⟶ X₂') (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₂' : X₂' ⟶ AlgSpace.ofScheme.obj T₂')
    (sq₂ : IsPullback j₂ π₂ π₂' (AlgSpace.ofScheme.map i₂))
    (pr₂ : IsProperHom π₂.hom) (fl₂ : HoldsViaSome @Flat π₂'.hom)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (ha' : a' ≫ b₂ = b₁)
    (c : X₁ ⟶ X₂) (c' : X₁' ⟶ X₂')
    (hc : j₁ ≫ c' = c ≫ j₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcπ' : c' ≫ π₂' = π₁' ≫ AlgSpace.ofScheme.map a')
    (hcf : c ≫ f₂ = f₁)
    (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf)
    (hk : k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι) :
    let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
    let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
    let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁
        (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)
    let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
      (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)
    ∃ (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj F₂ ⟶ F₁),
      etaleChartCoefficientEvaluationCompatibility q a (i₁ ≫ b₁) (i₂ ≫ b₂)
          c π₁ f₁ hf₁ π₂ f₂ hf₂ J₁ hJ₁ J₂ hJ₂
          ((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
            (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
            (Scheme.Modules.pullback i₁).map k) φ ∧
      (∀ (W : (inverseImageSquareCategory X₁ X₂ c).1)
        (ey : AlgSpace.ofScheme.preimage
            (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
              schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap f₂) =
            schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap f₁))
        (et : AlgSpace.ofScheme.preimage
            (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
              schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap π₂) =
            schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap π₁) ≫ a)
        (D₂ : F₂.obj.obj (op (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W))),
        coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
            (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁
            (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
            (φ.hom.app (op (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W))
              (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app (op W) D₂)) =
          (Scheme.Modules.pullbackCongr ey).inv.app
              (HodgeAtoms.schemeDifferentialPair q).1 ≫
            (Scheme.Modules.pullbackComp
              (AlgSpace.ofScheme.preimage
                (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap f₂))).inv.app
                (HodgeAtoms.schemeDifferentialPair q).1 ≫
            (Scheme.Modules.pullback
              (AlgSpace.ofScheme.preimage
                (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))).map
                (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂
                  (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂
                  (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W) D₂) ≫
            (Scheme.Modules.pullbackComp
              (AlgSpace.ofScheme.preimage
                (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap π₂))).hom.app J₂ ≫
            (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
            (Scheme.Modules.pullbackComp
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap π₁)) a).inv.app J₂ ≫
            (Scheme.Modules.pullback
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap π₁))).map
              ((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
                (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
                (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
                (Scheme.Modules.pullback i₁).map k)) := by
  intro J₁ J₂ hJ₁ hJ₂ F₁ F₂
  let B := inverseImageSquareCategory X₁ X₂ c
  let mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁ :=
    (Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
      (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
      (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
      (Scheme.Modules.pullback i₁).map k
  have hψadd : ∀ (W : B.1) (D E : F₂.obj.obj (op W.obj.right)),
      obstructionCompatiblePsi q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
          hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W (D + E) =
        obstructionCompatiblePsi q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
            hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D +
          obstructionCompatiblePsi q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
            hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W E := by
    intro W D E
    exact obstructionCompatiblePsi_add q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
      hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D E
  have hθadd : ∀ (W : B.1) (D E : F₂.obj.obj (op W.obj.right)),
      obstructionCompatibleThetaComp q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
          hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W (D + E) =
        obstructionCompatibleThetaComp q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
            hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D +
          obstructionCompatibleThetaComp q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
            hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W E := by
    intro W D E
    exact obstructionCompatibleThetaComp_add q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
      hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D E
  let θ : B.2.2.op ⋙ F₂.obj ⟶ B.2.1.op ⋙ F₁.obj :=
    { app := fun X => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun D₂ => obstructionCompatibleThetaComp
            q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂ hcπ hcf J₂ hJ₂ J₁ hJ₁ mm X.unop D₂)
          (fun D E => hθadd X.unop D E)),
      naturality := by
        intro X Y f
        rcases X with ⟨W⟩
        rcases Y with ⟨W'⟩
        ext D
        simp only [Functor.comp_map, Functor.op_map]
        change obstructionCompatibleThetaComp q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
            hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W'
              (F₂.obj.map (f.unop.hom.right.op) D) =
          F₁.obj.map (f.unop.hom.left.op)
            (obstructionCompatibleThetaComp q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
              hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D)
        exact obstructionCompatibleThetaComp_naturality
          q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂ hcπ hcf J₂ hJ₂ J₁ hJ₁ mm f.unop D }
  obtain ⟨φ, hφspec, -⟩ :=
    etaleChartAbelianPullbackData_exists_unique_hom_of_chartUnit X₁ X₂ c θ
  have hφpt : ∀ (W : B.1) (D₂ : F₂.obj.obj (op (B.2.2.obj W))),
      φ.hom.app (op (B.2.1.obj W))
        (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app (op W) D₂) =
        obstructionCompatibleThetaComp q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
          hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D₂ := by
    intro W D₂
    have h3 := congrArg
      (fun η : B.2.2.op ⋙ F₂.obj ⟶ B.2.1.op ⋙ F₁.obj => η.app (op W)) hφspec
    rw [NatTrans.comp_app] at h3
    have h4 := congrArg
      (fun g : F₂.obj.obj (op (B.2.2.obj W)) ⟶ F₁.obj.obj (op (B.2.1.obj W)) => g D₂) h3
    simp only [CategoryTheory.comp_apply] at h4
    exact h4
  refine ⟨φ, ?_, ?_⟩
  · exact obstructionCompatiblePhiOfIdeal_eval q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
      hcπ hcf J₂ hJ₂ J₁ hJ₁ mm φ hφpt
  · intro W ey et D₂
    rw [hφpt W D₂]
    have hsymm : (coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
        (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ (B.2.1.obj W))
          (obstructionCompatibleThetaComp q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
            hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D₂) =
        obstructionCompatiblePsi q i₁ b₁ i₂ b₂ a c π₁ f₁ hf₁ π₂ f₂ hf₂
          hcπ hcf J₂ hJ₂ J₁ hJ₁ mm W D₂ := by
      have hT := obstructionCompatibleThetaComp_def (q := q) (i₁ := i₁) (b₁ := b₁)
        (i₂ := i₂) (b₂ := b₂) (a := a) (c := c)
        (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
        (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁)
        (mm := mm) (W := W) (D₂ := D₂)
      exact (congrArg (fun m =>
        (coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
          (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ (B.2.1.obj W)) m) hT).trans
        (AddEquiv.apply_symm_apply
          (coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
            (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ (B.2.1.obj W)) _)
    rw [hsymm]
    exact (obstructionCompatiblePsi_def (q := q) (i₁ := i₁) (b₁ := b₁)
        (i₂ := i₂) (b₂ := b₂) (a := a) (c := c)
        (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
        (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁)
        (mm := mm) (W := W) (D₂ := D₂)).trans (by rfl)
@[blueprint "obstruction_compatible_coefficient_map"]
theorem obstructionCompatibleCoefficientMap
    {R : Type u} [CommRing R] {Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q]
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (b₁ : T₁' ⟶ Spec (CommRingCat.of R)) (b₂ : T₂' ⟶ Spec (CommRingCat.of R))
    {X₁ X₁' X₂ X₂' : AlgSpace.{u}}
    (j₁ : X₁ ⟶ X₁') (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₁' : X₁' ⟶ AlgSpace.ofScheme.obj T₁')
    (sq₁ : IsPullback j₁ π₁ π₁' (AlgSpace.ofScheme.map i₁))
    (pr₁ : IsProperHom π₁.hom) (fl₁ : HoldsViaSome @Flat π₁'.hom)
    (j₂ : X₂ ⟶ X₂') (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₂' : X₂' ⟶ AlgSpace.ofScheme.obj T₂')
    (sq₂ : IsPullback j₂ π₂ π₂' (AlgSpace.ofScheme.map i₂))
    (pr₂ : IsProperHom π₂.hom) (fl₂ : HoldsViaSome @Flat π₂'.hom)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (ha' : a' ≫ b₂ = b₁)
    (c : X₁ ⟶ X₂) (c' : X₁' ⟶ X₂')
    (hc : j₁ ≫ c' = c ≫ j₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcπ' : c' ≫ π₂' = π₁' ≫ AlgSpace.ofScheme.map a')
    (hcf : c ≫ f₂ = f₁) :
    let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
    let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
    let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁
        (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)
    let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
      (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)
    ∃ (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf)
      (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj F₂ ⟶ F₁),
      k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι ∧
      etaleChartCoefficientEvaluationCompatibility q a (i₁ ≫ b₁) (i₂ ≫ b₂)
          c π₁ f₁ hf₁ π₂ f₂ hf₂ J₁ hJ₁ J₂ hJ₂
          ((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
            (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
            (Scheme.Modules.pullback i₁).map k) φ ∧
      (∀ (W : (inverseImageSquareCategory X₁ X₂ c).1)
        (ey : AlgSpace.ofScheme.preimage
            (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
              schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap f₂) =
            schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap f₁))
        (et : AlgSpace.ofScheme.preimage
            (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
              schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap π₂) =
            schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap π₁) ≫ a)
        (D₂ : F₂.obj.obj (op (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W))),
        coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
            (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁
            (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
            (φ.hom.app (op (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W))
              (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app (op W) D₂)) =
          (Scheme.Modules.pullbackCongr ey).inv.app
              (HodgeAtoms.schemeDifferentialPair q).1 ≫
            (Scheme.Modules.pullbackComp
              (AlgSpace.ofScheme.preimage
                (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap f₂))).inv.app
                (HodgeAtoms.schemeDifferentialPair q).1 ≫
            (Scheme.Modules.pullback
              (AlgSpace.ofScheme.preimage
                (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))).map
                (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂
                  (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂
                  (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W) D₂) ≫
            (Scheme.Modules.pullbackComp
              (AlgSpace.ofScheme.preimage
                (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.2).obj W)
                (algebraicSpaceStackMap π₂))).hom.app J₂ ≫
            (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
            (Scheme.Modules.pullbackComp
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap π₁)) a).inv.app J₂ ≫
            (Scheme.Modules.pullback
              (schemeChartToBase (((inverseImageSquareCategory X₁ X₂ c).2.1).obj W)
                (algebraicSpaceStackMap π₁))).map
              ((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
                (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
                (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
                (Scheme.Modules.pullback i₁).map k)) := by
  obtain ⟨k, hk⟩ := obstructionCompatibleIdealMap i₁ hi₁ i₂ hi₂ a a' ha
  obtain ⟨φ, hEval, hChart⟩ :=
    obstructionCompatiblePhiOfIdeal q i₁ hi₁ i₂ hi₂ b₁ b₂
      j₁ π₁ π₁' sq₁ pr₁ fl₁ j₂ π₂ π₂' sq₂ pr₂ fl₂
      f₁ hf₁ f₂ hf₂ a a' ha ha' c c' hc hcπ hcπ' hcf k hk
  exact ⟨k, φ, hk, hEval, hChart⟩

end HodgeAtoms.Stack
