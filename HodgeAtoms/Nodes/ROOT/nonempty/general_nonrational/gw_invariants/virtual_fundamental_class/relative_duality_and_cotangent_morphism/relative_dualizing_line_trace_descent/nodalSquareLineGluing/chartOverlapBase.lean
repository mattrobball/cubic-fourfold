module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The étale module pullback two-cell comparison along the identity 2-cell is the identity. -/
theorem etaleModuleTwoIso_refl {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    etaleModuleTwoIso (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f) hX hY = Iso.refl _ := by
  rw [etaleModuleTwoIso_eq]
  have hring : etaleRingedToposTwoCellIso hX hY
        (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f) =
      Sheaf.RingedToposMorphism.Iso.refl (inducedEtaleRingedToposMorphism f hX hY) := by
    apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
    exact etaleRingedToposTwoCellIso_eqToIso_alpha hX hY rfl
  rw [hring]
  exact Sheaf.modulePullback_coherence.1 (inducedEtaleRingedToposMorphism f hX hY)

/-- Compatibility of the derived triangle comparison with the degree-`(-1)` single-complex
pullback comparison and the ordinary étale module triangle isomorphism. -/
theorem dmEtaleDerivedTriangleComparison_single
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (h : StackInGroupoids.Hom Z X) (κ : Cell(Z, X; g.vcomp f, h))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (M : Mod[X]) :
    (dmEtaleDerivedTriangleComparison f g h κ hY hX hZ).hom.app ((Shift[X]).obj M) ≫
      ringedToposSinglePullbackComparison E[h, hX, hZ] (-1) M =
    (L(E[g, hY, hZ])).map (ringedToposSinglePullbackComparison E[f, hX, hY] (-1) M) ≫
      ringedToposSinglePullbackComparison E[g, hY, hZ] (-1) ((P(E[f, hX, hY])).obj M) ≫
      (Shift[Z]).map (((etaleModuleCompIso f g hX hY hZ).symm ≪≫
        etaleModuleTwoIso κ hX hZ).hom.app M) := by
  let φf := E[f, hX, hY]
  let φg := E[g, hY, hZ]
  let φc := RingedToposMorphism.comp φf φg
  let φgf := E[g.vcomp f, hX, hZ]
  let φh := E[h, hX, hZ]
  letI : (Sheaf.modulePullback (Oet[X]) (Oet[Y]) φf).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Y]) φf).choose
  letI : ((Sheaf.modulePullback (Oet[X]) (Oet[Y]) φf).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Y]) φf).choose_spec.2
  letI : (Sheaf.modulePullback (Oet[Y]) (Oet[Z]) φg).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[Y]) (Oet[Z]) φg).choose
  letI : ((Sheaf.modulePullback (Oet[Y]) (Oet[Z]) φg).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[Y]) (Oet[Z]) φg).choose_spec.2
  letI : (Sheaf.modulePullback (Oet[X]) (Oet[Z]) φc).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Z]) φc).choose
  letI : ((Sheaf.modulePullback (Oet[X]) (Oet[Z]) φc).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Z]) φc).choose_spec.2
  letI : (Sheaf.modulePullback (Oet[X]) (Oet[Z]) φgf).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Z]) φgf).choose
  letI : ((Sheaf.modulePullback (Oet[X]) (Oet[Z]) φgf).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Z]) φgf).choose_spec.2
  letI : (Sheaf.modulePullback (Oet[X]) (Oet[Z]) φh).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Z]) φh).choose
  letI : ((Sheaf.modulePullback (Oet[X]) (Oet[Z]) φh).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[Z]) φh).choose_spec.2
  have htwo :
      (dmEtaleDerivedTwoMorphism hX hZ κ).hom.app ((Shift[X]).obj M) ≫
        ringedToposSinglePullbackComparison φh (-1) M =
      ringedToposSinglePullbackComparison φgf (-1) M ≫
        (Shift[Z]).map ((etaleModuleTwoIso κ hX hZ).hom.app M) := by
    have hraw := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
      (etaleRingedToposTwoCellIso hX hZ κ) (-1) M (𝟙 ((P(φh)).obj M))
    have hraw' :
        (dmEtaleDerivedTwoMorphism hX hZ κ).hom.app ((Shift[X]).obj M) ≫
          ringedToposSinglePullbackComparison φh (-1) M ≫
            (Shift[Z]).map (𝟙 ((P(φh)).obj M)) =
        ringedToposSinglePullbackComparison φgf (-1) M ≫
          (Shift[Z]).map ((etaleModuleTwoIso κ hX hZ).hom.app M ≫ 𝟙 ((P(φh)).obj M)) := by
      rw [dmEtaleDerivedTwoMorphism_eq hX hZ κ, etaleModuleTwoIso_eq κ hX hZ]
      exact hraw
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at hraw'
    exact hraw'
  have hcomp :
      (dmDerivedPullbackCompIso f g hX hY hZ).hom.app ((Shift[X]).obj M) ≫
        (L(φg)).map (ringedToposSinglePullbackComparison φf (-1) M) ≫
        ringedToposSinglePullbackComparison φg (-1) ((P(φf)).obj M) =
      ringedToposSinglePullbackComparison φgf (-1) M ≫
        (Shift[Z]).map ((etaleModuleCompIso f g hX hY hZ).hom.app M) := by
    have htwoE := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
      (etaleRingedToposCompositionIso f g hX hY hZ) (-1) M
      ((Sheaf.modulePullbackCompIso φf φg).hom.app M)
    have h1 := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_comp
      φf φg (-1) M
      (𝟙 (((Sheaf.modulePullback (Oet[X]) (Oet[Y]) φf) ⋙
        (Sheaf.modulePullback (Oet[Y]) (Oet[Z]) φg)).obj M))
    have hL :
        ringedToposSinglePullbackComparison (φf.comp φg) (-1) M ≫
          (Shift[Z]).map ((Sheaf.modulePullbackCompIso φf φg).hom.app M ≫
            𝟙 (((Sheaf.modulePullback (Oet[X]) (Oet[Y]) φf) ⋙
              (Sheaf.modulePullback (Oet[Y]) (Oet[Z]) φg)).obj M)) =
        ringedToposSinglePullbackComparison (φf.comp φg) (-1) M ≫
          (Shift[Z]).map ((Sheaf.modulePullbackCompIso φf φg).hom.app M) := by
      rw [Category.comp_id]
    have hR :
        ringedToposSinglePullbackComparison φg (-1) ((P(φf)).obj M) ≫
          (Shift[Z]).map (𝟙 (((Sheaf.modulePullback (Oet[X]) (Oet[Y]) φf) ⋙
            (Sheaf.modulePullback (Oet[Y]) (Oet[Z]) φg)).obj M)) =
        ringedToposSinglePullbackComparison φg (-1) ((P(φf)).obj M) :=
      (congrArg (_ ≫ ·) ((Shift[Z]).map_id _)).trans (Category.comp_id _)
    have hcompE :
        ringedToposSinglePullbackComparison (φf.comp φg) (-1) M ≫
          (Shift[Z]).map ((Sheaf.modulePullbackCompIso φf φg).hom.app M) =
        (Sheaf.totalPullbackCompositionComparison.{u + 1} φf φg).hom.app ((Shift[X]).obj M) ≫
          (L(φg)).map (ringedToposSinglePullbackComparison φf (-1) M) ≫
          ringedToposSinglePullbackComparison φg (-1) ((P(φf)).obj M) :=
      hL.symm.trans (h1.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hR)))
    rw [dmDerivedPullbackCompIso_eq f g hX hY hZ]
    rw [show (Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
          (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫
        Sheaf.totalPullbackCompositionComparison.{u + 1} φf φg).hom.app ((Shift[X]).obj M) =
        (Sheaf.totalPullbackTwoMorphismComparison.{u + 1}
          (etaleRingedToposCompositionIso f g hX hY hZ)).hom.app ((Shift[X]).obj M) ≫
        (Sheaf.totalPullbackCompositionComparison.{u + 1} φf φg).hom.app ((Shift[X]).obj M) from rfl]
    rw [Category.assoc, ← hcompE, htwoE, etaleModuleCompIso_eq f g hX hY hZ]
    rfl
  have htri : dmEtaleDerivedTriangleComparison f g h κ hY hX hZ =
      (dmDerivedPullbackCompIso f g hX hY hZ).symm ≪≫ dmEtaleDerivedTwoMorphism hX hZ κ := by
    rw [dmEtaleDerivedTriangleComparison_eq,
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec.2.2.2.2.2.2.2 hX hY hZ f g]
  rw [htri]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  apply (cancel_epi ((dmDerivedPullbackCompIso f g hX hY hZ).hom.app ((Shift[X]).obj M))).mp
  calc
    (dmDerivedPullbackCompIso f g hX hY hZ).hom.app ((Shift[X]).obj M) ≫
        (dmDerivedPullbackCompIso f g hX hY hZ).inv.app ((Shift[X]).obj M) ≫
        (dmEtaleDerivedTwoMorphism hX hZ κ).hom.app ((Shift[X]).obj M) ≫
        ringedToposSinglePullbackComparison φh (-1) M
      = (dmEtaleDerivedTwoMorphism hX hZ κ).hom.app ((Shift[X]).obj M) ≫
          ringedToposSinglePullbackComparison φh (-1) M := by
        rw [Iso.hom_inv_id_app_assoc]
    _ = ringedToposSinglePullbackComparison φgf (-1) M ≫
          (Shift[Z]).map ((etaleModuleTwoIso κ hX hZ).hom.app M) := htwo
    _ = (ringedToposSinglePullbackComparison φgf (-1) M ≫
          (Shift[Z]).map ((etaleModuleCompIso f g hX hY hZ).hom.app M)) ≫
          (Shift[Z]).map ((etaleModuleCompIso f g hX hY hZ).inv.app M ≫
            (etaleModuleTwoIso κ hX hZ).hom.app M) := by
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app_assoc]
    _ = ((dmDerivedPullbackCompIso f g hX hY hZ).hom.app ((Shift[X]).obj M) ≫
          (L(φg)).map (ringedToposSinglePullbackComparison φf (-1) M) ≫
          ringedToposSinglePullbackComparison φg (-1) ((P(φf)).obj M)) ≫
          (Shift[Z]).map ((etaleModuleCompIso f g hX hY hZ).inv.app M ≫
            (etaleModuleTwoIso κ hX hZ).hom.app M) := by
        rw [hcomp]
    _ = _ := by
        simp only [Category.assoc]
        rfl

/-- Pasting equation relating `etaleModuleCompIso` on a target chart and its refinement
with the corresponding triangle isomorphisms on the source and target stacks. -/
theorem nodalSquareLine_pasted_comp
    {X Y Z₁ Z₂ : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ₁ : IsDeligneMumford Z₁) (hZ₂ : IsDeligneMumford Z₂)
    (k : StackInGroupoids.Hom Y X)
    (w : StackInGroupoids.Hom Z₁ Y)
    (v : StackInGroupoids.Hom Z₂ Y)
    (u : StackInGroupoids.Hom Z₂ Z₁)
    (γ : Cell(Z₂, Y; u.vcomp w, v)) (M : Mod[X]) :
    (((etaleModuleCompIso (w.vcomp k) u hX hZ₁ hZ₂).symm ≪≫
        etaleModuleTwoIso
          ((Pseudofunctor.StrongTrans.associator u w k).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ k) hX hZ₂).hom.app M) ≫
      (etaleModuleCompIso k v hX hY hZ₂).hom.app M =
    (P(E[u, hZ₁, hZ₂])).map ((etaleModuleCompIso k w hX hY hZ₁).hom.app M) ≫
      (((etaleModuleCompIso w u hY hZ₁ hZ₂).symm ≪≫
        etaleModuleTwoIso γ hY hZ₂).hom.app ((P(E[k, hX, hY])).obj M)) := by
  let cc : Cell(Z₂, X; u.vcomp (w.vcomp k), v.vcomp k) :=
    (Pseudofunctor.StrongTrans.associator u w k).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ k
  let idW : Cell(Z₁, X; w.vcomp k, w.vcomp k) :=
    @Iso.refl _ Pseudofunctor.StrongTrans.homCategory (w.vcomp k)
  let idV : Cell(Z₂, X; v.vcomp k, v.vcomp k) :=
    @Iso.refl _ Pseudofunctor.StrongTrans.homCategory (v.vcomp k)
  have hpaste_cond :
      idV ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ.symm k ≪≫
        Pseudofunctor.StrongTrans.associator u w k =
      cc.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u idW := by
    apply Iso.ext
    simp only [cc, idV, idW, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeft_id, Category.id_comp,
      Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerRightIso_inv, Category.assoc]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  have hpaste := HodgeAtoms.Stack.etalePullbackCell_paste hX hY hZ₁ hZ₂
    k w idW u γ.symm cc.symm idV hpaste_cond M
  have htwo_symm : ∀ {A B : StackInGroupoids.{u}} (hA : IsDeligneMumford A)
      (hB : IsDeligneMumford B) {m₁ m₂ : StackInGroupoids.Hom B A} (δ : Cell(B, A; m₁, m₂)),
      (etaleModuleTwoIso δ.symm hA hB).hom = (etaleModuleTwoIso δ hA hB).inv := by
    intro A B hA hB m₁ m₂ δ
    have h1 : etaleModuleTwoIso (δ ≪≫ δ.symm) hA hB =
        etaleModuleTwoIso δ hA hB ≪≫ etaleModuleTwoIso δ.symm hA hB := by
      rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq, etaleModuleTwoIso_eq,
        etaleRingedToposTwoCellIso_trans]
      exact Sheaf.modulePullback_coherence.2.1
        (etaleRingedToposTwoCellIso hA hB δ) (etaleRingedToposTwoCellIso hA hB δ.symm)
    rw [Iso.self_symm_id, etaleModuleTwoIso_refl] at h1
    have h2 : (etaleModuleTwoIso δ hA hB).hom ≫ (etaleModuleTwoIso δ.symm hA hB).hom = 𝟙 _ := by
      have h3 := congrArg Iso.hom h1.symm
      simpa only [Iso.trans_hom, Iso.refl_hom] using h3
    exact (cancel_epi (etaleModuleTwoIso δ hA hB).hom).mp (h2.trans (Iso.hom_inv_id _).symm)
  rw [HodgeAtoms.Stack.etalePullbackCell_hom_app, HodgeAtoms.Stack.etalePullbackCell_hom_app,
    HodgeAtoms.Stack.etalePullbackCell_hom_app, HodgeAtoms.Stack.etalePullbackCell_hom_app] at hpaste
  dsimp only [HodgeAtoms.Stack.etalePullback] at hpaste
  unfold HodgeAtoms.dmModulePullback at hpaste
  rw [HodgeAtoms.etalePullbackTwoIso_eq, HodgeAtoms.etalePullbackTwoIso_eq,
    HodgeAtoms.etalePullbackTwoIso_eq, HodgeAtoms.etalePullbackTwoIso_eq,
    ← etaleModuleTwoIso_eq, ← etaleModuleTwoIso_eq, ← etaleModuleTwoIso_eq,
    ← etaleModuleTwoIso_eq] at hpaste
  dsimp only [idV, idW] at hpaste
  rw [etaleModuleTwoIso_refl, etaleModuleTwoIso_refl, htwo_symm, htwo_symm] at hpaste
  simp only [Iso.refl_hom, NatTrans.id_app, Category.id_comp] at hpaste
  let triX := (etaleModuleCompIso (w.vcomp k) u hX hZ₁ hZ₂).symm ≪≫
    etaleModuleTwoIso cc hX hZ₂
  let triY := (etaleModuleCompIso w u hY hZ₁ hZ₂).symm ≪≫
    etaleModuleTwoIso γ hY hZ₂
  have h1 : (etaleModuleCompIso k v hX hY hZ₂).hom.app M ≫
        triY.inv.app ((P(E[k, hX, hY])).obj M) =
      triX.inv.app M ≫
        (P(E[u, hZ₁, hZ₂])).map ((etaleModuleCompIso k w hX hY hZ₁).hom.app M) := by
    simpa only [triX, triY, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app] using hpaste
  calc
    triX.hom.app M ≫ (etaleModuleCompIso k v hX hY hZ₂).hom.app M
      = triX.hom.app M ≫
          ((etaleModuleCompIso k v hX hY hZ₂).hom.app M ≫
            triY.inv.app ((P(E[k, hX, hY])).obj M)) ≫
          triY.hom.app ((P(E[k, hX, hY])).obj M) := by
        rw [Category.assoc ((etaleModuleCompIso k v hX hY hZ₂).hom.app M),
          Iso.inv_hom_id_app]
        exact congrArg (triX.hom.app M ≫ ·)
          (Category.comp_id ((etaleModuleCompIso k v hX hY hZ₂).hom.app M)).symm
    _ = triX.hom.app M ≫
          (triX.inv.app M ≫
            (P(E[u, hZ₁, hZ₂])).map ((etaleModuleCompIso k w hX hY hZ₁).hom.app M)) ≫
          triY.hom.app ((P(E[k, hX, hY])).obj M) := by rw [h1]
    _ = _ := by rw [← Category.assoc, Iso.hom_inv_id_app_assoc]

end HodgeAtoms
