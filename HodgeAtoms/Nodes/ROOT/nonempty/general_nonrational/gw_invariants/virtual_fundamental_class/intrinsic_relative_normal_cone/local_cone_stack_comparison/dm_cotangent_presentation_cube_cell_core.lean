module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cech_square_augmentation_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cech_square_augmentation_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.cell_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_eq_transport_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Opposite SimplicialSpaceEtaleSite
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SM" => HodgeAtoms.Stack.ofPresheafHom
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

def ringedIsoOfEq {D' D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {p₁ p₂ : D' ⟶ D} (h : p₁ = p₂) :
    RingedToposMorphism.Iso (Ringed p₁) (Ringed p₂) :=
  h ▸ RingedToposMorphism.Iso.refl (Ringed p₁)

private theorem ringedIsoOfEq_alpha {D' D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {p₁ p₂ : D' ⟶ D} (h : p₁ = p₂) :
    (ringedIsoOfEq h).toGeometricIso.alpha =
      eqToIso (congrArg (fun p => (Ringed p).geometric.L) h) := by
  subst h
  exact (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1

private theorem ringedIsoOfEq_beta {D' D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {p₁ p₂ : D' ⟶ D} (h : p₁ = p₂) :
    (ringedIsoOfEq h).toGeometricIso.beta =
      eqToIso (congrArg (fun p => (Ringed p).geometric.R) h) := by
  subst h
  apply Iso.ext
  rw [geometricIso_beta_eq_conjugate]
  have hα : (ringedIsoOfEq (rfl : p₁ = p₁)).toGeometricIso.alpha = Iso.refl _ :=
    ringedIsoOfEq_alpha rfl
  rw [hα]
  simp [CategoryTheory.conjugateIsoEquiv]

theorem ringedIsoOfEq_whiskerLeft_alpha
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u + 1}}
    {D' D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {p₁ p₂ : D' ⟶ D} (h : p₁ = p₂)
    (ε : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf D)) :
    Functor.isoWhiskerLeft ε.geometric.L (ringedIsoOfEq h).toGeometricIso.alpha =
      eqToIso (congrArg (fun p => (ε.comp (Ringed p)).geometric.L) h) := by
  subst h
  rw [ringedIsoOfEq_alpha]
  ext X
  simp
  rfl

private theorem ringedIsoOfEq_symm_alpha {D' D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {p₁ p₂ : D' ⟶ D} (h : p₁ = p₂) :
    (ringedToposIsoSymm (ringedIsoOfEq h)).toGeometricIso.alpha =
      eqToIso (congrArg (fun p => (Ringed p).geometric.L) h.symm) := by
  subst h
  rw [ringedToposIsoSymm_alpha, ringedIsoOfEq_alpha]
  rfl

theorem eqToIso_comp_inv_app
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u + 1}}
    {D' D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {p₁ p₂ : D' ⟶ D} (h : p₁ = p₂)
    (ε : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf D))
    (F : Sheaf J (Type (u + 1))) :
    (eqToIso (congrArg (fun p => (ε.comp (Ringed p)).geometric.L) h.symm)).inv.app F =
      (eqToIso (congrArg (fun p => (Ringed p).geometric.L) h)).hom.app (ε.geometric.L.obj F) := by
  subst h; rfl

private theorem bicat_cube_cancel_core {B : Type*} [Bicategory B]
    {u1 u2 v1 v2 x1 x2 s1 s2 : B}
    {m : u2 ⟶ v1} {k : u2 ⟶ u1} {p : u1 ⟶ v1} {q : u2 ⟶ v2} {l : v2 ⟶ v1}
    {baseA : v1 ⟶ s1} {srcA : u1 ⟶ x1} {f₁ : x1 ⟶ s1}
    {srcB : u2 ⟶ x2} {g : x2 ⟶ x1} {baseB : v2 ⟶ s2} {f₂ : x2 ⟶ s2} {h : s2 ⟶ s1}
    (sL : m ≅ k ≫ p) (sR : m ≅ q ≫ l) (dIso : q ≫ l ≅ k ≫ p)
    (chartA : p ≫ baseA ≅ srcA ≫ f₁)
    (srcP : k ≫ srcA ≅ srcB ≫ g)
    (baseP : l ≫ baseA ≅ baseB ≫ h)
    (chartB : q ≫ baseB ≅ srcB ≫ f₂)
    (eIso : g ≫ f₁ ≅ f₂ ≫ h)
    (hsLd : sL ≪≫ dIso.symm = sR)
    (hcoh :
      let acrossSource : (k ≫ srcA) ≫ f₁ ≅ (srcB ≫ g) ≫ f₁ :=
        Bicategory.whiskerRightIso srcP f₁
      let a₁ : (srcB ≫ g) ≫ f₁ ≅ srcB ≫ (g ≫ f₁) := Bicategory.associator srcB g f₁
      let a₂ : srcB ≫ (g ≫ f₁) ≅ srcB ≫ (f₂ ≫ h) := Bicategory.whiskerLeftIso srcB eIso
      let a₃ : (srcB ≫ f₂) ≫ h ≅ srcB ≫ (f₂ ≫ h) := Bicategory.associator srcB f₂ h
      let acrossStack := (a₁.trans a₂).trans a₃.symm
      let acrossPrime : (srcB ≫ f₂) ≫ h ≅ (q ≫ baseB) ≫ h :=
        Bicategory.whiskerRightIso chartB.symm h
      let b₁ : (q ≫ baseB) ≫ h ≅ q ≫ (baseB ≫ h) := Bicategory.associator q baseB h
      let b₂ : q ≫ (l ≫ baseA) ≅ q ≫ (baseB ≫ h) := Bicategory.whiskerLeftIso q baseP
      let b₃ : (q ≫ l) ≫ baseA ≅ q ≫ (l ≫ baseA) := Bicategory.associator q l baseA
      let acrossBase := (b₁.trans b₂.symm).trans b₃.symm
      let acrossChart : (q ≫ l) ≫ baseA ≅ (k ≫ p) ≫ baseA :=
        Bicategory.whiskerRightIso dIso baseA
      let c₁ : (k ≫ srcA) ≫ f₁ ≅ k ≫ (srcA ≫ f₁) := Bicategory.associator k srcA f₁
      let c₂ : k ≫ (p ≫ baseA) ≅ k ≫ (srcA ≫ f₁) := Bicategory.whiskerLeftIso k chartA
      let c₃ : (k ≫ p) ≫ baseA ≅ k ≫ (p ≫ baseA) := Bicategory.associator k p baseA
      let direct := (c₁.trans c₂.symm).trans c₃.symm
      (((acrossSource.trans acrossStack).trans acrossPrime).trans acrossBase).trans acrossChart =
        direct) :
    let cL : m ≫ baseA ≅ srcB ≫ g ≫ f₁ :=
      ((((Bicategory.whiskerRightIso sL baseA ≪≫ (α_ _ _ _)) ≪≫
        Bicategory.whiskerLeftIso k chartA) ≪≫
        (α_ _ _ _).symm) ≪≫ Bicategory.whiskerRightIso srcP f₁) ≪≫ (α_ _ _ _)
    let cR : m ≫ baseA ≅ srcB ≫ f₂ ≫ h :=
      ((((Bicategory.whiskerRightIso sR baseA ≪≫ (α_ _ _ _)) ≪≫
        Bicategory.whiskerLeftIso q baseP) ≪≫
        (α_ _ _ _).symm) ≪≫ Bicategory.whiskerRightIso chartB h) ≪≫ (α_ _ _ _)
    cL ≪≫ Bicategory.whiskerLeftIso srcB eIso = cR := by
  intro cL cR
  apply Iso.ext
  have hcoh_hom := congrArg Iso.hom hcoh
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Category.assoc] at hcoh_hom
  have hL : (cL ≪≫ Bicategory.whiskerLeftIso srcB eIso).hom =
      (sL.hom ▷ baseA) ≫
      ((α_ k p baseA).hom ≫ (k ◁ chartA.hom) ≫ (α_ k srcA f₁).inv) ≫
      (srcP.hom ▷ f₁) ≫ (α_ srcB g f₁).hom ≫ (srcB ◁ eIso.hom) := by
    simp only [cL, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.assoc]
  have hR : cR.hom =
      (sR.hom ▷ baseA) ≫
      (α_ q l baseA).hom ≫ (q ◁ baseP.hom) ≫ (α_ q baseB h).inv ≫
      (chartB.hom ▷ h) ≫ (α_ srcB f₂ h).hom := by
    simp only [cR, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.assoc]
  rw [hL, hR]
  let direct : (k ≫ srcA) ≫ f₁ ≅ (k ≫ p) ≫ baseA :=
    ((α_ k srcA f₁).trans (Bicategory.whiskerLeftIso k chartA.symm)).trans
      (α_ k p baseA).symm
  let tail : (srcB ≫ (f₂ ≫ h)) ≅ (k ≫ p) ≫ baseA :=
    (α_ srcB f₂ h).symm ≪≫
      (Bicategory.whiskerRightIso chartB.symm h) ≪≫
      (α_ q baseB h) ≪≫
      (Bicategory.whiskerLeftIso q baseP.symm) ≪≫
      (α_ q l baseA).symm ≪≫
      (Bicategory.whiskerRightIso dIso baseA)
  have hcoh' :
      ((srcP.hom ▷ f₁) ≫ (α_ srcB g f₁).hom ≫ (srcB ◁ eIso.hom)) ≫ tail.hom =
        direct.hom := by
    simpa only [direct, tail, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv, Category.assoc] using hcoh_hom
  have hinv : direct.inv ≫ ((srcP.hom ▷ f₁) ≫ (α_ srcB g f₁).hom ≫ (srcB ◁ eIso.hom)) =
      tail.inv := by
    apply (cancel_mono tail.hom).mp
    rw [Category.assoc, hcoh', Iso.inv_hom_id, Iso.inv_hom_id]
  have hmid :
      ((α_ k p baseA).hom ≫ (k ◁ chartA.hom) ≫ (α_ k srcA f₁).inv) ≫
        (srcP.hom ▷ f₁) ≫ (α_ srcB g f₁).hom ≫ (srcB ◁ eIso.hom) =
      (dIso.inv ▷ baseA) ≫ (α_ q l baseA).hom ≫ (q ◁ baseP.hom) ≫
        (α_ q baseB h).inv ≫ (chartB.hom ▷ h) ≫ (α_ srcB f₂ h).hom := by
    simpa only [direct, tail, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv, Category.assoc] using hinv
  have hsLdhom : sL.hom ≫ dIso.inv = sR.hom := congrArg Iso.hom hsLd
  rw [hmid, ← Category.assoc, ← Bicategory.comp_whiskerRight, hsLdhom]

set_option cleanup.letToHave false in
theorem dmCotangentPresentationMap_hcLR
    {X₁ S₁ X₂ S₂ : StackInGroupoids.{u}}
    {f₁ : X₁.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
    {f₂ : X₂.toSchPseudofunctor ⟶ S₂.toSchPseudofunctor}
    {g : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor}
    {h : S₂.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
    {e : g ≫ f₁ ≅ f₂ ≫ h}
    {A₁ : RelativeDmCotangentPresentation f₁} {B : RelativeDmCotangentPresentation f₂}
    (P : RelativeDmCotangentPresentationMap A₁ B g h e) :
    let m : B.source.U ⟶ A₁.base.U := P.sourceMap ≫ A₁.chartMap
    let sL : SM (yoneda.map m) ≅ SM (yoneda.map P.sourceMap) ≫ SM (yoneda.map A₁.chartMap) :=
      eqToIso (congrArg SM (yoneda.map_comp P.sourceMap A₁.chartMap)) ≪≫
        Pseudofunctor.ofPresheafMapComp (yoneda.map P.sourceMap) (yoneda.map A₁.chartMap)
    let hcomp_R : yoneda.map m = yoneda.map B.chartMap ≫ yoneda.map P.baseMap := by
      dsimp only [m]
      rw [P.chartsComm, yoneda.map_comp]
    let sR : SM (yoneda.map m) ≅ SM (yoneda.map B.chartMap) ≫ SM (yoneda.map P.baseMap) :=
      eqToIso (congrArg SM hcomp_R) ≪≫
        Pseudofunctor.ofPresheafMapComp (yoneda.map B.chartMap) (yoneda.map P.baseMap)
    let cL : SM (yoneda.map m) ≫ A₁.base.map ≅ B.source.map ≫ g ≫ f₁ :=
      ((((Bicategory.whiskerRightIso sL A₁.base.map ≪≫ (α_ _ _ _)) ≪≫
        Bicategory.whiskerLeftIso (SM (yoneda.map P.sourceMap)) A₁.chartComm) ≪≫
        (α_ _ _ _).symm) ≪≫ Bicategory.whiskerRightIso P.sourceComm f₁) ≪≫ (α_ _ _ _)
    let cR : SM (yoneda.map m) ≫ A₁.base.map ≅ B.source.map ≫ f₂ ≫ h :=
      ((((Bicategory.whiskerRightIso sR A₁.base.map ≪≫ (α_ _ _ _)) ≪≫
        Bicategory.whiskerLeftIso (SM (yoneda.map B.chartMap)) P.baseComm) ≪≫
        (α_ _ _ _).symm) ≪≫ Bicategory.whiskerRightIso B.chartComm h) ≪≫ (α_ _ _ _)
    cL ≪≫ Bicategory.whiskerLeftIso B.source.map e = cR := by
  intro m sL hcomp_R sR cL cR
  let chartCell : yoneda.map B.chartMap ≫ yoneda.map P.baseMap =
      yoneda.map P.sourceMap ≫ yoneda.map A₁.chartMap := by
    simp only [← Functor.map_comp, P.chartsComm]
  let d : SM (yoneda.map B.chartMap) ≫ SM (yoneda.map P.baseMap) ≅
      SM (yoneda.map P.sourceMap) ≫ SM (yoneda.map A₁.chartMap) :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map B.chartMap) (yoneda.map P.baseMap)).symm ≪≫
      eqToIso (congrArg SM chartCell) ≪≫
      Pseudofunctor.ofPresheafMapComp (yoneda.map P.sourceMap) (yoneda.map A₁.chartMap)
  have hsRd : sR ≪≫ d = sL := by
    apply Iso.ext
    simp only [sR, sL, d, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
      eqToIso.hom]
    rw [← Category.assoc, eqToHom_trans]
  have hsLd : sL ≪≫ d.symm = sR := by
    rw [← hsRd, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  exact bicat_cube_cancel_core sL sR d A₁.chartComm P.sourceComm P.baseComm B.chartComm e
    hsLd P.coherent

theorem dmCotangentPresentationCubeCell_dP_alpha
    {D₁ D₂ D₃ D₄ : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {d₁ : D₂ ⟶ D₁} {p : D₄ ⟶ D₂} {q : D₃ ⟶ D₁} {d₂ : D₄ ⟶ D₃} {pL pR : D₄ ⟶ D₁}
    (hpL : pL = p ≫ d₁) (hpR : pR = d₂ ≫ q) (hpLR : pL = pR) (hcomm : p ≫ d₁ = d₂ ≫ q)
    (σL : RingedToposMorphism.Iso (Ringed pL) ((Ringed d₁).comp (Ringed p)))
    (σR : RingedToposMorphism.Iso (Ringed pR) ((Ringed q).comp (Ringed d₂)))
    (d_P : RingedToposMorphism.Iso ((Ringed d₁).comp (Ringed p)) ((Ringed q).comp (Ringed d₂)))
    {isoL : (Ringed (p ≫ d₁)).geometric.R ≅ ((Ringed d₁).comp (Ringed p)).geometric.R}
    {isoR : (Ringed (d₂ ≫ q)).geometric.R ≅ ((Ringed q).comp (Ringed d₂)).geometric.R}
    (hσL : σL.toGeometricIso.beta =
      eqToIso (congrArg (fun a => (Ringed a).geometric.R) hpL) ≪≫ isoL)
    (hσR : σR.toGeometricIso.beta =
      eqToIso (congrArg (fun a => (Ringed a).geometric.R) hpR) ≪≫ isoR)
    (hd_beta : d_P.toGeometricIso.beta =
      isoL.symm ≪≫ eqToIso (congrArg (fun a => (Ringed a).geometric.R) hcomm) ≪≫ isoR) :
    d_P.toGeometricIso.alpha =
      σL.toGeometricIso.alpha.symm ≪≫
        eqToIso (congrArg (fun a => (Ringed a).geometric.L) hpLR) ≪≫
        σR.toGeometricIso.alpha := by
  let tLR : RingedToposMorphism.Iso (Ringed pR) (Ringed pL) := ringedIsoOfEq hpLR.symm
  have hsymm_beta : ∀ {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
      {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
      {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
      {M N : RingedToposMorphism R₁ R₂} (i : RingedToposMorphism.Iso M N),
      (ringedToposIsoSymm i).toGeometricIso.beta = i.toGeometricIso.beta.symm := by
    intro _ _ _ _ _ _ _ _ _ _ i
    apply Iso.ext
    rw [geometricIso_beta_eq_conjugate, geometricIso_beta_eq_conjugate, ringedToposIsoSymm_alpha]
    rfl
  have hd_P_eq : d_P = (ringedToposIsoSymm σL).trans ((ringedToposIsoSymm tLR).trans σR) := by
    apply ringedIso_eq_of_beta_hom
    intro Bsh
    have hbeta : d_P.toGeometricIso.beta =
        ((ringedToposIsoSymm σL).trans ((ringedToposIsoSymm tLR).trans σR)).toGeometricIso.beta := by
      rw [ringedIso_trans_beta, ringedIso_trans_beta, hsymm_beta σL, hsymm_beta tLR, hd_beta,
        hσL, hσR, ringedIsoOfEq_beta hpLR.symm]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
        eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc]
    exact congrArg (fun i => i.hom.app Bsh) hbeta
  rw [hd_P_eq, RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
    ringedToposIsoSymm_alpha, ringedIsoOfEq_symm_alpha hpLR.symm]

end HodgeAtoms.Stack
