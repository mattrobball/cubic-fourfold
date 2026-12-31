module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasModuleRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionStructureTranspose

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

/-- Sections of a restricted lisse-étale module over a small-étale chart are
sections over the chart composed with the smooth map. -/
@[blueprint "smooth_restriction_section_equiv"]
def smoothRestrictionSectionEquiv {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X) :
    ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U) ≃
      M.val.obj (op (⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩ : Lisse Z)) := by
  let H := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2
  let c := H.choose
  letI := H.choose_spec.choose
  let objEq := H.choose_spec.choose_spec.choose
  let η := H.choose_spec.choose_spec.choose_spec.2.choose
  have hF := H.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1
  change ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U) ≃ _
  rw [hF]
  change M.val.obj (op (c.obj U)) ≃ _
  exact Equiv.cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) (objEq U))

attribute [local instance] CategoryTheory.uliftCategory

private theorem smoothRestrictionSectionEquiv_apply {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X) (s : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    smoothRestrictionSectionEquiv q hq hX M U s =
      cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W)))
          ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U))
        (cast (congrArg (fun G : SheafOfModules.{u + 1}
            (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
            ↥((G.obj M).val.obj (op U)))
          ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1)) s) := by
  have hc1 := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2
  have ηex := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hc1))).2
  obtain ⟨hηiso, hFeq, hηcomp⟩ := Classical.choose_spec ηex
  have keymprGen : ∀ {α β γ : Type (u + 1)} (h : α = β) (e : β ≃ γ) (s : α),
      Eq.mpr (congrArg (fun X => X ≃ γ) h) e s = e (cast h s) := by
    intro α β γ h e s
    cases h
    rfl
  unfold smoothRestrictionSectionEquiv
  dsimp only
  simp only [id_eq]
  show (Eq.mpr (congrArg (fun X : Type (u + 1) =>
        X ≃ ↥(M.val.obj (op (⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩ : Lisse Z))))
      (congrArg (fun G : SheafOfModules.{u + 1}
          (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
          ↥((G.obj M).val.obj (op U)))
        ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1)))
    (Equiv.cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W)))
      ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U)))) s =
    cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W)))
        ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U))
      (cast (congrArg (fun G : SheafOfModules.{u + 1}
          (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
          ↥((G.obj M).val.obj (op U)))
        hFeq) s)
  rw [keymprGen]
  simp only [Equiv.cast_apply]
  exact congrArg (fun G : SheafOfModules.{u + 1}
    (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
    ↥((G.obj M).val.obj (op U))) hFeq

theorem smoothRestrictionSectionEquiv_add {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X)
    (s t : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    smoothRestrictionSectionEquiv q hq hX M U (s + t) =
      smoothRestrictionSectionEquiv q hq hX M U s +
        smoothRestrictionSectionEquiv q hq hX M U t := by
  have hc1 := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2
  have ηex := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hc1))).2
  obtain ⟨hηiso, hFeq, hηcomp⟩ := Classical.choose_spec ηex
  letI := (Classical.choose_spec hc1).choose
  have keyF : ∀ (G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤
        DifferentialStackModules X)
      (hG : G = SheafOfModules.pushforward.{u + 1}
        ((structureSheafComparison X).hom ≫ Classical.choose ηex))
      (s t : (G.obj M).val.obj (op U)),
      cast (congrArg (fun G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X => ↥((G.obj M).val.obj (op U))) hG) (s + t) =
        cast (congrArg (fun G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X => ↥((G.obj M).val.obj (op U))) hG) s +
          cast (congrArg (fun G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X => ↥((G.obj M).val.obj (op U))) hG) t := by
    intro G hG s t
    subst hG
    rfl
  have keyO : ∀ (W : Lisse Z) (e : (Classical.choose hc1).obj U = W)
      (s t : ↥(M.val.obj (op ((Classical.choose hc1).obj U)))),
      cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) e) (s + t) =
        cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) e) s +
          cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) e) t := by
    intro W e s t
    subst e
    rfl
  rw [smoothRestrictionSectionEquiv_apply, smoothRestrictionSectionEquiv_apply,
    smoothRestrictionSectionEquiv_apply, keyF _ hFeq, keyO]
  exact (Classical.choose_spec (Classical.choose_spec hc1)).choose U

/-- A small étale chart of `X`, composed with a smooth map, as a smooth chart of the target. -/
abbrev smoothChart {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (U : Small X) : Lisse Z :=
  ⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩

/-- The map on structure-sheaf sections through which scalars act under restriction along a
smooth map. -/
def smoothRestrictionRingMap {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (U : Small X)
    (r : (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)) :
    (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op (smoothChart q hq U)) :=
  cast (congrArg (fun W : Lisse Z =>
      ↥((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op W)))
    ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U))
    (((structureSheafComparison X).hom ≫
      (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose).hom.app
        (op U) r)

theorem smoothRestrictionSectionEquiv_smul {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X)
    (r : ↥((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)))
    (s : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    smoothRestrictionSectionEquiv q hq hX M U (r • s) =
      smoothRestrictionRingMap q hq hX U r • smoothRestrictionSectionEquiv q hq hX M U s := by
  have hc1 := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2
  have ηex := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hc1))).2
  obtain ⟨hηiso, hFeq, hηcomp⟩ := Classical.choose_spec ηex
  letI := (Classical.choose_spec hc1).choose
  have keyF : ∀ (G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤
        DifferentialStackModules X)
      (hG : G = SheafOfModules.pushforward.{u + 1}
        ((structureSheafComparison X).hom ≫ Classical.choose ηex))
      (r : ↥((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)))
      (s : (G.obj M).val.obj (op U)),
      cast (congrArg (fun G : SheafOfModules.{u + 1}
          (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
          ↥((G.obj M).val.obj (op U))) hG) (r • s) =
        (((structureSheafComparison X).hom ≫ Classical.choose ηex).hom.app (op U) r) •
          (cast (congrArg (fun G : SheafOfModules.{u + 1}
            (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
            ↥((G.obj M).val.obj (op U))) hG) s :
            ↥(M.val.obj (op ((Classical.choose hc1).obj U)))) := by
    intro G hG r s
    subst hG
    rfl
  have keyO : ∀ (W : Lisse Z) (e : (Classical.choose hc1).obj U = W)
      (t : ↥((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj
        (op ((Classical.choose hc1).obj U))))
      (s : ↥(M.val.obj (op ((Classical.choose hc1).obj U)))),
      cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) e) (t • s) =
        (cast (congrArg (fun W : Lisse Z =>
            ↥((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op W))) e) t) •
          cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) e) s := by
    intro W e t s
    subst e
    rfl
  unfold smoothRestrictionRingMap
  rw [smoothRestrictionSectionEquiv_apply, smoothRestrictionSectionEquiv_apply,
    keyF _ hFeq, keyO]
  exact (Classical.choose_spec (Classical.choose_spec hc1)).choose U

private theorem smoothRestrictionSectionEquiv_naturalM {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    {M M' : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)}
    (f : M ⟶ M') (U : Small X)
    (s : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    smoothRestrictionSectionEquiv q hq hX M' U
        (((smoothAtlasModuleRestriction q hq hX).choose.map f).val.app (op U) s) =
      f.val.app (op (⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩ : Lisse Z))
        (smoothRestrictionSectionEquiv q hq hX M U s) := by
  have hc1 := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2
  have ηex := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hc1))).2
  obtain ⟨hηiso, hFeq, hηcomp⟩ := Classical.choose_spec ηex
  letI := (Classical.choose_spec hc1).choose
  have keyF : ∀ (G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤
        DifferentialStackModules X)
      (hG : G = SheafOfModules.pushforward.{u + 1}
        ((structureSheafComparison X).hom ≫ Classical.choose ηex))
      (s : (G.obj M).val.obj (op U)),
      cast (congrArg (fun G : SheafOfModules.{u + 1}
          (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
          ↥((G.obj M').val.obj (op U))) hG) (((G.map f).val.app (op U)) s) =
        f.val.app (op ((Classical.choose hc1).obj U))
          (cast (congrArg (fun G : SheafOfModules.{u + 1}
            (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
            ↥((G.obj M).val.obj (op U))) hG) s) := by
    intro G hG s
    subst hG
    rfl
  have keyO : ∀ (W : Lisse Z) (e : (Classical.choose hc1).obj U = W)
      (s : ↥(M.val.obj (op ((Classical.choose hc1).obj U)))),
      cast (congrArg (fun W : Lisse Z => ↥(M'.val.obj (op W))) e)
          (f.val.app (op ((Classical.choose hc1).obj U)) s) =
        f.val.app (op W)
          (cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) e) s) := by
    intro W e s
    subst e
    rfl
  rw [smoothRestrictionSectionEquiv_apply, smoothRestrictionSectionEquiv_apply,
    keyF _ hFeq, keyO]
  exact (Classical.choose_spec (Classical.choose_spec hc1)).choose U

private theorem smoothRestrictionSectionEquiv_naturalU {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    {V U : Small X} (g : V ⟶ U)
    (s : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    smoothRestrictionSectionEquiv q hq hX M V
        (((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.map (Quiver.Hom.op g) s) =
      M.val.map (Quiver.Hom.op (⟨g.φ, Bicategory.whiskerRightIso g.iso q ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom g.φ.hom) U.v q⟩ :
        (⟨V.V, V.v.vcomp q, smoothStackEtaleChartComp q hq V⟩ : Lisse Z) ⟶
          (⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩ : Lisse Z)))
        (smoothRestrictionSectionEquiv q hq hX M U s) := by
  have hc1 := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2
  have ηex := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hc1))).2
  obtain ⟨hηiso, hFeq, hηcomp⟩ := Classical.choose_spec ηex
  letI := (Classical.choose_spec hc1).choose
  have keyF : ∀ (G : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤
        DifferentialStackModules X)
      (hG : G = SheafOfModules.pushforward.{u + 1}
        ((structureSheafComparison X).hom ≫ Classical.choose ηex))
      (s : (G.obj M).val.obj (op U)),
      cast (congrArg (fun G : SheafOfModules.{u + 1}
          (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
          ↥((G.obj M).val.obj (op V))) hG)
          (((G.obj M).val.map (Quiver.Hom.op g)) s) =
        M.val.map (Quiver.Hom.op ((Classical.choose hc1).map g))
          (cast (congrArg (fun G : SheafOfModules.{u + 1}
            (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
            ↥((G.obj M).val.obj (op U))) hG) s) := by
    intro G hG s
    subst hG
    rfl
  have keyO : ∀ {V' U' : Lisse Z} (eV : (Classical.choose hc1).obj V = V')
      (eU : (Classical.choose hc1).obj U = U')
      (γ : (Classical.choose hc1).obj V ⟶ (Classical.choose hc1).obj U)
      (s : ↥(M.val.obj (op ((Classical.choose hc1).obj U)))),
      cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) eV)
          (M.val.map (Quiver.Hom.op γ) s) =
        M.val.map (Quiver.Hom.op (eqToHom eV.symm ≫ γ ≫ eqToHom eU))
          (cast (congrArg (fun W : Lisse Z => ↥(M.val.obj (op W))) eU) s) := by
    intro V' U' eV eU γ s
    subst eV
    subst eU
    simp
  have hcast : ∀ {A B A' B' : Lisse Z} (eV : A = A') (eU : B = B') (γ : A ⟶ B),
      HEq (eqToHom eV.symm ≫ γ ≫ eqToHom eU) γ := by
    intro A B A' B' eV eU γ
    subst eV
    subst eU
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact HEq.rfl
  have hγ : eqToHom ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose V).symm ≫
        (Classical.choose hc1).map g ≫
      eqToHom ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U) =
      ⟨g.φ, Bicategory.whiskerRightIso g.iso q ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom g.φ.hom) U.v q⟩ := by
    apply eq_of_heq
    exact (hcast ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose V)
      ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U)
      ((Classical.choose hc1).map g)).trans
      ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hc1))).1 V U g)
  rw [smoothRestrictionSectionEquiv_apply, smoothRestrictionSectionEquiv_apply,
    keyF _ hFeq, keyO, hγ]
  exact (Classical.choose_spec (Classical.choose_spec hc1)).choose V
  exact (Classical.choose_spec (Classical.choose_spec hc1)).choose U

private theorem etaleSiteHom_comp_α_hom_lisse {Z : StackInGroupoids.{u}} {U V W : Lisse Z}
    (f : U ⟶ V) (g : V ⟶ W) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    ((f ≫ g).α T x).hom = (f.α T x).hom ≫ (g.α T (f.φ.hom.app T x)).hom := by
  have αofComp : ∀ {U' V' : Lisse Z} (φ : U'.V ⟶ V'.V)
      (β : ∀ (T : Scheme.{u}ᵒᵖ) (x : U'.V.obj.obj T),
        (U'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (V'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
      (nat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : U'.V.obj.obj T),
        (U'.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map (β T x).hom =
          (β T' (U'.V.obj.map u x)).hom ≫
            (V'.v.app ⟨T'⟩).toFunctor.map
              (⟨by exact NatTrans.naturality_apply φ.hom u x⟩ :
                (ULift.up (Discrete.mk (φ.hom.app T' (U'.V.obj.map u x)))) ⟶
                  (ULift.up (Discrete.mk (V'.V.obj.map u (φ.hom.app T x))))) ≫
            (V'.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app T x))))
      (T : Scheme.{u}ᵒᵖ) (x : U'.V.obj.obj T),
      (EtaleSiteHom.ofComponents φ β nat).α T x = β T x := by
    intro U' V' φ β nat T x
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ β nat).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = (β T x).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  show ((EtaleSiteHom.ofComponents (f.φ ≫ g.φ)
    (fun T x => f.α T x ≪≫ g.α T (f.φ.hom.app T x)) _).α T x).hom = _
  rw [αofComp]
  rfl

private theorem lisseArrow_sectionPairRestrict {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (U : Small X) (V V' : Small P) (k : V' ⟶ V)
    (a : (sectionPairPresheaf p U hX hP).obj (op V)) :
    let U' : Lisse Z := ⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩
    let V'' : Lisse Z := ⟨V'.V, V'.v.vcomp (p ≫ q), smoothStackEtaleChartComp (p ≫ q) hpq V'⟩
    let Vp : Lisse Z := ⟨V.V, V.v.vcomp (p ≫ q), smoothStackEtaleChartComp (p ≫ q) hpq V⟩
    let α₁ : V'' ⟶ Vp :=
      ⟨k.φ, Bicategory.whiskerRightIso k.iso (p ≫ q) ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom k.φ.hom) V.v (p ≫ q)⟩
    let α₂ : Vp ⟶ U' :=
      ⟨a.1, (Bicategory.associator V.v p q).symm ≪≫
        Bicategory.whiskerRightIso a.2.symm q ≪≫
          Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U.v q⟩
    let α₃ : V'' ⟶ U' :=
      ⟨((sectionPairPresheaf p U hX hP).map k.op a).1,
        (Bicategory.associator V'.v p q).symm ≪≫
          Bicategory.whiskerRightIso ((sectionPairPresheaf p U hX hP).map k.op a).2.symm q ≪≫
            Bicategory.associator
              (HodgeAtoms.Stack.ofPresheafHom ((sectionPairPresheaf p U hX hP).map k.op a).1.hom)
              U.v q⟩
    α₃ = α₁ ≫ α₂ := by
  apply EtaleSiteHom.ext_α
  · exact sectionPairPresheaf_map_fst p hX hP U k a
  · intro T x
    have hcomp := eq_of_heq (sectionPairPresheaf_map_snd_inv_app p hX hP U k a ⟨T⟩
      (ULift.up (Discrete.mk x)))
    simp only [etaleSiteHom_comp_α_hom_lisse]
    simp only [EtaleSiteHom.α, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    simp [Bicategory.whiskerRightIso, hcomp]
    have hkα : (k.α T x).hom =
        (k.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (Pseudofunctor.StrongTrans.isoApp_hom k.iso ⟨T⟩)
    rw [hkα]
    have key : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c : C} (A : a ⟶ b) (B : b ⟶ c),
        𝟙 a ≫ A ≫ B ≫ 𝟙 c = 𝟙 a ≫ A ≫ 𝟙 b ≫ B := by
      intros
      simp
    exact key _ _

private theorem lisseArrow_sectionPairPostcomp {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (U U0 : Small X) (g : U0 ⟶ U) (V : Small P)
    (a : (sectionPairPresheaf p U0 hX hP).obj (op V)) :
    let U' : Lisse Z := ⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩
    let U0' : Lisse Z := ⟨U0.V, U0.v.vcomp q, smoothStackEtaleChartComp q hq U0⟩
    let V' : Lisse Z := ⟨V.V, V.v.vcomp (p ≫ q), smoothStackEtaleChartComp (p ≫ q) hpq V⟩
    let α₁ : V' ⟶ U0' :=
      ⟨a.1, (Bicategory.associator V.v p q).symm ≪≫
        Bicategory.whiskerRightIso a.2.symm q ≪≫
          Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U0.v q⟩
    let α₂ : U0' ⟶ U' :=
      ⟨g.φ, Bicategory.whiskerRightIso g.iso q ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom g.φ.hom) U.v q⟩
    let α₃ : V' ⟶ U' :=
      ⟨(((sectionPairFunctor p hX hP).map g).hom.app (op V) a).1,
        (Bicategory.associator V.v p q).symm ≪≫
          Bicategory.whiskerRightIso (((sectionPairFunctor p hX hP).map g).hom.app (op V) a).2.symm q ≪≫
            Bicategory.associator
              (HodgeAtoms.Stack.ofPresheafHom (((sectionPairFunctor p hX hP).map g).hom.app (op V) a).1.hom)
              U.v q⟩
    α₃ = α₁ ≫ α₂ := by
  apply EtaleSiteHom.ext_α
  · rfl
  · intro T x
    simp only [etaleSiteHom_comp_α_hom_lisse]
    simp only [EtaleSiteHom.α, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    simp [Bicategory.whiskerRightIso, sectionPairPostcomposition,
      Pseudofunctor.StrongTrans.isoMk]
    have h2 : ((((sectionPairFunctor p hX hP).map g).hom.app (op V) a).2.inv.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk x)) =
        (a.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (g.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (a.1.hom.app T x))) := by
      simp [sectionPairFunctor, sectionPairPostcomposition, Pseudofunctor.StrongTrans.isoMk,
        EtaleSiteHom.α, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [h2]
    show 𝟙 _ ≫ (q.app ⟨T⟩).toFunctor.map (((a.2.inv.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk x))) ≫
        (g.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (a.1.hom.app T x)))) ≫ 𝟙 _ =
      𝟙 _ ≫ (q.app ⟨T⟩).toFunctor.map ((a.2.inv.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk x))) ≫
        (q.app ⟨T⟩).toFunctor.map ((g.iso.hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk (a.1.hom.app T x))))
    rw [Category.comp_id, Category.id_comp, Category.id_comp, Functor.map_comp]

/-- The arrow of smooth charts obtained from an arrow of small étale charts. -/
private def smoothChartArrow {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) {V U : Small X} (g : V ⟶ U) :
    smoothChart q hq V ⟶ smoothChart q hq U :=
  ⟨g.φ, Bicategory.whiskerRightIso g.iso q ≪≫
    Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom g.φ.hom) U.v q⟩

/-- The arrow of smooth charts obtained from a section pair. -/
private def sectionPairChartArrow {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (U : Small X) (V : Small P)
    (a : (sectionPairPresheaf p U hX hP).obj (op V)) :
    smoothChart (p ≫ q) hpq V ⟶ smoothChart q hq U :=
  ⟨a.1, (Bicategory.associator V.v p q).symm ≪≫
    Bicategory.whiskerRightIso a.2.symm q ≪≫
      Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U.v q⟩

/-- Module restriction along a composite arrow is the composite of the restrictions. -/
private theorem lisseModule_map_comp_apply {Z : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    {A B C : Lisse Z} (f : A ⟶ B) (g : B ⟶ C) (x : M.val.obj (op C)) :
    M.val.map (f ≫ g).op x = M.val.map f.op (M.val.map g.op x) :=
  ConcreteCategory.congr_hom (M.val.presheaf.map_comp g.op f.op) x

/-- The ring map of the restriction along a smooth map is bijective. -/
private theorem smoothRestrictionRingMap_bijective {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (U : Small X) : Function.Bijective (smoothRestrictionRingMap q hq hX U) := by
  have hη : IsIso
      (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose :=
    (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose_spec.1
  have h : IsIso (((structureSheafComparison X).hom ≫
      (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose).hom.app
        (op U)) := by
    have : IsIso ((structureSheafComparison X).hom ≫
        (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose) :=
      inferInstance
    exact inferInstanceAs (IsIso (((sheafToPresheaf _ _).map ((structureSheafComparison X).hom ≫
      (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose)).app
        (op U)))
  exact (cast_bijective _).comp (ConcreteCategory.bijective_of_isIso _)

/-- The ring maps of the restriction along a smooth map commute with restriction along chart
arrows. -/
private theorem smoothRestrictionRingMap_map {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    {V U : Small X} (g : V ⟶ U)
    (r : (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)) :
    smoothRestrictionRingMap q hq hX V
        ((TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)).obj.map g.op r) =
      (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map (smoothChartArrow q hq g).op
        (smoothRestrictionRingMap q hq hX U r) := by
  let M := SheafOfModules.unit (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
  let one : M.val.obj (op (smoothChart q hq U)) :=
    (1 : (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op (smoothChart q hq U)))
  let s := (smoothRestrictionSectionEquiv q hq hX M U).symm one
  have hs : smoothRestrictionSectionEquiv q hq hX M U s = one := Equiv.apply_symm_apply _ _
  have hone : M.val.map (smoothChartArrow q hq g).op one =
      (show M.val.obj (op (smoothChart q hq V)) from
        (1 : (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj
          (op (smoothChart q hq V)))) := by
    have h := map_one ((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map
      (smoothChartArrow q hq g).op).hom
    exact h
  have h1 : smoothRestrictionSectionEquiv q hq hX M V
        (((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.map g.op (r • s)) =
      M.val.map (smoothChartArrow q hq g).op
        (smoothRestrictionSectionEquiv q hq hX M U (r • s)) :=
    smoothRestrictionSectionEquiv_naturalU q hq hX M g (r • s)
  have h2 : smoothRestrictionSectionEquiv q hq hX M V
        (((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.map g.op s) =
      M.val.map (smoothChartArrow q hq g).op (smoothRestrictionSectionEquiv q hq hX M U s) :=
    smoothRestrictionSectionEquiv_naturalU q hq hX M g s
  rw [PresheafOfModules.map_smul, smoothRestrictionSectionEquiv_smul,
    smoothRestrictionSectionEquiv_smul, h2, hs, hone, PresheafOfModules.map_smul,
    hone] at h1
  have h3 : (smoothRestrictionRingMap q hq hX V
        ((TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)).obj.map g.op r) :
        (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op (smoothChart q hq V))) * 1 =
      (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map (smoothChartArrow q hq g).op
        (smoothRestrictionRingMap q hq hX U r) * 1 := h1
  rwa [mul_one, mul_one] at h3

/-- The ring map of the restriction along a smooth map sends the sheafification of a function on
a chart to the sheafification of the same function on the composite chart. -/
theorem smoothRestrictionRingMap_toSheafify {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (U : Small X) (f : (structurePresheaf X.toSchPseudofunctor).obj (op U)) :
    smoothRestrictionRingMap q hq hX U
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op U) f) =
      (toSheafify (chartEtaleTopology Z.toSchPseudofunctor @Smooth)
        (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op (smoothChart q hq U)) f := by
  have hr := structurePresheaf_isSheaf X
  have hc : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) := Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) hr
  have hcmp : (structureSheafComparison X).hom.hom.app (op U)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op U) f) =
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op U) f := by
    let ir := isoSheafify (etaleTopology X.toSchPseudofunctor) hr
    let ic := isoSheafify (etaleTopology X.toSchPseudofunctor) hc
    rw [← isoSheafify_hom _ hc, ← isoSheafify_hom _ hr]
    apply (ConcreteCategory.bijective_of_isIso (ir.inv.app (op U))).injective
    refine (structureSheafComparison_hom_inv_app_apply hX hr hc U (ic.hom.app (op U) f)).trans ?_
    exact (Iso.hom_inv_id_apply (ic.app (op U)) f).trans
      (Iso.hom_inv_id_apply (ir.app (op U)) f).symm
  have hcast : ∀ (W W' : Lisse Z) (e : W = W')
      (g : (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op W'))
      (h : (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op W') =
        (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op W)),
      h = congrArg (fun V : Lisse Z => (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op V)) e.symm →
      cast (congrArg (fun W : Lisse Z =>
          ↥((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op W))) e)
        ((toSheafify (chartEtaleTopology Z.toSchPseudofunctor @Smooth)
          (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op W) (eqToHom h g)) =
        (toSheafify (chartEtaleTopology Z.toSchPseudofunctor @Smooth)
          (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op W') g := by
    intro W W' e g h _
    subst e
    rfl
  have hη := ConcreteCategory.congr_hom
    ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose_spec.2.2
      (op U)) f
  unfold smoothRestrictionRingMap
  refine (congrArg _ ((congrArg _ hcmp).trans hη)).trans ?_
  exact hcast _ (smoothChart q hq U)
    ((smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U)
    f _ rfl

/-- The value at a section pair of the pullback of a structure-sheaf section. -/
private def sectionPairRingValue {P X : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (U : Small X)
    (r : (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)) :
    (sectionPairFunctor p hX hP).obj U ⟶
      (sheafCompose (etaleTopology P.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
        (structureSheafCommRing P.toSchPseudofunctor) :=
  (structureSheafRingMap p hX hP).hom.app (op U) r

open CategoryTheory.Limits in
/-- Pulling a structure-sheaf section back along a section pair, then restricting along the
composite, is restriction along the associated arrow of smooth charts. -/
private theorem smoothRestrictionRingMap_sectionPairRingValue {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (U : Small X)
    (r : (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U))
    (V : Small P) (a : (sectionPairPresheaf p U hX hP).obj (op V)) :
    smoothRestrictionRingMap (p ≫ q) hpq hP V
        ((sectionPairRingValue p hX hP U r).hom.app (op V) a) =
      (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map
        (sectionPairChartArrow p q hq hpq hX hP U V a).op
        (smoothRestrictionRingMap q hq hX U r) := by
  let RZ := chartStructureSheaf Z.toSchPseudofunctor @Smooth
  have hcomp : ∀ {A B C : Lisse Z} (f : A ⟶ B) (g : B ⟶ C) (x : RZ.obj.obj (op C)),
      RZ.obj.map (f ≫ g).op x = RZ.obj.map f.op (RZ.obj.map g.op x) :=
    fun f g x => ConcreteCategory.congr_hom (RZ.obj.map_comp g.op f.op) x
  let e : ∀ W : Small P, _ := fun W =>
    Equiv.ofBijective _ (smoothRestrictionRingMap_bijective (p ≫ q) hpq hP W)
  let γ : ∀ (U : Small X) (r : (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)),
      (sectionPairFunctor p hX hP).obj U ⟶
        (sheafCompose (etaleTopology P.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
          (structureSheafCommRing P.toSchPseudofunctor) := fun U r =>
    ⟨{ app := fun W => TypeCat.ofHom (fun a => (e W.unop).symm
          (RZ.obj.map (sectionPairChartArrow p q hq hpq hX hP U W.unop a).op
            (smoothRestrictionRingMap q hq hX U r)))
       naturality := by
         intro W W' k
         ext a
         change (e W'.unop).symm
             (RZ.obj.map (sectionPairChartArrow p q hq hpq hX hP U W'.unop
               ((sectionPairPresheaf p U hX hP).map k.unop.op a)).op
               (smoothRestrictionRingMap q hq hX U r)) =
           (TauCeti.SheafOfModules.ringCatSheaf
             (structureSheafCommRing P.toSchPseudofunctor)).obj.map k.unop.op
             ((e W.unop).symm (RZ.obj.map (sectionPairChartArrow p q hq hpq hX hP U W.unop a).op
               (smoothRestrictionRingMap q hq hX U r)))
         refine (e W'.unop).symm_apply_eq.2 ?_
         refine Eq.trans ?_
           (smoothRestrictionRingMap_map (p ≫ q) hpq hP k.unop _).symm
         have h1 : smoothRestrictionRingMap (p ≫ q) hpq hP W.unop
             ((e W.unop).symm (RZ.obj.map (sectionPairChartArrow p q hq hpq hX hP U W.unop a).op
               (smoothRestrictionRingMap q hq hX U r))) =
             RZ.obj.map (sectionPairChartArrow p q hq hpq hX hP U W.unop a).op
               (smoothRestrictionRingMap q hq hX U r) := (e W.unop).apply_symm_apply _
         rw [h1]
         have h2 : sectionPairChartArrow p q hq hpq hX hP U W'.unop
               ((sectionPairPresheaf p U hX hP).map k.unop.op a) =
             smoothChartArrow (p ≫ q) hpq k.unop ≫
               sectionPairChartArrow p q hq hpq hX hP U W.unop a :=
           lisseArrow_sectionPairRestrict p q hq hpq hX hP U W.unop W'.unop k.unop a
         rw [h2]
         exact hcomp _ _ _ }⟩
  have hγ : ∀ (U : Small X) r (W : Small P) (a : (sectionPairPresheaf p U hX hP).obj (op W)),
      smoothRestrictionRingMap (p ≫ q) hpq hP W ((γ U r).hom.app (op W) a) =
        RZ.obj.map (sectionPairChartArrow p q hq hpq hX hP U W a).op
          (smoothRestrictionRingMap q hq hX U r) :=
    fun U r W a => (e W).apply_symm_apply _
  have hkey : sectionPairRingValue p hX hP U r = γ U r := by
    let P0 := structurePresheaf X.toSchPseudofunctor
    let S : Sieve U := Presheaf.imageSieve (toSheafify (etaleTopology X.toSchPseudofunctor) P0)
      (U := U) r
    have hS : S ∈ etaleTopology X.toSchPseudofunctor U :=
      Presheaf.imageSieve_mem (etaleTopology X.toSchPseudofunctor)
        (toSheafify (etaleTopology X.toSchPseudofunctor) P0) r
    have hlocal : ∀ (U0 : Small X) (g : U0 ⟶ U), S g →
        (sectionPairFunctor p hX hP).map g ≫ sectionPairRingValue p hX hP U r =
          (sectionPairFunctor p hX hP).map g ≫ γ U r := by
      intro U0 g hg
      obtain ⟨f, hf⟩ := hg
      let r0 := (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)).obj.map g.op r
      have hf' : (toSheafify (etaleTopology X.toSchPseudofunctor) P0).app (op U0) f = r0 := hf
      have hβ : (sectionPairFunctor p hX hP).map g ≫ sectionPairRingValue p hX hP U r =
          sectionPairRingValue p hX hP U0 r0 :=
        (NatTrans.naturality_apply (structureSheafRingMap p hX hP).hom g.op r).symm
      have hγnat : (sectionPairFunctor p hX hP).map g ≫ γ U r = γ U0 r0 := by
        apply Sheaf.hom_ext
        ext W a
        apply (smoothRestrictionRingMap_bijective (p ≫ q) hpq hP W.unop).injective
        refine (hγ U r W.unop (((sectionPairFunctor p hX hP).map g).hom.app W a)).trans
          (Eq.trans ?_ (hγ U0 r0 W.unop a).symm)
        have h2 : sectionPairChartArrow p q hq hpq hX hP U W.unop
              (((sectionPairFunctor p hX hP).map g).hom.app W a) =
            sectionPairChartArrow p q hq hpq hX hP U0 W.unop a ≫ smoothChartArrow q hq g :=
          lisseArrow_sectionPairPostcomp p q hq hpq hX hP U U0 g W.unop a
        rw [h2]
        refine (hcomp _ _ _).trans ?_
        exact congrArg _ (smoothRestrictionRingMap_map q hq hX g r).symm
      have h0 : sectionPairRingValue p hX hP U0 r0 = γ U0 r0 := by
        apply Sheaf.hom_ext
        ext W a
        apply (smoothRestrictionRingMap_bijective (p ≫ q) hpq hP W.unop).injective
        refine Eq.trans ?_ (hγ U0 r0 W.unop a).symm
        have hv : (sectionPairRingValue p hX hP U0 r0).hom.app W a =
            (toSheafify (etaleTopology P.toSchPseudofunctor)
              (structurePresheaf P.toSchPseudofunctor)).app W
                (globalFunctionsMap a.1.hom f) := by
          have h3 : sectionPairRingValue p hX hP U0 r0 = sectionwiseValue p hX hP U0 f := by
            rw [← hf']
            exact structureSheafRingMap_toSheafify_app p hX hP U0 f
          rw [h3]
          exact sectionwiseValue_hom_app_apply p hX hP U0 f W a
        refine (congrArg _ hv).trans ?_
        refine (smoothRestrictionRingMap_toSheafify (p ≫ q) hpq hP W.unop
          (globalFunctionsMap a.1.hom f)).trans ?_
        rw [← hf', smoothRestrictionRingMap_toSheafify]
        exact NatTrans.naturality_apply
          (toSheafify (chartEtaleTopology Z.toSchPseudofunctor @Smooth)
            (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))
          (sectionPairChartArrow p q hq hpq hX hP U0 W.unop a).op f
      exact hβ.trans (h0.trans hγnat.symm)
    let J := etaleTopology P.toSchPseudofunctor
    let : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
    let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    have := sectionPair_coveringSieve_epi p hX hP U S hS
    refine (cancel_epi (Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      (sectionPairFunctor p hX hP).map i.1.2))).1 (Sigma.hom_ext _ _ (fun i => ?_))
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
    exact hlocal _ i.1.2 i.2
  rw [hkey]
  exact hγ U r V a

/-- The value at a section pair of a section of the direct image of a module. -/
private def directImageValue {P X : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing P.toSchPseudofunctor)))
    (U : Small X)
    (x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).obj N).val.obj (op U))
    (V : Small P) (a : (sectionPairPresheaf p U hX hP).obj (op V)) : N.val.obj (op V) :=
  (show (sectionPairFunctor p hX hP).obj U ⟶
    (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N from x).hom.app
      (op V) a

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory CategoryTheory.Sheaf in
/-- Values at section pairs are additive and transport scalars along the pullback of
structure-sheaf sections. -/
private theorem directImageValue_add_smul {P X : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing P.toSchPseudofunctor)))
    (U : Small X) (V : Small P) (a : (sectionPairPresheaf p U hX hP).obj (op V)) :
    (∀ x y, directImageValue p hX hP N U (x + y) V a =
        directImageValue p hX hP N U x V a + directImageValue p hX hP N U y V a) ∧
    ∀ (r : (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)) x,
      directImageValue p hX hP N U (r • x) V a =
        (show (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor)).obj.obj (op V) from
          (sectionPairRingValue p hX hP U r).hom.app (op V) a) •
            directImageValue p hX hP N U x V a := by
  let π := inducedEtaleRingedToposMorphism p hX hP
  let f := π.geometric
  let : @BraidedCategory (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (etaleTopology P.toSchPseudofunctor) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts f.R := inferInstance
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let XN := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing P.toSchPseudofunctor)) ⋙
    sheafCompose (etaleTopology P.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj N
  let SR := (sheafCompose (etaleTopology P.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
    (structureSheafCommRing P.toSchPseudofunctor)
  let ev : (f.R.obj XN).obj.obj (op U) → XN.obj.obj (op V) := fun x =>
    (show (sectionPairFunctor p hX hP).obj U ⟶ XN from x).hom.app (op V) a
  have binary (Y : Sheaf (etaleTopology P.toSchPseudofunctor) (Type (u + 1))) (m : Y ⊗ XN ⟶ XN)
      (s : (f.R.obj Y).obj.obj (op U)) (x : (f.R.obj XN).obj.obj (op U)) :
      ev ((Functor.LaxMonoidal.μ f.R Y XN ≫ f.R.map m).hom.app (op U) (s, x)) =
        m.hom.app (op V)
          ((show (sectionPairFunctor p hX hP).obj U ⟶ Y from s).hom.app (op V) a, ev x) := by
    let z := (Functor.LaxMonoidal.μ f.R Y XN).hom.app (op U) (s, x)
    have h₁ : (f.R.map (fst Y XN)).hom.app (op U) z = s :=
      congrArg (fun l : f.R.obj Y ⊗ f.R.obj XN ⟶ f.R.obj Y => l.hom.app (op U) (s, x))
        (Functor.Monoidal.μ_fst f.R Y XN)
    have h₂ : (f.R.map (snd Y XN)).hom.app (op U) z = x :=
      congrArg (fun l : f.R.obj Y ⊗ f.R.obj XN ⟶ f.R.obj XN => l.hom.app (op U) (s, x))
        (Functor.Monoidal.μ_snd f.R Y XN)
    have hz : (show (sectionPairFunctor p hX hP).obj U ⟶ Y ⊗ XN from z).hom.app (op V) a =
        ((show (sectionPairFunctor p hX hP).obj U ⟶ Y from s).hom.app (op V) a, ev x) := by
      apply Prod.ext
      · exact congrArg
          (fun w => (show (sectionPairFunctor p hX hP).obj U ⟶ Y from w).hom.app (op V) a) h₁
      · exact congrArg ev h₂
    exact congrArg (fun w => m.hom.app (op V) w) hz
  constructor
  · intro x y
    refine (congrArg ev (moduleDirectImage_add_app π N (op U) inferInstance x y)).trans ?_
    exact (binary XN (moduleSheafAdditiveObject _ N).toAddMonObj.add x y).trans
      (moduleSheafAdditiveObject_add_hom_app_pair _ N (op V) _ _)
  · intro r x
    let t := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor) π.structureMap
    let b : (TauCeti.SheafOfModules.ringCatSheaf ((Sheaf.ringedDirectImage f).obj
        (structureSheafCommRing P.toSchPseudofunctor))).obj.obj (op U) := t.hom.app (op U) r
    refine (congrArg ev (moduleDirectImage_smul_app π N (op U) r x)).trans ?_
    refine (congrArg ev (moduleDirectImageOverDirectImageRing_smul_app π N (op U) b x)).trans ?_
    refine (binary SR (moduleSheafScalarAction _ N) b x).trans ?_
    refine (moduleSheafScalarAction_hom_app_pair _ N (op V) _ _).trans ?_
    have ht : t = structureSheafRingMap p hX hP := inducedEtale_structureMap_homEquiv p hX hP
    have hb : (show (sectionPairFunctor p hX hP).obj U ⟶ SR from b) =
        sectionPairRingValue p hX hP U r :=
      congrArg (fun k : structureSheafCommRing X.toSchPseudofunctor ⟶
        (Sheaf.ringedDirectImage f).obj (structureSheafCommRing P.toSchPseudofunctor) =>
          k.hom.app (op U) r) ht
    exact congrArg (fun w : (sectionPairFunctor p hX hP).obj U ⟶ SR =>
      (show (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.toSchPseudofunctor)).obj.obj (op V) from w.hom.app (op V) a) •
          directImageValue p hX hP N U x V a) hb

/-- The family over section pairs of the restrictions of a section along the associated arrows
of smooth charts. -/
private def smoothRestrictionCompositionFamily {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X) (s : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    (sectionPairFunctor p hX hP).obj U ⟶
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
        ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M) :=
  ⟨{ app := fun V => TypeCat.ofHom (fun a =>
        (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
          (M.val.map (sectionPairChartArrow p q hq hpq hX hP U V.unop a).op
            (smoothRestrictionSectionEquiv q hq hX M U s)))
     naturality := by
       intro V V' k
       ext a
       change (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V'.unop).symm
           (M.val.map (sectionPairChartArrow p q hq hpq hX hP U V'.unop
             ((sectionPairPresheaf p U hX hP).map k.unop.op a)).op
             (smoothRestrictionSectionEquiv q hq hX M U s)) =
         ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M).val.map k.unop.op
           ((smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
             (M.val.map (sectionPairChartArrow p q hq hpq hX hP U V.unop a).op
               (smoothRestrictionSectionEquiv q hq hX M U s)))
       refine (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V'.unop).symm_apply_eq.2 ?_
       refine Eq.trans ?_
         (smoothRestrictionSectionEquiv_naturalU (p ≫ q) hpq hP M k.unop _).symm
       rw [Equiv.apply_symm_apply]
       have h2 : sectionPairChartArrow p q hq hpq hX hP U V'.unop
             ((sectionPairPresheaf p U hX hP).map k.unop.op a) =
           smoothChartArrow (p ≫ q) hpq k.unop ≫
             sectionPairChartArrow p q hq hpq hX hP U V.unop a :=
         lisseArrow_sectionPairRestrict p q hq hpq hX hP U V.unop V'.unop k.unop a
       rw [h2]
       exact lisseModule_map_comp_apply M _ _ _ }⟩

/-- The comparison map from restriction along a smooth map to the direct image of restriction
along the composite. -/
private def smoothRestrictionCompositionMap {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) :
    (smoothAtlasModuleRestriction q hq hX).choose ⟶
      (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose ⋙
        Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP) where
  app M :=
    ⟨{ app := fun U => ModuleCat.ofHom
          (X := ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj U)
          (Y := ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).obj
            ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M)).val.obj U)
          { toFun := fun s =>
              smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop s
            map_add' := fun s t => by
              apply Sheaf.hom_ext
              ext V a
              refine Eq.trans ?_ ((directImageValue_add_smul p hX hP _ U.unop V.unop a).1
                (smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop s)
                (smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop t)).symm
              change (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
                  (M.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
                    (smoothRestrictionSectionEquiv q hq hX M U.unop (s + t))) =
                (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
                  (M.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
                    (smoothRestrictionSectionEquiv q hq hX M U.unop s)) +
                (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
                  (M.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
                    (smoothRestrictionSectionEquiv q hq hX M U.unop t))
              refine (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm_apply_eq.2 ?_
              rw [smoothRestrictionSectionEquiv_add, smoothRestrictionSectionEquiv_add,
                Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_add]
            map_smul' := fun r s => by
              apply Sheaf.hom_ext
              ext V a
              refine Eq.trans ?_ ((directImageValue_add_smul p hX hP _ U.unop V.unop a).2 r
                (smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop s)).symm
              change (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
                  (M.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
                    (smoothRestrictionSectionEquiv q hq hX M U.unop (r • s))) =
                (show (TauCeti.SheafOfModules.ringCatSheaf
                  (structureSheafCommRing P.toSchPseudofunctor)).obj.obj V from
                  (sectionPairRingValue p hX hP U.unop r).hom.app V a) •
                (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
                  (M.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
                    (smoothRestrictionSectionEquiv q hq hX M U.unop s))
              refine (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm_apply_eq.2 ?_
              refine Eq.trans ?_ (smoothRestrictionSectionEquiv_smul
                (p ≫ q) hpq hP M V.unop _ _).symm
              rw [smoothRestrictionSectionEquiv_smul, Equiv.apply_symm_apply,
                PresheafOfModules.map_smul]
              exact congrArg (fun w => w • _)
                (smoothRestrictionRingMap_sectionPairRingValue p q hq hpq hX hP U.unop r
                  V.unop a).symm }
       naturality := fun {U U0} g => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro s
          change smoothRestrictionCompositionFamily p q hq hpq hX hP M U0.unop
              (((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.map g.unop.op s) =
            (sectionPairFunctor p hX hP).map g.unop ≫
              smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop s
          apply Sheaf.hom_ext
          ext V a
          change (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
              (M.val.map (sectionPairChartArrow p q hq hpq hX hP U0.unop V.unop a).op
                (smoothRestrictionSectionEquiv q hq hX M U0.unop
                  (((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.map g.unop.op s))) =
            (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
              (M.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop
                  (((sectionPairFunctor p hX hP).map g.unop).hom.app V a)).op
                (smoothRestrictionSectionEquiv q hq hX M U.unop s))
          have h1 : smoothRestrictionSectionEquiv q hq hX M U0.unop
                (((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.map g.unop.op s) =
              M.val.map (smoothChartArrow q hq g.unop).op
                (smoothRestrictionSectionEquiv q hq hX M U.unop s) :=
            smoothRestrictionSectionEquiv_naturalU q hq hX M g.unop s
          have h2 : sectionPairChartArrow p q hq hpq hX hP U.unop V.unop
                (((sectionPairFunctor p hX hP).map g.unop).hom.app V a) =
              sectionPairChartArrow p q hq hpq hX hP U0.unop V.unop a ≫
                smoothChartArrow q hq g.unop :=
            lisseArrow_sectionPairPostcomp p q hq hpq hX hP U.unop U0.unop g.unop V.unop a
          rw [h1, h2, lisseModule_map_comp_apply] }⟩
  naturality M M' φ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change smoothRestrictionCompositionFamily p q hq hpq hX hP M' U.unop
        (((smoothAtlasModuleRestriction q hq hX).choose.map φ).val.app U s) =
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).map
        ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.map φ)).val.app U)
          (smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop s)
    refine Eq.trans ?_ (Sheaf.moduleDirectImage_map_app
      (inducedEtaleRingedToposMorphism p hX hP)
      ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.map φ) U
      (smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop s)).symm
    change _ = smoothRestrictionCompositionFamily p q hq hpq hX hP M U.unop s ≫
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).map
        ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.map φ)
    apply Sheaf.hom_ext
    ext V a
    change (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M' V.unop).symm
        (M'.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
          (smoothRestrictionSectionEquiv q hq hX M' U.unop
            (((smoothAtlasModuleRestriction q hq hX).choose.map φ).val.app U s))) =
      ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.map φ).val.app V
        ((smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V.unop).symm
          (M.val.map (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
            (smoothRestrictionSectionEquiv q hq hX M U.unop s)))
    refine (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M' V.unop).symm_apply_eq.2 ?_
    refine Eq.trans ?_
      (smoothRestrictionSectionEquiv_naturalM (p ≫ q) hpq hP φ V.unop _).symm
    rw [smoothRestrictionSectionEquiv_naturalM, Equiv.apply_symm_apply]
    exact (PresheafOfModules.naturality_apply φ.val
      (sectionPairChartArrow p q hq hpq hX hP U.unop V.unop a).op
      (smoothRestrictionSectionEquiv q hq hX M U.unop s)).symm

/-- The comparison from restriction along a smooth map to the direct image of
restriction along its composite. The component indexed by a section pair is
restriction along the associated arrow of smooth charts. -/
@[blueprint "smooth_restriction_composition"]
theorem smoothRestrictionComposition_exists {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) :
    let F := (smoothAtlasModuleRestriction q hq hX).choose
    let H := (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose
    let R := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)
    ∃ ν : F ⟶ H ⋙ R,
      ∀ M (U : Small X) (V : Small P) (s : (F.obj M).val.obj (op U))
        (a : (sectionPairPresheaf p U hX hP).obj (op V)),
        let U' : Lisse Z := ⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩
        let V' : Lisse Z := ⟨V.V, V.v.vcomp (p ≫ q), smoothStackEtaleChartComp (p ≫ q) hpq V⟩
        let α : V' ⟶ U' :=
          ⟨a.1, (Bicategory.associator V.v p q).symm ≪≫
            Bicategory.whiskerRightIso a.2.symm q ≪≫
              Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom a.1.hom)
                U.v q⟩
        let t : (sectionPairFunctor p hX hP).obj U ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj (H.obj M) :=
          (ν.app M).val.app (op U) s
        smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V (t.hom.app (op V) a) =
          (M.val.map α.op) (smoothRestrictionSectionEquiv q hq hX M U s) := by
  intro F H R
  refine ⟨smoothRestrictionCompositionMap p q hq hpq hX hP, fun M U V s a => ?_⟩
  exact (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M V).apply_symm_apply _

end HodgeAtoms.Stack
