module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_pullback
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_iso_compat
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
public import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Compatibility of `stackFiniteLocallyFree_carrierProjection_naturality` with
`Scheme.Modules.unitHomEquivTop`. -/
theorem stackFiniteLocallyFree_carrier_map_unitHom {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
    (s : 𝟙_ y.base.Modules ⟶ (M.pullback y).obj) :
    M.carrier.val.map f.op
        ((M.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
          (((Scheme.Modules.pullbackId y.base).inv.app (M.pullback y).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _ s))) =
      (M.pullbackIso y').inv.app (op (Over.mk (𝟙 y')))
        (((Scheme.Modules.pullbackId y'.base).inv.app (M.pullback y').obj).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop _
            ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
              (Scheme.Modules.pullback f.base).map s ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans M f).hom.hom))) := by
  have h := stackFiniteLocallyFree_carrierProjection_naturality M f.op
    (Scheme.Modules.unitHomEquivTop _ s)
  dsimp only [unop_op, Quiver.Hom.unop_op, Functor.id_obj] at h ⊢
  rw [← h]
  congr 2
  have hunit_comp :
      Scheme.Modules.unitHomEquivTop (M.pullback y').obj
        ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
          (Scheme.Modules.pullback f.base).map s ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
          (stackFiniteLocallyFree_trans M f).hom.hom) =
      (stackFiniteLocallyFree_trans M f).hom.hom.val.app (op ⊤)
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop _
            ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
              (Scheme.Modules.pullback f.base).map s))) := by
    simp only [Scheme.Modules.unitHomEquivTop_apply]
    rfl
  rw [hunit_comp]
  congr 2
  let oneY : Γ(𝟙_ y.base.Modules, ⊤) := (1 : y.base.ringCatSheaf.obj.obj (op ⊤))
  have h1' : ((Scheme.Modules.pullback f.base).map s).app ⊤
        (f.base.pullbackSections (𝟙_ y.base.Modules) ⊤ oneY) =
      f.base.pullbackSections (M.pullback y).obj ⊤ (s.app ⊤ oneY) := by
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality f.base (𝟙_ y.base.Modules) ⊤ ⊤
      f.base.preimage_top.ge s oneY
    simpa only [Scheme.Hom.pullbackSectionsLE_top] using hnat
  have h2' := pullbackObjUnitIso_pullbackSectionsLE f.base ⊤ ⊤ f.base.preimage_top.ge oneY
  rw [Scheme.Hom.pullbackSectionsLE_top] at h2'
  have h2'' := congrArg ((Scheme.Modules.pullbackObjUnitIso f.base).inv.app ⊤) h2'
  have hlhs : ((Scheme.Modules.pullbackObjUnitIso f.base).inv.app ⊤)
      (((Scheme.Modules.pullbackObjUnitIso f.base).hom.app ⊤)
        (f.base.pullbackSections (𝟙_ y.base.Modules) ⊤ oneY)) =
      f.base.pullbackSections (𝟙_ y.base.Modules) ⊤ oneY :=
    congrArg (fun φ => φ.app ⊤ (f.base.pullbackSections (𝟙_ y.base.Modules) ⊤ oneY))
      (Scheme.Modules.pullbackObjUnitIso f.base).hom_inv_id
  rw [hlhs] at h2''
  have hone : f.base.appLE ⊤ ⊤ f.base.preimage_top.ge oneY =
      (1 : y'.base.ringCatSheaf.obj.obj (op ⊤)) :=
    map_one (f.base.appLE ⊤ ⊤ f.base.preimage_top.ge).hom
  have hunit_eq : ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).unitHomEquivTop
      ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫ (Scheme.Modules.pullback f.base).map s) =
      ((Scheme.Modules.pullback f.base).map s).app ⊤
        (((Scheme.Modules.pullbackObjUnitIso f.base).inv.app ⊤)
          (1 : y'.base.ringCatSheaf.obj.obj (op ⊤))) := by
    rw [Scheme.Modules.unitHomEquivTop_apply]
    rfl
  have hs_eq : s.app ⊤ oneY = (M.pullback y).obj.unitHomEquivTop s :=
    (Scheme.Modules.unitHomEquivTop_apply (M.pullback y).obj s).symm
  exact (hunit_eq.trans (by rw [← hone, ← h2'', h1', hs_eq])).symm

/-- Given Cartesian modules `M, L` on a stack `Z` and a family of morphisms
`b y : (L.pullback y).obj ⟶ (M.pullback y).obj` compatible with `stackFiniteLocallyFree_trans`,
the sections `sectionOfFLFHom (b y)` form a compatible family of big-site sections of
`(M ⊗ L^∨).carrier`. -/
theorem sectionOfFLFHom_trans_compat {Z : StackInGroupoids.{u}}
    (M L : StackFiniteLocallyFreeModule Z)
    (b : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, (L.pullback y).obj ⟶ (M.pullback y).obj)
    (hb : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (stackFiniteLocallyFree_trans L f).hom.hom ≫ b y' =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)) ≫
          (Scheme.Modules.pullback f.base).map (b y) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
          (stackFiniteLocallyFree_trans M f).hom.hom)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    let F := stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)
    F.carrier.val.map f.op
        ((F.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
          (((Scheme.Modules.pullbackId y.base).inv.app (F.pullback y).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b y))))) =
      (F.pullbackIso y').inv.app (op (Over.mk (𝟙 y')))
        (((Scheme.Modules.pullbackId y'.base).inv.app (F.pullback y').obj).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b y')))) := by
  intro F
  rw [stackFiniteLocallyFree_carrier_map_unitHom F f (sectionOfFLFHom (b y))]
  apply congrArg ((F.pullbackIso y').inv.app (op (Over.mk (𝟙 y'))))
  apply congrArg (((Scheme.Modules.pullbackId y'.base).inv.app (F.pullback y').obj).val.app (op ⊤))
  apply congrArg (Scheme.Modules.unitHomEquivTop (F.pullback y').obj)
  have hpb := sectionOfFLFHom_pullback f.base (b y)
  have hcmp := sectionOfFLFHom_iso_compat
    (stackFiniteLocallyFree_trans L f)
    (stackFiniteLocallyFree_trans M f)
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)) ≫
      (Scheme.Modules.pullback f.base).map (b y) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm)
    (b y')
    (hb f)
  have hF_trans :
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M.pullback y ⊗ (L.pullback y).dual)).symm :
        (Scheme.Modules.pullback f.base).obj (M.pullback y ⊗ (L.pullback y).dual).obj ⟶
          ((FiniteLocallyFreeSheaf.pullback f.base).obj
            (M.pullback y ⊗ (L.pullback y).dual)).obj) ≫
        (stackFiniteLocallyFree_trans F f).hom.hom =
      ((Scheme.Modules.pullback f.base).mapIso
          (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y.base).ι
            (M.pullback y) (L.pullback y).dual).symm ≪≫
        asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base)
          (M.pullback y).obj (L.pullback y).dual.obj) ≪≫
        MonoidalCategory.tensorIso
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm)
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y))) ≪≫
        Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y'.base).ι
          ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y))
          ((FiniteLocallyFreeSheaf.pullback f.base).obj (L.pullback y)).dual).hom ≫
      ((stackFiniteLocallyFree_trans M f).hom.hom ⊗ₘ
        (MonoidalClosed.pre (stackFiniteLocallyFree_trans L f).inv.hom).app (𝟙_ y'.base.Modules)) := by
    have : (M.pullback y).obj.IsQuasicoherent :=
      let : (M.pullback y).obj.IsLocallyFree := (M.pullback y).property.1
      inferInstance
    have hF' : stackFiniteLocallyFree_trans F f =
        (ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree y'.base)
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y ⊗ (L.pullback y).dual)) ≪≫
            (Scheme.Modules.pullback f.base).mapIso
              (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y.base).ι
                (M.pullback y) (L.pullback y).dual).symm ≪≫
            asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base)
              (M.pullback y).obj (L.pullback y).dual.obj) ≪≫
            MonoidalCategory.tensorIso
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y).dual).symm) ≪≫
            Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y'.base).ι
              ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y))
              ((FiniteLocallyFreeSheaf.pullback f.base).obj (L.pullback y).dual)) :
          (FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y ⊗ (L.pullback y).dual) ≅
            (FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y) ⊗
              (FiniteLocallyFreeSheaf.pullback f.base).obj (L.pullback y).dual) ≪≫
          MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual L) f) :=
      stackFiniteLocallyFree_trans_ofTrans _ _
        (stackFiniteLocallyFree_tensor_coherence M (stackFiniteLocallyFree_dual L)).1
        (fun f g => (stackFiniteLocallyFree_tensor_coherence M (stackFiniteLocallyFree_dual L)).2 f g) f
    have hD' : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual L) f =
        FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans L f).op).symm :=
      stackFiniteLocallyFree_trans_ofTrans _ _
        (stackFiniteLocallyFree_dual_trans_id L)
        (fun f g => stackFiniteLocallyFree_dual_trans_comp L f g) f
    rw [hF', hD']
    simp only [Iso.trans_hom, ObjectProperty.isoMk_hom, eqToIso.hom,
      Functor.Monoidal.μIso_hom, MonoidalCategory.tensorIso_hom,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Category.assoc]
    have hμ :
        Functor.LaxMonoidal.μ (Scheme.Modules.isFiniteLocallyFree y'.base).ι
            ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y))
            ((FiniteLocallyFreeSheaf.pullback f.base).obj (L.pullback y).dual) ≫
          ((stackFiniteLocallyFree_trans M f).hom ⊗ₘ
            ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y)).hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (stackFiniteLocallyFree_trans L f).op).inv)).hom =
        (𝟙 _ ⊗ₘ ((Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y))).hom) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.isFiniteLocallyFree y'.base).ι
            ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y))
            ((FiniteLocallyFreeSheaf.pullback f.base).obj (L.pullback y)).dual ≫
          ((stackFiniteLocallyFree_trans M f).hom.hom ⊗ₘ
            (MonoidalClosed.pre (stackFiniteLocallyFree_trans L f).inv.hom).app
              (𝟙_ y'.base.Modules)) := by
      have hsplit :
          (stackFiniteLocallyFree_trans M f).hom ⊗ₘ
              ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y)).hom ≫
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (stackFiniteLocallyFree_trans L f).op).inv) =
            (𝟙 _ ⊗ₘ (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y)).hom) ≫
              ((stackFiniteLocallyFree_trans M f).hom ⊗ₘ
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (stackFiniteLocallyFree_trans L f).op).inv) := by
        simpa only [Category.id_comp] using
          (MonoidalCategory.tensorHom_comp_tensorHom
            (𝟙 ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y)))
            (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y)).hom
            (stackFiniteLocallyFree_trans M f).hom
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackFiniteLocallyFree_trans L f).op).inv).symm
      have hsplit' := congrArg (fun φ => φ.hom) hsplit
      rw [hsplit', ObjectProperty.FullSubcategory.comp_hom]
      have hnat1 := Functor.LaxMonoidal.μ_natural
        (Scheme.Modules.isFiniteLocallyFree y'.base).ι
        (𝟙 ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y)))
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y)).hom
      have hnat2 := Functor.LaxMonoidal.μ_natural
        (Scheme.Modules.isFiniteLocallyFree y'.base).ι
        (stackFiniteLocallyFree_trans M f).hom
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackFiniteLocallyFree_trans L f).op).inv
      dsimp only [Functor.id_obj, ObjectProperty.ι_obj, ObjectProperty.ι_map, Functor.mapIso_hom] at hnat1 hnat2
      rw [← Category.assoc, ← hnat1, Category.assoc]
      exact congrArg _ hnat2.symm
    have hsplit_eq :
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ⊗ₘ
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y).dual).symm) ≫
          (𝟙 _ ⊗ₘ ((Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y))).hom) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ⊗ₘ
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y).dual).symm ≫
            ((Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y))).hom) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    have hid :
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (M.pullback y ⊗ (L.pullback y).dual)).symm ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (M.pullback y ⊗ (L.pullback y).dual))) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    refine (Category.assoc (eqToHom _) _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hid).trans ?_
    refine (Category.id_comp _).trans ?_
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact (congrArg (_ ≫ ·) hμ).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsplit_eq))
  let cmp :=
    ((Scheme.Modules.pullback f.base).mapIso
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y.base).ι
          (M.pullback y) (L.pullback y).dual).symm ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base)
        (M.pullback y).obj (L.pullback y).dual.obj) ≪≫
      MonoidalCategory.tensorIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso f.base (L.pullback y))) ≪≫
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y'.base).ι
        ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y))
        ((FiniteLocallyFreeSheaf.pullback f.base).obj (L.pullback y)).dual).hom ≫
    ((stackFiniteLocallyFree_trans M f).hom.hom ⊗ₘ
      (MonoidalClosed.pre (stackFiniteLocallyFree_trans L f).inv.hom).app (𝟙_ y'.base.Modules))
  have h1 : (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
      (Scheme.Modules.pullback f.base).map (sectionOfFLFHom (b y)) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        (M.pullback y ⊗ (L.pullback y).dual)).symm ≫
      (stackFiniteLocallyFree_trans F f).hom.hom =
      (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
        (Scheme.Modules.pullback f.base).map (sectionOfFLFHom (b y)) ≫ cmp :=
    congrArg ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
      (Scheme.Modules.pullback f.base).map (sectionOfFLFHom (b y)) ≫ ·) hF_trans
  have h2 : (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
      (Scheme.Modules.pullback f.base).map (sectionOfFLFHom (b y)) ≫ cmp =
      sectionOfFLFHom (b y') := by
    dsimp only [cmp]
    rw [← Category.assoc, ← Category.assoc]
    exact (congrArg (· ≫ _) hpb).trans hcmp
  exact h1.trans h2

/-- The transition isomorphism of `E ⊕ 𝒪_X` along `f : x' ⟶ x`, followed by the projection to
`E`, is the pullback of the projection followed by the transition isomorphism of `E`. -/
theorem projectiveCompletionBundle_trans_fst
    {S : Scheme.{u}} (X : StackOver S) (E : StackFiniteLocallyFreeModule X.X)
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x) :
    (stackFiniteLocallyFree_trans (projectiveCompletionBundle X E) f).hom ≫
        (biprod.fst : (projectiveCompletionBundle X E).pullback x' ⟶ E.pullback x') =
      (FiniteLocallyFreeSheaf.pullback f.base).map
          (biprod.fst : (projectiveCompletionBundle X E).pullback x ⟶ E.pullback x) ≫
        (stackFiniteLocallyFree_trans E f).hom := by
  have hF : stackFiniteLocallyFree_trans (projectiveCompletionBundle X E) f =
      finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E f)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f) :=
    stackFiniteLocallyFree_trans_ofTrans _ _ _ _ f
  rw [hF]
  simp only [finiteLocallyFree_pullbackBiprodIso, Iso.trans_hom, Functor.mapBiprod_hom,
    biprod.mapIso_hom]
  have key : ∀ {C : Type (u + 1)} [Category.{u} C] [HasZeroMorphisms C] {P A B A' B' : C}
      [HasBinaryBiproduct A B] [HasBinaryBiproduct A' B'] (a : P ⟶ A) (b : P ⟶ B)
      (g₁ : A ⟶ A') (g₂ : B ⟶ B'), (biprod.lift a b ≫ biprod.map g₁ g₂) ≫ biprod.fst = a ≫ g₁ := by
    intros; simp
  exact key _ _ _ _

end HodgeAtoms.Stack
