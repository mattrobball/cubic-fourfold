module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m

private theorem etaleSiteHom_α_ofComponents {X : SchPseudofunctor.{u}}
    {U V : AlgebraicSpaceEtaleObject X} (φ : U.V ⟶ V.V)
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
      (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
    (hnat : _) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.ofComponents φ α hnat).α T x = α T x := by
  apply Iso.ext
  change (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α hnat).iso ⟨T⟩)).hom.app
      (ULift.up (Discrete.mk x)) = (α T x).hom
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

private theorem etaleSiteHom_α_hom_eq {X : SchPseudofunctor.{u}}
    {U V : AlgebraicSpaceEtaleObject X} (f : U ⟶ V) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (f.α T x).hom = (f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
  change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨T⟩)).hom.app _ = _
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]

private theorem etaleSiteHom_α_inv_eq {X : SchPseudofunctor.{u}}
    {U V : AlgebraicSpaceEtaleObject X} (f : U ⟶ V) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (f.α T x).inv = (f.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
  change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨T⟩)).inv.app _ = _
  rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]

private theorem etaleSiteHom_comp_α {X : SchPseudofunctor.{u}}
    {A B C : AlgebraicSpaceEtaleObject X} (f : A ⟶ B) (g : B ⟶ C)
    (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T) :
    ((f ≫ g).α T x).hom = (f.α T x).hom ≫ (g.α T (f.φ.hom.app T x)).hom := by
  change ((EtaleSiteHom.ofComponents (f.φ ≫ g.φ)
    (fun T x => f.α T x ≪≫ g.α T (f.φ.hom.app T x)) _).α T x).hom = _
  rw [etaleSiteHom_α_ofComponents]
  rfl

private theorem etaleSiteHom_id_α {X : SchPseudofunctor.{u}}
    (A : AlgebraicSpaceEtaleObject X) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T) :
    ((𝟙 A : A ⟶ A).α T x).hom = 𝟙 _ := by
  change ((EtaleSiteHom.ofComponents (𝟙 A.V) (fun _ _ => Iso.refl _) _).α T x).hom = _
  rw [etaleSiteHom_α_ofComponents]
  rfl

private def overToSpaceEtaleObj {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U) :
    AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
  ⟨Z.left.V, CategoryTheory.Pseudofunctor.ofPresheafMap Z.hom.φ.hom,
    (isEtaleSpaceHom_iff Z.hom.φ).mp (etaleSiteHom_isEtale Y hY Z.hom)⟩

private def overToSpaceEtaleMap {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {Z₁ Z₂ : Over U} (a : Z₁ ⟶ Z₂) :
    overToSpaceEtaleObj hY U Z₁ ⟶ overToSpaceEtaleObj hY U Z₂ :=
  EtaleSiteHom.ofComponents a.left.φ
    (fun T x => eqToIso (congrArg (fun y => ULift.up (Discrete.mk y))
      (congrArg (fun (k : Z₁.left ⟶ U) => k.φ.hom.app T x) a.w.symm)))
    (fun _ _ => Subsingleton.elim _ _)

private def overToSpaceEtale {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    Over U ⥤ AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor where
  obj := overToSpaceEtaleObj hY U
  map := overToSpaceEtaleMap hY U
  map_id _Z := EtaleSiteHom.ext_α rfl (fun _ _ => heq_of_eq (Subsingleton.elim _ _))
  map_comp _ _ := EtaleSiteHom.ext_α rfl (fun _ _ => heq_of_eq (Subsingleton.elim _ _))

private def overPostcompRawIsoHom {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U) :
    Z.left ⟶ (⟨Z.left.V, ((overToSpaceEtale hY U).obj Z).v.vcomp U.v,
      compositionRepresentableEtale ((overToSpaceEtale hY U).obj Z).v U.v
        ((overToSpaceEtale hY U).obj Z).isEtale U.isEtale⟩ :
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
  EtaleSiteHom.ofComponents (𝟙 Z.left.V) (fun T x => Z.hom.α T x) (fun {T T'} u x => by
    have hnat := Z.hom.α_naturality u x
    refine hnat.trans ?_
    congr 1
    change (U.v.app ⟨T'⟩).toFunctor.map _ ≫ (U.v.naturality u.toLoc).hom.toNatTrans.app _ =
      (((CategoryTheory.Pseudofunctor.ofPresheafMap Z.hom.φ.hom).vcomp U.v).app ⟨T'⟩).toFunctor.map
        (⟨rfl⟩ : ULift.up (Discrete.mk (Z.left.V.obj.map u x)) ⟶
          ULift.up (Discrete.mk (Z.left.V.obj.map u x))) ≫
      (((CategoryTheory.Pseudofunctor.ofPresheafMap Z.hom.φ.hom).vcomp U.v).naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk x))
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl)

private def overPostcompRawIsoInv {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U) :
    (⟨Z.left.V, ((overToSpaceEtale hY U).obj Z).v.vcomp U.v,
      compositionRepresentableEtale ((overToSpaceEtale hY U).obj Z).v U.v
        ((overToSpaceEtale hY U).obj Z).isEtale U.isEtale⟩ :
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ Z.left :=
  EtaleSiteHom.ofComponents (𝟙 Z.left.V) (fun T x => (Z.hom.α T x).symm) (fun {T T'} u x => by
    have hnat := (overPostcompRawIsoHom hY U Z).α_naturality u x
    dsimp only [overPostcompRawIsoHom] at hnat
    rw [etaleSiteHom_α_ofComponents, etaleSiteHom_α_ofComponents] at hnat
    have h1 := congrArg
      (fun k => (Z.hom.α T' (Z.left.V.obj.map u x)).inv ≫ k ≫
        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (Z.hom.α T x).inv) hnat
    dsimp only at h1
    simp only [Category.assoc] at h1
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id] at h1
    erw [Category.comp_id, Iso.inv_hom_id_assoc] at h1
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact h1.symm)

private def overPostcompRawIso {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U) :
    Z.left ≅ (⟨Z.left.V, ((overToSpaceEtale hY U).obj Z).v.vcomp U.v,
      compositionRepresentableEtale ((overToSpaceEtale hY U).obj Z).v U.v
        ((overToSpaceEtale hY U).obj Z).isEtale U.isEtale⟩ :
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) where
  hom := overPostcompRawIsoHom hY U Z
  inv := overPostcompRawIsoInv hY U Z
  hom_inv_id := by
    apply EtaleSiteHom.ext_α (Category.id_comp (𝟙 Z.left.V))
    intro T x
    refine heq_of_eq ?_
    rw [etaleSiteHom_comp_α, etaleSiteHom_id_α]
    change ((overPostcompRawIsoHom hY U Z).α T x).hom ≫
        ((overPostcompRawIsoInv hY U Z).α T x).hom = 𝟙 _
    dsimp only [overPostcompRawIsoHom, overPostcompRawIsoInv]
    rw [etaleSiteHom_α_ofComponents, etaleSiteHom_α_ofComponents]
    exact (Z.hom.α T x).hom_inv_id
  inv_hom_id := by
    apply EtaleSiteHom.ext_α (Category.id_comp (𝟙 Z.left.V))
    intro T x
    refine heq_of_eq ?_
    rw [etaleSiteHom_comp_α, etaleSiteHom_id_α]
    change ((overPostcompRawIsoInv hY U Z).α T x).hom ≫
        ((overPostcompRawIsoHom hY U Z).α T x).hom = 𝟙 _
    dsimp only [overPostcompRawIsoHom, overPostcompRawIsoInv]
    rw [etaleSiteHom_α_ofComponents, etaleSiteHom_α_ofComponents]
    exact (Z.hom.α T x).inv_hom_id

private def overPostcompIso {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U) :
    Z.left ≅ (etalePostcompFunctor U.v U.isEtale).obj ((overToSpaceEtale hY U).obj Z) :=
  overPostcompRawIso hY U Z ≪≫
    eqToIso (etalePostcompFunctor_obj U.v U.isEtale ((overToSpaceEtale hY U).obj Z)).symm

private theorem overPostcompRawIso_hom_α {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U)
    (T : Scheme.{u}ᵒᵖ) (x : Z.left.V.obj.obj T) :
    ((overPostcompRawIso hY U Z).hom.α T x) = Z.hom.α T x := by
  dsimp only [overPostcompRawIso, overPostcompRawIsoHom]
  exact etaleSiteHom_α_ofComponents _ _ _ T x

private theorem overPostcompRawIso_inv_φ {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U) :
    (overPostcompRawIso hY U Z).inv.φ = 𝟙 Z.left.V := rfl

private theorem overPostcompRawIso_inv_α {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U)
    (T : Scheme.{u}ᵒᵖ) (x : Z.left.V.obj.obj T) :
    ((overPostcompRawIso hY U Z).inv.α T x).hom = (Z.hom.α T x).inv := by
  dsimp only [overPostcompRawIso, overPostcompRawIsoInv]
  rw [etaleSiteHom_α_ofComponents]
  rfl

private theorem etaleSiteHom_eq_eqToHom_comp {X : SchPseudofunctor.{u}}
    {A₁ A₂ B : AlgebraicSpaceEtaleObject X} (h : A₁ = A₂)
    (f : A₁ ⟶ B) (g : A₂ ⟶ B)
    (hφ : HEq f.φ g.φ) (hiso : HEq f.iso.hom g.iso.hom) :
    f = eqToHom h ≫ g := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  cases f with | mk φ₁ iso₁ =>
  cases g with | mk φ₂ iso₂ =>
  dsimp only at hφ hiso
  obtain rfl : φ₁ = φ₂ := eq_of_heq hφ
  congr 1
  exact Iso.ext (eq_of_heq hiso)

private theorem etalePostcompSectionPairToHom_eq {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
    (p : (sectionPairPresheaf U.v V hY (algebraicSpace_isDeligneMumford U.V)).obj (op W))
    (g : (⟨W.V, W.v.vcomp U.v,
      compositionRepresentableEtale W.v U.v W.isEtale U.isEtale⟩ :
        AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ V)
    (hφ : g.φ = p.1) (hiso : HEq g.iso.hom p.2.inv) :
    etalePostcompSectionPairToHom hY (algebraicSpace_isDeligneMumford U.V) U.v U.isEtale p =
      eqToHom (etalePostcompFunctor_obj U.v U.isEtale W) ≫ g :=
  etaleSiteHom_eq_eqToHom_comp (etalePostcompFunctor_obj U.v U.isEtale W)
    (etalePostcompSectionPairToHom hY (algebraicSpace_isDeligneMumford U.V) U.v U.isEtale p) g
    ((etalePostcompSectionPairToHom_φ_heq hY (algebraicSpace_isDeligneMumford U.V)
      U.v U.isEtale p).trans (heq_of_eq hφ.symm))
    ((etalePostcompSectionPairToHom_iso_hom_heq hY (algebraicSpace_isDeligneMumford U.V)
      U.v U.isEtale p).trans hiso.symm)

private theorem heq_comp_of_iso_heq_eqToIso {C : Type*} [Category C]
    {A B C₁ C₂ : C} (f : A ⟶ B) (e : B ≅ C₁) (hB : B = C₂) (hC : C₁ = C₂)
    (he : HEq e (eqToIso hB)) : HEq (f ≫ e.hom) f := by
  subst hC hB
  rw [eq_of_heq he]
  exact heq_of_eq (Category.comp_id f)

private theorem mapIso_eqToIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} (h : X = Y) : F.mapIso (eqToIso h) = eqToIso (congrArg F.obj h) := by
  subst h; simp

private theorem overPostcompIso_naturality {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {Z₁ Z₂ : Over U} (a : Z₁ ⟶ Z₂) :
    a.left ≫ (overPostcompIso hY U Z₂).hom =
      (overPostcompIso hY U Z₁).hom ≫
        (etalePostcompFunctor U.v U.isEtale).map ((overToSpaceEtale hY U).map a) := by
  have hobj₁ := etalePostcompFunctor_obj U.v U.isEtale ((overToSpaceEtale hY U).obj Z₁)
  have hobj₂ := etalePostcompFunctor_obj U.v U.isEtale ((overToSpaceEtale hY U).obj Z₂)
  have hmapφ := etalePostcompFunctor_map_φ U.v U.isEtale ((overToSpaceEtale hY U).map a)
  have hmapα := etalePostcompFunctor_map_α_heq U.v U.isEtale ((overToSpaceEtale hY U).map a)
  have hstep : ∀ {F₁ F₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (h₁ : F₁ = ⟨Z₁.left.V, ((overToSpaceEtale hY U).obj Z₁).v.vcomp U.v,
        compositionRepresentableEtale ((overToSpaceEtale hY U).obj Z₁).v U.v
          ((overToSpaceEtale hY U).obj Z₁).isEtale U.isEtale⟩)
      (h₂ : F₂ = ⟨Z₂.left.V, ((overToSpaceEtale hY U).obj Z₂).v.vcomp U.v,
        compositionRepresentableEtale ((overToSpaceEtale hY U).obj Z₂).v U.v
          ((overToSpaceEtale hY U).obj Z₂).isEtale U.isEtale⟩)
      (m : F₁ ⟶ F₂)
      (hmφ : HEq m.φ ((overToSpaceEtale hY U).map a).φ)
      (hmα : ∀ (T : Scheme.{u}ᵒᵖ) (x : F₁.V.obj.obj T),
        HEq (m.α T x)
          ((U.v.app ⟨T⟩).toFunctor.mapIso
            (((overToSpaceEtale hY U).map a).α T
              ((eqToHom (congrArg AlgebraicSpaceEtaleObject.V h₁)).hom.app T x)))),
      a.left ≫ (overPostcompRawIso hY U Z₂ ≪≫ eqToIso h₂.symm).hom =
        (overPostcompRawIso hY U Z₁ ≪≫ eqToIso h₁.symm).hom ≫ m := by
    intro F₁ F₂ h₁ h₂ m hmφ hmα
    subst h₁ h₂
    simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
    have hmφ_eq : m.φ = a.left.φ := eq_of_heq hmφ
    apply EtaleSiteHom.ext_α
    · change a.left.φ ≫ 𝟙 Z₂.left.V = 𝟙 Z₁.left.V ≫ m.φ
      rw [hmφ_eq, Category.comp_id, Category.id_comp]
    · intro T x
      have hcomp : ((a.left ≫ Z₂.hom).α T x).hom ≍ (Z₁.hom.α T x).hom := by rw [a.w]
      rw [etaleSiteHom_comp_α] at hcomp
      have hG : (((overToSpaceEtale hY U).map a).α T x) =
          eqToIso (congrArg (fun y => ULift.up (Discrete.mk y))
            (congrArg (fun (k : Z₁.left ⟶ U) => k.φ.hom.app T x) a.w.symm)) :=
        Iso.ext (Subsingleton.elim _ _)
      have hmα' : HEq (m.α T x)
          (eqToIso (congrArg (U.v.app ⟨T⟩).toFunctor.obj
            (congrArg (fun y => ULift.up (Discrete.mk y))
              (congrArg (fun (k : Z₁.left ⟶ U) => k.φ.hom.app T x) a.w.symm)))) := by
        have h0 := hmα T x
        change HEq (m.α T x)
          ((U.v.app ⟨T⟩).toFunctor.mapIso (((overToSpaceEtale hY U).map a).α T x)) at h0
        rw [hG, mapIso_eqToIso] at h0
        exact h0
      have hC : ((U.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (Z₂.hom.φ.hom.app T (m.φ.hom.app T x))))) =
          ((U.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (Z₂.hom.φ.hom.app T (a.left.φ.hom.app T x))))) := by
        rw [hmφ_eq]
      rw [etaleSiteHom_comp_α, etaleSiteHom_comp_α, overPostcompRawIso_hom_α, overPostcompRawIso_hom_α]
      change (a.left.α T x).hom ≫ (Z₂.hom.α T (a.left.φ.hom.app T x)).hom ≍
        (Z₁.hom.α T x).hom ≫ (m.α T x).hom
      refine HEq.trans hcomp ?_
      exact (heq_comp_of_iso_heq_eqToIso (Z₁.hom.α T x).hom (m.α T x) _ hC hmα').symm
  exact hstep hobj₁ hobj₂ _ hmapφ hmapα

private theorem sheafOfModules_hom_app_eq {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}}
    {M N : SheafOfModules.{u + 1} R} {f g : M ⟶ N} (h : f = g)
    (X : Cᵒᵖ) (x : M.val.obj X) : f.val.app X x = g.val.app X x := by
  subst h; rfl

private theorem sheafOfModules_comp_eq_id_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}}
    {M N : SheafOfModules.{u + 1} R} {f : M ⟶ N} {g : N ⟶ M}
    (h : f ≫ g = 𝟙 M) (X : Cᵒᵖ) (x : M.val.obj X) :
    g.val.app X (f.val.app X x) = x := by
  have h1 := sheafOfModules_hom_app_eq h X x
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply] at h1
  exact h1.trans (ModuleCat.id_apply (M.val.obj X) x)

private theorem presheafOfModules_map_comp_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (M : PresheafOfModules.{u + 1} R)
    {A B D : Cᵒᵖ} (f : A ⟶ B) (g : B ⟶ D) (x : M.obj A) :
    M.map g (M.map f x) = M.map (f ≫ g) x :=
  (ConcreteCategory.congr_hom (M.map_comp f g) x).symm

private theorem presheafOfModules_map_id_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (M : PresheafOfModules.{u + 1} R)
    {A : Cᵒᵖ} (x : M.obj A) :
    M.map (𝟙 A) x = x :=
  ConcreteCategory.congr_hom (M.map_id A) x

private theorem presheafOfModules_naturality_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} {M₁ M₂ : PresheafOfModules.{u + 1} R}
    (φ : M₁ ⟶ M₂) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M₁.obj X) :
    φ.app Y (M₁.map f x) = M₂.map f (φ.app X x) :=
  ConcreteCategory.congr_hom (φ.naturality f) x

private theorem presheafOfModules_map_iso_hom_inv_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (M : PresheafOfModules.{u + 1} R)
    {A B : C} (η : A ≅ B) (x : M.obj (op A)) :
    M.map η.hom.op (M.map η.inv.op x) = x := by
  rw [presheafOfModules_map_comp_apply, ← op_comp, η.hom_inv_id, op_id,
    presheafOfModules_map_id_apply]

private noncomputable def chosenEtalePullbackIso {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    let hU := algebraicSpace_isDeligneMumford U.V
    letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
    Sheaf.modulePullback (Oet[Y]) (Oet[ofAlgSpace U.V]) E[U.v, hY, hU] ≅
      SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor U.v U.isEtale)
        (etalePostcompRingCatIso hY hU U.v U.isEtale).hom :=
  (etalePostcompPullbackIso_exists_evalForm hY (algebraicSpace_isDeligneMumford U.V)
    U.v U.isEtale (etalePostcomp_isContinuous hY (algebraicSpace_isDeligneMumford U.V)
      U.v U.isEtale)).choose

private theorem chosenEtalePullbackIso_eval {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (M : Mod[Y])
    (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    (p : (sectionPairPresheaf U.v V' hY (algebraicSpace_isDeligneMumford U.V)).obj (op W'))
    (s : M.val.obj (op V')) :
    ((chosenEtalePullbackIso hY U).hom.app M).val.app (op W')
        (etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V) M V' W' p s) =
      M.val.map (etalePostcompSectionPairToHom hY (algebraicSpace_isDeligneMumford U.V)
        U.v U.isEtale p).op s := by
  have h := (etalePostcompPullbackIso_exists_evalForm hY (algebraicSpace_isDeligneMumford U.V)
    U.v U.isEtale (etalePostcomp_isContinuous hY (algebraicSpace_isDeligneMumford U.V)
      U.v U.isEtale)).choose_spec M V' W' p s
  have heq : etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V) M V' W' p s =
      etaleSectionPullback U.v hY (algebraicSpace_isDeligneMumford U.V) M V' W' p s := by
    rw [etaleSectionPullback_apply, etaleSectionPullback_eq_eval,
      etaleEvalPub_apply, etaleEval_apply]
  rw [heq]
  exact h

private def etalePullbackHomToOverHomApp {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M)
    (Z : (Over U)ᵒᵖ) :
    (L.over U).val.obj Z ⟶ (M.over U).val.obj Z :=
  let hU := algebraicSpace_isDeligneMumford U.V
  letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
  let e := chosenEtalePullbackIso hY U
  let F := etalePostcompFunctor U.v U.isEtale
  let G := overToSpaceEtale hY U
  let ringIso := etalePostcompRingCatIso hY hU U.v U.isEtale
  ModuleCat.ofHom
    { toFun := fun m =>
        M.val.map (overPostcompIso hY U Z.unop).hom.op
          (((e.hom.app M).val.app (op (G.obj Z.unop)))
            (ψ.val.app (op (G.obj Z.unop))
              (((e.inv.app L).val.app (op (G.obj Z.unop)))
                (L.val.map (overPostcompIso hY U Z.unop).inv.op m))))
      map_add' := fun m₁ m₂ => by
        simp only [map_add]
      map_smul' := fun r m => by
        dsimp only [RingHom.id_apply]
        let ε := overPostcompIso hY U Z.unop
        let r' : (ringCatSheaf Oet[Y]).obj.obj (op (F.obj (G.obj Z.unop))) :=
          (ringCatSheaf Oet[Y]).obj.map ε.inv.op r
        let rU : (ringCatSheaf Oet[ofAlgSpace U.V]).obj.obj (op (G.obj Z.unop)) :=
          ringIso.inv.hom.app (op (G.obj Z.unop)) r'
        have hr_cancel : ringIso.hom.hom.app (op (G.obj Z.unop)) rU = r' :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.inv_hom_id)
              (op (G.obj Z.unop))) r'
        have hL : L.val.map ε.inv.op (r • m) = r' • L.val.map ε.inv.op m :=
          L.val.map_smul ε.inv.op r m
        have hsmul1 : ((e.inv.app L).val.app (op (G.obj Z.unop)))
              (r' • L.val.map ε.inv.op m) =
            rU • ((e.inv.app L).val.app (op (G.obj Z.unop)))
              (L.val.map ε.inv.op m) := by
          have h := ((e.inv.app L).val.app (op (G.obj Z.unop))).hom.map_smul rU
            (L.val.map ε.inv.op m)
          change ((e.inv.app L).val.app (op (G.obj Z.unop)))
              (ringIso.hom.hom.app (op (G.obj Z.unop)) rU • L.val.map ε.inv.op m) = _ at h
          rw [hr_cancel] at h
          exact h
        have hsmul2 : ψ.val.app (op (G.obj Z.unop))
              (rU • ((e.inv.app L).val.app (op (G.obj Z.unop)))
                (L.val.map ε.inv.op m)) =
            rU • ψ.val.app (op (G.obj Z.unop))
              (((e.inv.app L).val.app (op (G.obj Z.unop)))
                (L.val.map ε.inv.op m)) :=
          (ψ.val.app (op (G.obj Z.unop))).hom.map_smul rU _
        let xM : M.val.obj (op (F.obj (G.obj Z.unop))) :=
          ((e.hom.app M).val.app (op (G.obj Z.unop)))
            (ψ.val.app (op (G.obj Z.unop))
              (((e.inv.app L).val.app (op (G.obj Z.unop)))
                (L.val.map ε.inv.op m)))
        have hsmul3 :
            (((e.hom.app M).val.app (op (G.obj Z.unop)))
              (rU • ψ.val.app (op (G.obj Z.unop))
                (((e.inv.app L).val.app (op (G.obj Z.unop)))
                  (L.val.map ε.inv.op m))) : M.val.obj (op (F.obj (G.obj Z.unop)))) =
            r' • xM := by
          have h := ((e.hom.app M).val.app (op (G.obj Z.unop))).hom.map_smul rU
            (ψ.val.app (op (G.obj Z.unop))
              (((e.inv.app L).val.app (op (G.obj Z.unop)))
                (L.val.map ε.inv.op m)))
          change _ = (ringIso.hom.hom.app (op (G.obj Z.unop)) rU) • xM at h
          rw [hr_cancel] at h
          exact h
        have hM : M.val.map ε.hom.op (r' • xM) =
            ((ringCatSheaf Oet[Y]).obj.map ε.hom.op r') • M.val.map ε.hom.op xM :=
          M.val.map_smul ε.hom.op r' xM
        have hr_back : (ringCatSheaf Oet[Y]).obj.map ε.hom.op r' = r := by
          let r0 : (ringCatSheaf Oet[Y]).obj.obj (op Z.unop.left) := r
          change ((ringCatSheaf Oet[Y]).obj.map ε.inv.op ≫
            (ringCatSheaf Oet[Y]).obj.map ε.hom.op) r0 = r0
          rw [← CategoryTheory.Functor.map_comp, ← op_comp, ε.hom_inv_id, op_id,
            CategoryTheory.Functor.map_id]
          rfl
        calc M.val.map ε.hom.op
              (((e.hom.app M).val.app (op (G.obj Z.unop)))
                (ψ.val.app (op (G.obj Z.unop))
                  (((e.inv.app L).val.app (op (G.obj Z.unop)))
                    (L.val.map ε.inv.op (r • m)))))
            = M.val.map ε.hom.op
                (((e.hom.app M).val.app (op (G.obj Z.unop)))
                  (ψ.val.app (op (G.obj Z.unop))
                    (((e.inv.app L).val.app (op (G.obj Z.unop)))
                      (r' • L.val.map ε.inv.op m)))) := by rw [hL]
          _ = M.val.map ε.hom.op
                (((e.hom.app M).val.app (op (G.obj Z.unop)))
                  (ψ.val.app (op (G.obj Z.unop))
                    (rU • ((e.inv.app L).val.app (op (G.obj Z.unop)))
                      (L.val.map ε.inv.op m)))) := by rw [hsmul1]
          _ = M.val.map ε.hom.op
                (((e.hom.app M).val.app (op (G.obj Z.unop)))
                  (rU • ψ.val.app (op (G.obj Z.unop))
                    (((e.inv.app L).val.app (op (G.obj Z.unop)))
                      (L.val.map ε.inv.op m)))) := by rw [hsmul2]
          _ = M.val.map ε.hom.op (r' • xM) := congrArg (M.val.map ε.hom.op) hsmul3
          _ = ((ringCatSheaf Oet[Y]).obj.map ε.hom.op r') • M.val.map ε.hom.op xM := hM
          _ = r • M.val.map ε.hom.op xM := congrArg (· • M.val.map ε.hom.op xM) hr_back }

private theorem etalePullbackHomToOverHomApp_apply {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M)
    (Z : (Over U)ᵒᵖ) (m : (L.over U).val.obj Z) :
    let hU := algebraicSpace_isDeligneMumford U.V
    letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
    let e := chosenEtalePullbackIso hY U
    let G := overToSpaceEtale hY U
    (etalePullbackHomToOverHomApp hY U ψ Z) m =
      M.val.map (overPostcompIso hY U Z.unop).hom.op
        (((e.hom.app M).val.app (op (G.obj Z.unop)))
          (ψ.val.app (op (G.obj Z.unop))
            (((e.inv.app L).val.app (op (G.obj Z.unop)))
              (L.val.map (overPostcompIso hY U Z.unop).inv.op m)))) :=
  rfl

private theorem etalePullbackHomToOverHom_naturality {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M)
    {Z₂ Z₁ : (Over U)ᵒᵖ} (a : Z₂ ⟶ Z₁) :
    (L.over U).val.map a ≫
        (ModuleCat.restrictScalars (((ringCatSheaf Oet[Y]).over U).obj.map a).hom).map
          (etalePullbackHomToOverHomApp hY U ψ Z₁) =
      etalePullbackHomToOverHomApp hY U ψ Z₂ ≫ (M.over U).val.map a := by
  let hU := algebraicSpace_isDeligneMumford U.V
  letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
  let e := chosenEtalePullbackIso hY U
  let F := etalePostcompFunctor U.v U.isEtale
  let G := overToSpaceEtale hY U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun m => ?_
  let ε₁ := overPostcompIso hY U Z₁.unop
  let ε₂ := overPostcompIso hY U Z₂.unop
  have hnat : a.unop.left ≫ ε₂.hom = ε₁.hom ≫ F.map (G.map a.unop) :=
    overPostcompIso_naturality hY U a.unop
  have hnat_inv : ε₁.inv ≫ a.unop.left = F.map (G.map a.unop) ≫ ε₂.inv := by
    calc ε₁.inv ≫ a.unop.left
        = ε₁.inv ≫ (a.unop.left ≫ ε₂.hom) ≫ ε₂.inv := by
          rw [Category.assoc, ε₂.hom_inv_id, Category.comp_id]
      _ = ε₁.inv ≫ (ε₁.hom ≫ F.map (G.map a.unop)) ≫ ε₂.inv := by rw [hnat]
      _ = F.map (G.map a.unop) ≫ ε₂.inv := by
          rw [← Category.assoc, ← Category.assoc, ε₁.inv_hom_id, Category.id_comp]
  have h1 : L.val.map ε₁.inv.op (L.val.map a.unop.left.op m) =
      L.val.map (F.map (G.map a.unop)).op (L.val.map ε₂.inv.op m) := by
    rw [presheafOfModules_map_comp_apply, presheafOfModules_map_comp_apply,
      ← op_comp, ← op_comp, hnat_inv]
  let x₀ := L.val.map ε₂.inv.op m
  let x₁ := ((e.inv.app L).val.app (op (G.obj Z₂.unop))) x₀
  let x₂ := ψ.val.app (op (G.obj Z₂.unop)) x₁
  have h2 := presheafOfModules_naturality_apply (e.inv.app L).val (G.map a.unop).op x₀
  have h3 := presheafOfModules_naturality_apply ψ.val (G.map a.unop).op x₁
  have h4 := presheafOfModules_naturality_apply (e.hom.app M).val (G.map a.unop).op x₂
  have h5 : M.val.map ε₁.hom.op
        (M.val.map (F.map (G.map a.unop)).op (((e.hom.app M).val.app (op (G.obj Z₂.unop))) x₂)) =
      M.val.map a.unop.left.op
        (M.val.map ε₂.hom.op (((e.hom.app M).val.app (op (G.obj Z₂.unop))) x₂)) := by
    rw [presheafOfModules_map_comp_apply, presheafOfModules_map_comp_apply,
      ← op_comp, ← op_comp, hnat]
  have hcomp :
      M.val.map ε₁.hom.op
        (((e.hom.app M).val.app (op (G.obj Z₁.unop)))
          (ψ.val.app (op (G.obj Z₁.unop))
            (((e.inv.app L).val.app (op (G.obj Z₁.unop)))
              (L.val.map ε₁.inv.op (L.val.map a.unop.left.op m))))) =
      M.val.map a.unop.left.op
        (M.val.map ε₂.hom.op (((e.hom.app M).val.app (op (G.obj Z₂.unop))) x₂)) :=
    (congrArg (fun t => M.val.map ε₁.hom.op (((e.hom.app M).val.app (op (G.obj Z₁.unop)))
        (ψ.val.app (op (G.obj Z₁.unop)) (((e.inv.app L).val.app (op (G.obj Z₁.unop))) t)))) h1).trans
    ((congrArg (fun t => M.val.map ε₁.hom.op (((e.hom.app M).val.app (op (G.obj Z₁.unop)))
        (ψ.val.app (op (G.obj Z₁.unop)) t))) h2).trans
    ((congrArg (fun t => M.val.map ε₁.hom.op (((e.hom.app M).val.app (op (G.obj Z₁.unop))) t)) h3).trans
    ((congrArg (M.val.map ε₁.hom.op) h4).trans h5)))
  exact (etalePullbackHomToOverHomApp_apply hY U ψ Z₁ _).trans
    (hcomp.trans (congrArg (M.val.map a.unop.left.op)
      (etalePullbackHomToOverHomApp_apply hY U ψ Z₂ m)).symm)

/-- Transport a morphism of étale module pullbacks along a chart `U : Y_et` to a morphism of
restricted modules `L.over U ⟶ M.over U` on the slice site `Over U`. -/
def etalePullbackHomToOverHom {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M) :
    L.over U ⟶ M.over U :=
  { val :=
      { app := etalePullbackHomToOverHomApp hY U ψ
        naturality := fun a => etalePullbackHomToOverHom_naturality hY U ψ a } }

private theorem etalePullbackHomToOverHom_val_app_apply {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M)
    (Z : (Over U)ᵒᵖ) (m : (L.over U).val.obj Z) :
    let hU := algebraicSpace_isDeligneMumford U.V
    letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
    let e := chosenEtalePullbackIso hY U
    let G := overToSpaceEtale hY U
    ((etalePullbackHomToOverHom hY U ψ).val.app Z) m =
      M.val.map (overPostcompIso hY U Z.unop).hom.op
        (((e.hom.app M).val.app (op (G.obj Z.unop)))
          (ψ.val.app (op (G.obj Z.unop))
            (((e.inv.app L).val.app (op (G.obj Z.unop)))
              (L.val.map (overPostcompIso hY U Z.unop).inv.op m)))) :=
  rfl

/-- `etalePullbackHomToOverHom` preserves identities. -/
theorem etalePullbackHomToOverHom_id {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (L : Mod[Y]) :
    etalePullbackHomToOverHom hY U (𝟙 ((P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L)) =
      𝟙 (L.over U) := by
  ext Z m
  let hU := algebraicSpace_isDeligneMumford U.V
  letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
  let e := chosenEtalePullbackIso hY U
  let G := overToSpaceEtale hY U
  let ε := overPostcompIso hY U Z.unop
  change L.val.map ε.hom.op
      (((e.hom.app L).val.app (op (G.obj Z.unop)))
        (((e.inv.app L).val.app (op (G.obj Z.unop))) (L.val.map ε.inv.op m))) = m
  have he : ((e.hom.app L).val.app (op (G.obj Z.unop)))
        (((e.inv.app L).val.app (op (G.obj Z.unop))) (L.val.map ε.inv.op m)) =
      L.val.map ε.inv.op m :=
    sheafOfModules_comp_eq_id_apply (e.inv_hom_id_app L) (op (G.obj Z.unop))
      (L.val.map ε.inv.op m)
  rw [he, presheafOfModules_map_comp_apply, ← op_comp, ε.hom_inv_id, op_id,
    presheafOfModules_map_id_apply]

/-- `etalePullbackHomToOverHom` preserves composition. -/
theorem etalePullbackHomToOverHom_comp {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M N : Mod[Y]}
    (ψ₁ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M)
    (ψ₂ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj N) :
    etalePullbackHomToOverHom hY U (ψ₁ ≫ ψ₂) =
      etalePullbackHomToOverHom hY U ψ₁ ≫ etalePullbackHomToOverHom hY U ψ₂ := by
  ext Z m
  let hU := algebraicSpace_isDeligneMumford U.V
  letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
  let e := chosenEtalePullbackIso hY U
  let G := overToSpaceEtale hY U
  let ε := overPostcompIso hY U Z.unop
  change N.val.map ε.hom.op
      (((e.hom.app N).val.app (op (G.obj Z.unop)))
        (ψ₂.val.app (op (G.obj Z.unop))
          (ψ₁.val.app (op (G.obj Z.unop))
            (((e.inv.app L).val.app (op (G.obj Z.unop))) (L.val.map ε.inv.op m))))) =
    N.val.map ε.hom.op
      (((e.hom.app N).val.app (op (G.obj Z.unop)))
        (ψ₂.val.app (op (G.obj Z.unop))
          (((e.inv.app M).val.app (op (G.obj Z.unop)))
            (M.val.map ε.inv.op
              (M.val.map ε.hom.op
                (((e.hom.app M).val.app (op (G.obj Z.unop)))
                  (ψ₁.val.app (op (G.obj Z.unop))
                    (((e.inv.app L).val.app (op (G.obj Z.unop))) (L.val.map ε.inv.op m)))))))))
  have hε : ∀ y, M.val.map ε.inv.op (M.val.map ε.hom.op y) = y := fun y => by
    rw [presheafOfModules_map_comp_apply, ← op_comp, ε.inv_hom_id, op_id,
      presheafOfModules_map_id_apply]
  have he : ∀ x, ((e.inv.app M).val.app (op (G.obj Z.unop)))
        (((e.hom.app M).val.app (op (G.obj Z.unop))) x) = x := fun x =>
    sheafOfModules_comp_eq_id_apply (e.hom_inv_id_app M) (op (G.obj Z.unop)) x
  rw [hε, he]

/-- Transport an isomorphism of étale module pullbacks along `U : Y_et` to `L.over U ≅ M.over U`. -/
def etalePullbackIsoToOverIso {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ≅
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M) :
    L.over U ≅ M.over U where
  hom := etalePullbackHomToOverHom hY U ψ.hom
  inv := etalePullbackHomToOverHom hY U ψ.inv
  hom_inv_id := by
    rw [← etalePullbackHomToOverHom_comp, ψ.hom_inv_id, etalePullbackHomToOverHom_id]
  inv_hom_id := by
    rw [← etalePullbackHomToOverHom_comp, ψ.inv_hom_id, etalePullbackHomToOverHom_id]

/-- `etalePullbackHomToOverHom` sends the pullback of a global morphism `b : L ⟶ M` to `b.over U`. -/
theorem etalePullbackHomToOverHom_map {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]} (b : L ⟶ M) :
    etalePullbackHomToOverHom hY U
        ((P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).map b) =
      b.over U := by
  ext Z m
  let hU := algebraicSpace_isDeligneMumford U.V
  letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
  let e := chosenEtalePullbackIso hY U
  let F := etalePostcompFunctor U.v U.isEtale
  let G := overToSpaceEtale hY U
  let ε := overPostcompIso hY U Z.unop
  change M.val.map ε.hom.op
      (((e.hom.app M).val.app (op (G.obj Z.unop)))
        ((((P(E[U.v, hY, hU])).map b).val.app (op (G.obj Z.unop)))
          (((e.inv.app L).val.app (op (G.obj Z.unop))) (L.val.map ε.inv.op m)))) =
    b.val.app (op Z.unop.left) m
  have hnat_e : ((e.hom.app M).val.app (op (G.obj Z.unop)))
        ((((P(E[U.v, hY, hU])).map b).val.app (op (G.obj Z.unop)))
          (((e.inv.app L).val.app (op (G.obj Z.unop))) (L.val.map ε.inv.op m))) =
      b.val.app (op (F.obj (G.obj Z.unop))) (L.val.map ε.inv.op m) := by
    have h1 := sheafOfModules_hom_app_eq (e.hom.naturality b) (op (G.obj Z.unop))
      (((e.inv.app L).val.app (op (G.obj Z.unop))) (L.val.map ε.inv.op m))
    have h2 := sheafOfModules_comp_eq_id_apply (e.inv_hom_id_app L) (op (G.obj Z.unop))
      (L.val.map ε.inv.op m)
    simp only [Stacks.Root.SheafOfModules.comp_val_app_apply] at h1
    rw [h1]
    exact congrArg (b.val.app (op (F.obj (G.obj Z.unop)))) h2
  rw [hnat_e]
  have hnat_b : M.val.map ε.hom.op (b.val.app (op (F.obj (G.obj Z.unop))) (L.val.map ε.inv.op m)) =
      b.val.app (op Z.unop.left) (L.val.map ε.hom.op (L.val.map ε.inv.op m)) :=
    (ConcreteCategory.congr_hom (b.val.naturality ε.hom.op) (L.val.map ε.inv.op m)).symm
  rw [hnat_b, presheafOfModules_map_comp_apply, ← op_comp, ε.hom_inv_id, op_id,
    presheafOfModules_map_id_apply]

private theorem exists_over_iso_of_spaceEtaleObj {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) :
    ∃ Z : Over U, Nonempty (W ≅ (overToSpaceEtale hY U).obj Z) := by
  let F := etalePostcompFunctor U.v U.isEtale
  let G := overToSpaceEtale hY U
  obtain ⟨hTerm⟩ := identityChart_isTerminal U.V
  let mkE0 : ∀ (I : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
      (hI : I = ⟨U.V, CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 U.V.obj),
        (isEtaleSpaceHom_iff (𝟙 U.V)).mp (iso_isEtaleSpaceHom (Iso.refl U.V))⟩),
      (⟨I.V, I.v.vcomp U.v,
        compositionRepresentableEtale I.v U.v I.isEtale U.isEtale⟩ :
        AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ U := fun I hI => by
    subst hI
    exact EtaleSiteHom.ofComponents (𝟙 U.V) (fun _ _ => Iso.refl _) (fun {T T'} u x => by
      change (((CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 U.V.obj)).vcomp U.v).naturality
          u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) =
        (𝟙 _) ≫ (U.v.app ⟨T'⟩).toFunctor.map _ ≫
          (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
        CategoryTheory.Functor.map_id, Category.id_comp]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      change (U.v.app ⟨T'⟩).toFunctor.map (𝟙 _) ≫
        (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp])
  let e₀Raw := mkE0 (identityChart U.V) (identityChart_eq U.V)
  have he₀Raw_φ : e₀Raw.φ = eqToHom (identityChart_underlying U.V) := by
    have hstep : ∀ (I : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
        (hI : I = ⟨U.V, CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 U.V.obj),
          (isEtaleSpaceHom_iff (𝟙 U.V)).mp (iso_isEtaleSpaceHom (Iso.refl U.V))⟩),
        (mkE0 I hI).φ = eqToHom (congrArg AlgebraicSpaceEtaleObject.V hI) := by
      intro I hI; subst hI; rfl
    exact hstep (identityChart U.V) (identityChart_eq U.V)
  let e₀Hom : F.obj (identityChart U.V) ⟶ U :=
    eqToHom (etalePostcompFunctor_obj U.v U.isEtale (identityChart U.V)) ≫ e₀Raw
  let t : W ⟶ identityChart U.V := hTerm.from W
  let W_raw : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨W.V, W.v.vcomp U.v,
      compositionRepresentableEtale W.v U.v W.isEtale U.isEtale⟩
  have hWobj : F.obj W = W_raw := etalePostcompFunctor_obj U.v U.isEtale W
  let Z : Over U := Over.mk (eqToHom hWobj.symm ≫ F.map t ≫ e₀Hom)
  have hZφ : Z.hom.φ = t.φ ≫ eqToHom (identityChart_underlying U.V) := by
    have hmapφ := etalePostcompFunctor_map_φ U.v U.isEtale t
    have hIobj := etalePostcompFunctor_obj U.v U.isEtale (identityChart U.V)
    have hstep : ∀ {FW FI : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        (hW : FW = W_raw)
        (hI : FI = ⟨(identityChart U.V).V, (identityChart U.V).v.vcomp U.v,
          compositionRepresentableEtale (identityChart U.V).v U.v
            (identityChart U.V).isEtale U.isEtale⟩)
        (m : FW ⟶ FI) (hm : HEq m.φ t.φ),
        (eqToHom hW.symm ≫ m ≫ eqToHom hI ≫ e₀Raw).φ =
          t.φ ≫ eqToHom (identityChart_underlying U.V) := by
      intro FW FI hW hI m hm
      subst hW hI
      simp only [eqToHom_refl, Category.id_comp]
      change m.φ ≫ e₀Raw.φ = t.φ ≫ eqToHom (identityChart_underlying U.V)
      rw [eq_of_heq hm, he₀Raw_φ]
    exact hstep hWobj hIobj (F.map t) hmapφ
  let ηHom : W ⟶ G.obj Z :=
    EtaleSiteHom.ofComponents (𝟙 W.V)
      (fun T y => by
        have h1 : (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
            ((identityChart U.V).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t.φ.hom.app T y))) := t.α T y
        have h2 : ((identityChart U.V).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t.φ.hom.app T y))) =
            ULift.up (Discrete.mk (Z.hom.φ.hom.app T y)) := by
          rw [hZφ]
          have hstep : ∀ (I : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
              (hI : I = ⟨U.V, CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 U.V.obj),
                (isEtaleSpaceHom_iff (𝟙 U.V)).mp (iso_isEtaleSpaceHom (Iso.refl U.V))⟩)
              (q : W.V ⟶ I.V),
              (I.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (q.hom.app T y))) =
                ULift.up (Discrete.mk ((q ≫ eqToHom (congrArg AlgebraicSpaceEtaleObject.V hI)).hom.app T y)) := by
            intro I hI q
            subst hI
            change ULift.up (Discrete.mk (q.hom.app T y)) =
              ULift.up (Discrete.mk ((q ≫ 𝟙 U.V).hom.app T y))
            simp
          exact hstep (identityChart U.V) (identityChart_eq U.V) t.φ
        exact h1 ≪≫ eqToIso h2)
      (fun _ _ => Subsingleton.elim _ _)
  have : IsIso ηHom.φ := by change IsIso (𝟙 W.V); infer_instance
  have : IsIso ηHom := etaleSiteHom_isIso_of_underlying_isIso ηHom
  exact ⟨Z, ⟨asIso ηHom⟩⟩

private theorem etalePullbackHomToOverHom_injective_on_over {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    {ψ₁ ψ₂ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M}
    (h : etalePullbackHomToOverHom hY U ψ₁ = etalePullbackHomToOverHom hY U ψ₂)
    (Z : Over U)
    (x : ((P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L).val.obj
      (op ((overToSpaceEtale hY U).obj Z))) :
    ψ₁.val.app (op ((overToSpaceEtale hY U).obj Z)) x =
      ψ₂.val.app (op ((overToSpaceEtale hY U).obj Z)) x := by
  let hU := algebraicSpace_isDeligneMumford U.V
  letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
  let e := chosenEtalePullbackIso hY U
  let G := overToSpaceEtale hY U
  let ε := overPostcompIso hY U Z
  let m : L.val.obj (op Z.left) :=
    L.val.map ε.hom.op (((e.hom.app L).val.app (op (G.obj Z))) x)
  have hm := congrArg (fun k : L.over U ⟶ M.over U => k.val.app (op Z) m) h
  rw [etalePullbackHomToOverHom_val_app_apply, etalePullbackHomToOverHom_val_app_apply] at hm
  have hL : ((e.inv.app L).val.app (op (G.obj Z))) (L.val.map ε.inv.op m) = x := by
    dsimp only [m]
    rw [presheafOfModules_map_comp_apply, ← op_comp, ε.inv_hom_id, op_id,
      presheafOfModules_map_id_apply]
    exact sheafOfModules_comp_eq_id_apply (e.hom_inv_id_app L) (op (G.obj Z)) x
  rw [hL] at hm
  have hm' := congrArg (fun y => ((e.inv.app M).val.app (op (G.obj Z))) (M.val.map ε.inv.op y)) hm
  dsimp only at hm'
  have hcancel : ∀ z, ((e.inv.app M).val.app (op (G.obj Z)))
      (M.val.map ε.inv.op (M.val.map ε.hom.op (((e.hom.app M).val.app (op (G.obj Z))) z))) = z := by
    intro z
    rw [presheafOfModules_map_comp_apply, ← op_comp, ε.inv_hom_id, op_id,
      presheafOfModules_map_id_apply]
    exact sheafOfModules_comp_eq_id_apply (e.hom_inv_id_app M) (op (G.obj Z)) z
  rw [hcancel, hcancel] at hm'
  exact hm'

/-- `etalePullbackHomToOverHom` is injective on morphisms of pulled-back modules. -/
theorem etalePullbackHomToOverHom_injective {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L M : Mod[Y]}
    {ψ₁ ψ₂ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M}
    (h : etalePullbackHomToOverHom hY U ψ₁ = etalePullbackHomToOverHom hY U ψ₂) :
    ψ₁ = ψ₂ := by
  let hU := algebraicSpace_isDeligneMumford U.V
  ext W x
  obtain ⟨Z, ⟨η⟩⟩ := exists_over_iso_of_spaceEtaleObj hY U W.unop
  let y := ((P(E[U.v, hY, hU])).obj L).val.map η.inv.op x
  have hnat1 := presheafOfModules_naturality_apply ψ₁.val η.hom.op y
  have hnat2 := presheafOfModules_naturality_apply ψ₂.val η.hom.op y
  have hcancelL : ((P(E[U.v, hY, hU])).obj L).val.map η.hom.op y = x :=
    presheafOfModules_map_iso_hom_inv_apply ((P(E[U.v, hY, hU])).obj L).val η x
  rw [hcancelL] at hnat1 hnat2
  rw [hnat1, hnat2, etalePullbackHomToOverHom_injective_on_over hY U h Z y]

private theorem etaleModuleTwoIso_symm_inv {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U) :
    (etaleModuleTwoIso f.iso.symm hY (algebraicSpace_isDeligneMumford W.V)).inv =
      (etaleModuleTwoIso f.iso hY (algebraicSpace_isDeligneMumford W.V)).hom := by
  let hW := algebraicSpace_isDeligneMumford W.V
  have h1 : etaleModuleTwoIso (f.iso ≪≫ f.iso.symm) hY hW =
      etaleModuleTwoIso f.iso hY hW ≪≫ etaleModuleTwoIso f.iso.symm hY hW := by
    rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq, etaleModuleTwoIso_eq,
      etaleRingedToposTwoCellIso_trans]
    exact Sheaf.modulePullback_coherence.2.1
      (etaleRingedToposTwoCellIso hY hW f.iso) (etaleRingedToposTwoCellIso hY hW f.iso.symm)
  rw [Iso.self_symm_id] at h1
  have hrefl : etaleModuleTwoIso (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory W.v) hY hW =
      Iso.refl _ := by
    rw [etaleModuleTwoIso_eq]
    have hring : etaleRingedToposTwoCellIso hY hW
          (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory W.v) =
        Sheaf.RingedToposMorphism.Iso.refl E[W.v, hY, hW] := by
      apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
      exact etaleRingedToposTwoCellIso_eqToIso_alpha hY hW rfl
    rw [hring]
    exact Sheaf.modulePullback_coherence.1 E[W.v, hY, hW]
  rw [hrefl] at h1
  have h2 := congrArg Iso.hom h1.symm
  simp only [Iso.trans_hom, Iso.refl_hom] at h2
  exact (cancel_mono (etaleModuleTwoIso f.iso.symm hY hW).hom).mp
    ((Iso.inv_hom_id _).trans h2.symm)

private theorem overBridge_tri_eval {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (hU : IsDeligneMumford (ofAlgSpace U.V)) (hW : IsDeligneMumford (ofAlgSpace W.V))
    (u : StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace U.V))
    (l : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace W.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor)) W.v (u.vcomp U.v))
    (hl : (etaleModuleTwoIso l.symm hY hW).inv = (etaleModuleTwoIso l hY hW).hom)
    (N : Mod[Y]) (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (AU : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    (AW : AlgebraicSpaceEtaleObject (ofAlgSpace W.V).toSchPseudofunctor)
    (sU : (sectionPairPresheaf U.v Z hY hU).obj (op AU))
    (t : (sectionPairPresheaf u AU hU hW).obj (op AW))
    (y : N.val.obj (op Z)) :
    let tri := (etaleModuleCompIso U.v u hY hU hW).symm ≪≫ etaleModuleTwoIso l.symm hY hW
    let sW : (sectionPairPresheaf W.v Z hY hW).obj (op AW) :=
      ⟨(etaleCompositeSectionPair U.v u hY hU hW Z AU AW sU t).1,
        (etaleCompositeSectionPair U.v u hY hU hW Z AU AW sU t).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) AW.v l.symm⟩
    (tri.inv.app N).val.app (op AW) (etaleSectionPullbackPub W.v hY hW N Z AW sW y) =
      etaleSectionPullbackPub u hU hW
        ((Oet[Y].modulePullback Oet[ofAlgSpace U.V] E[U.v, hY, hU]).obj N) AU AW t
        (etaleSectionPullbackPub U.v hY hU N Z AU sU y) := by
  intro tri sW
  have h1 := etaleSectionPullbackPub_twoIso_pub hY hW l N Z AW
    (etaleCompositeSectionPair U.v u hY hU hW Z AU AW sU t) y
  have h2 := etaleSectionPullbackPub_comp_pub U.v u hY hU hW N Z AU AW sU t y
  have hcomp : (tri.inv.app N).val.app (op AW) (etaleSectionPullbackPub W.v hY hW N Z AW sW y) =
      ((etaleModuleCompIso U.v u hY hU hW).hom.app N).val.app (op AW)
        (((etaleModuleTwoIso l hY hW).hom.app N).val.app (op AW)
          (etaleSectionPullbackPub W.v hY hW N Z AW sW y)) := by
    change (((etaleModuleTwoIso l.symm hY hW).inv.app N ≫
        (etaleModuleCompIso U.v u hY hU hW).hom.app N).val.app (op AW)) _ = _
    rw [Stacks.Root.SheafOfModules.comp_val_app_apply, hl]
  rw [hcomp, etaleModuleTwoIso_eq, h1, HodgeAtoms.etaleModuleCompIso_hom_app,
    Stacks.Root.SheafOfModules.comp_val_app_apply]
  exact h2

private def overBridgeRestrictT {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U) (Z : Over W) :
    (sectionPairPresheaf
      (CategoryTheory.Pseudofunctor.ofPresheafMap f.φ.hom :
        StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace U.V))
      ((overToSpaceEtale hY U).obj (Over.mk (Z.hom ≫ f)))
      (algebraicSpace_isDeligneMumford U.V)
      (algebraicSpace_isDeligneMumford W.V)).obj (op ((overToSpaceEtale hY W).obj Z)) :=
  ⟨𝟙 Z.left.V,
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun _ => Iso.refl _)
        (fun {X Y} g => by
          rcases X with ⟨⟨x⟩⟩
          rcases Y with ⟨⟨y⟩⟩
          have hxy : x = y := g.eq
          subst hxy
          have hg : g = 𝟙 _ := by rcases g with ⟨⟨⟩⟩; rfl
          rw [hg]
          simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Functor.comp_map]
          exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
            ((CategoryTheory.Functor.map_id _ _).trans
              ((CategoryTheory.Functor.map_id _ _).symm.trans
                (congrArg _ (CategoryTheory.Functor.map_id _ _).symm))))))
      (fun _ => by apply Cat.Hom₂.ext; ext x; exact Subsingleton.elim _ _)⟩

private theorem overBridgeRestrict_hsW {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U) (Z : Over W) :
    let hU := algebraicSpace_isDeligneMumford U.V
    let hW := algebraicSpace_isDeligneMumford W.V
    let u : StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace U.V) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap f.φ.hom
    let ZU : Over U := Over.mk (Z.hom ≫ f)
    let GU := overToSpaceEtale hY U
    let GW := overToSpaceEtale hY W
    let rawU := overPostcompRawIso hY U ZU
    let sU : (sectionPairPresheaf U.v Z.left hY hU).obj (op (GU.obj ZU)) :=
      ⟨rawU.inv.φ, rawU.inv.iso.symm⟩
    let t := overBridgeRestrictT hY f Z
    let sW : (sectionPairPresheaf W.v Z.left hY hW).obj (op (GW.obj Z)) :=
      ⟨(etaleCompositeSectionPair U.v u hY hU hW Z.left (GU.obj ZU) (GW.obj Z) sU t).1,
        (etaleCompositeSectionPair U.v u hY hU hW Z.left (GU.obj ZU) (GW.obj Z) sU t).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (GW.obj Z).v f.iso.symm⟩
    etalePostcompSectionPairToHom hY hW W.v W.isEtale sW = (overPostcompIso hY W Z).inv := by
  intro hU hW u ZU GU GW rawU sU t sW
  let rawW := overPostcompRawIso hY W Z
  apply etalePostcompSectionPairToHom_eq hY W sW rawW.inv
  · change rawW.inv.φ = (𝟙 Z.left.V) ≫ rawU.inv.φ
    rw [overPostcompRawIso_inv_φ, overPostcompRawIso_inv_φ, Category.id_comp]
    rfl
  · refine heq_of_eq ?_
    ext ⟨T⟩ ⟨⟨x⟩⟩
    change (rawW.inv.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (sW.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
    rw [← etaleSiteHom_α_hom_eq, overPostcompRawIso_inv_α]
    have hhom : (sW.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
        (Z.hom.α T x).hom := by
      change ((etaleCompositeSectionPair U.v u hY hU hW Z.left (GU.obj ZU) (GW.obj Z) sU t).2.hom.as.app
            ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (f.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (Z.hom.φ.hom.app T x))) =
        (Z.hom.α T x).hom
      rw [etaleCompositeSectionPair_snd_app]
      have hsU_app : (sU.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
          (Z.hom.α T x).hom ≫ (f.α T (Z.hom.φ.hom.app T x)).hom := by
        change (rawU.inv.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = _
        rw [← etaleSiteHom_α_inv_eq]
        have hinv := overPostcompRawIso_inv_α hY U ZU T x
        have hα : (rawU.inv.α T x).inv = (ZU.hom.α T x).hom := by
          apply (cancel_epi (rawU.inv.α T x).hom).mp
          rw [Iso.hom_inv_id, hinv, Iso.inv_hom_id]
        rw [hα]
        exact etaleSiteHom_comp_α Z.hom f T x
      have ht_app : (U.v.app ⟨T⟩).toFunctor.map
          ((t.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) = 𝟙 _ :=
        (U.v.app ⟨T⟩).toFunctor.map_id _
      have h1 : (sU.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (U.v.app ⟨T⟩).toFunctor.map
            ((t.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) =
          (Z.hom.α T x).hom ≫ (f.α T (Z.hom.φ.hom.app T x)).hom :=
        (congrArg ((sU.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫ ·)
          ht_app).trans ((Category.comp_id _).trans hsU_app)
      change ((sU.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (U.v.app ⟨T⟩).toFunctor.map
            ((t.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) ≫
          (f.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (Z.hom.φ.hom.app T x))) = _
      rw [h1, ← etaleSiteHom_α_inv_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hhi : (sW.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (sW.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ :=
      congrArg (fun k => (k.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) sW.2.hom_inv_id
    rw [hhom] at hhi
    exact (cancel_epi (Z.hom.α T x).hom).mp ((Iso.hom_inv_id _).trans hhi.symm)

private theorem overBridge_chosenIso_inv_eval {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (Z : Over U)
    (s : (sectionPairPresheaf U.v Z.left hY (algebraicSpace_isDeligneMumford U.V)).obj
      (op ((overToSpaceEtale hY U).obj Z)))
    (hs : etalePostcompSectionPairToHom hY (algebraicSpace_isDeligneMumford U.V) U.v U.isEtale s =
      (overPostcompIso hY U Z).inv)
    (N : Mod[Y]) (y : N.val.obj (op Z.left)) :
    let hU := algebraicSpace_isDeligneMumford U.V
    letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
    (((chosenEtalePullbackIso hY U).inv.app N).val.app (op ((overToSpaceEtale hY U).obj Z)))
        (N.val.map (overPostcompIso hY U Z).inv.op y) =
      etaleSectionPullbackPub U.v hY hU N Z.left ((overToSpaceEtale hY U).obj Z) s y := by
  intro hU
  letI := etalePostcomp_isContinuous hY hU U.v U.isEtale
  let eU := chosenEtalePullbackIso hY U
  let GU := overToSpaceEtale hY U
  let εU := overPostcompIso hY U Z
  have h1 : ((eU.hom.app N).val.app (op (GU.obj Z)))
        (etaleSectionPullbackPub U.v hY hU N Z.left (GU.obj Z) s y) =
      N.val.map εU.inv.op y := by
    have h0 := chosenEtalePullbackIso_eval hY U N Z.left (GU.obj Z) s y
    rw [hs] at h0
    exact h0
  exact (congrArg ((eU.inv.app N).val.app (op (GU.obj Z))) h1.symm).trans
    (sheafOfModules_comp_eq_id_apply (eU.hom_inv_id_app N) (op (GU.obj Z))
      (etaleSectionPullbackPub U.v hY hU N Z.left (GU.obj Z) s y))

/-- Restricting `etalePullbackHomToOverHom hY U ψ` along any morphism `f : W ⟶ U` in `Y_et`
corresponds to conjugating `(P(E[f.φ])).map ψ` by the étale module triangle isomorphism. -/
theorem etalePullbackHomToOverHom_restrict {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U) {L M : Mod[Y]}
    (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L ⟶
      (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M) :
    let u : StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace U.V) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap f.φ.hom
    let tri := (etaleModuleCompIso U.v u hY (algebraicSpace_isDeligneMumford U.V)
        (algebraicSpace_isDeligneMumford W.V)).symm ≪≫
      etaleModuleTwoIso f.iso.symm hY (algebraicSpace_isDeligneMumford W.V)
    (L.val.linearHom M).obj.map f.op
        ((L.linearHomObjEquiv M U).symm (etalePullbackHomToOverHom hY U ψ)) =
      (L.linearHomObjEquiv M W).symm (etalePullbackHomToOverHom hY W
        (tri.inv.app L ≫
          (P(E[u, algebraicSpace_isDeligneMumford U.V, algebraicSpace_isDeligneMumford W.V])).map ψ ≫
          tri.hom.app M)) := by
  intro u tri
  apply (L.linearHomObjEquiv M W).injective
  rw [Equiv.apply_symm_apply]
  ext Z m
  cases Z with | op Z =>
  cases Z with | mk left_obj _ hom_f =>
  let Z : Over W := Over.mk hom_f
  let ZU : Over U := Over.mk (hom_f ≫ f)
  have hLHS :
      ((L.linearHomObjEquiv M W ((L.val.linearHom M).obj.map f.op
        ((L.linearHomObjEquiv M U).symm (etalePullbackHomToOverHom hY U ψ)))).val.app (op Z)) m =
      ((etalePullbackHomToOverHom hY U ψ).val.app (op ZU)) m := by
    rw [SheafOfModules.linearHomObjEquiv_map_app]
    simp only [Equiv.apply_symm_apply]
    rfl
  change ((L.linearHomObjEquiv M W ((L.val.linearHom M).obj.map f.op
      ((L.linearHomObjEquiv M U).symm (etalePullbackHomToOverHom hY U ψ)))).val.app (op Z)) m =
    ((etalePullbackHomToOverHom hY W
      (tri.inv.app L ≫
        (P(E[u, algebraicSpace_isDeligneMumford U.V, algebraicSpace_isDeligneMumford W.V])).map ψ ≫
        tri.hom.app M)).val.app (op Z)) m
  rw [hLHS]
  letI := etalePostcomp_isContinuous hY (algebraicSpace_isDeligneMumford U.V) U.v U.isEtale
  letI := etalePostcomp_isContinuous hY (algebraicSpace_isDeligneMumford W.V) W.v W.isEtale
  let eU := chosenEtalePullbackIso hY U
  let GU := overToSpaceEtale hY U
  let GW := overToSpaceEtale hY W
  let rawU := overPostcompRawIso hY U ZU
  let εU := overPostcompIso hY U ZU
  let εW := overPostcompIso hY W Z
  let sU : (sectionPairPresheaf U.v Z.left hY (algebraicSpace_isDeligneMumford U.V)).obj
      (op (GU.obj ZU)) :=
    ⟨rawU.inv.φ, rawU.inv.iso.symm⟩
  have hsU : etalePostcompSectionPairToHom hY (algebraicSpace_isDeligneMumford U.V)
      U.v U.isEtale sU = εU.inv :=
    etalePostcompSectionPairToHom_eq hY U sU rawU.inv rfl HEq.rfl
  let t := overBridgeRestrictT hY f Z
  let sW : (sectionPairPresheaf W.v Z.left hY (algebraicSpace_isDeligneMumford W.V)).obj
      (op (GW.obj Z)) :=
    ⟨(etaleCompositeSectionPair U.v u hY (algebraicSpace_isDeligneMumford U.V)
        (algebraicSpace_isDeligneMumford W.V) Z.left (GU.obj ZU) (GW.obj Z) sU t).1,
      (etaleCompositeSectionPair U.v u hY (algebraicSpace_isDeligneMumford U.V)
        (algebraicSpace_isDeligneMumford W.V) Z.left (GU.obj ZU) (GW.obj Z) sU t).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (GW.obj Z).v f.iso.symm⟩
  have hsW : etalePostcompSectionPairToHom hY (algebraicSpace_isDeligneMumford W.V)
      W.v W.isEtale sW = εW.inv :=
    overBridgeRestrict_hsW hY f Z
  let n : M.val.obj (op Z.left) := ((etalePullbackHomToOverHom hY U ψ).val.app (op ZU)) m
  have hψxU : ψ.val.app (op (GU.obj ZU))
        (etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V)
          L Z.left (GU.obj ZU) sU m) =
      etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V)
        M Z.left (GU.obj ZU) sU n := by
    have hM : ((eU.inv.app M).val.app (op (GU.obj ZU))) (M.val.map εU.inv.op n) =
        etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V)
          M Z.left (GU.obj ZU) sU n :=
      overBridge_chosenIso_inv_eval hY U ZU sU hsU M n
    have hL : ((eU.inv.app L).val.app (op (GU.obj ZU))) (L.val.map εU.inv.op m) =
        etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V)
          L Z.left (GU.obj ZU) sU m :=
      overBridge_chosenIso_inv_eval hY U ZU sU hsU L m
    rw [← hM]
    dsimp only [n]
    rw [etalePullbackHomToOverHom_val_app_apply hY U ψ (op ZU) m]
    dsimp only [unop_op]
    rw [hL, presheafOfModules_map_comp_apply, ← op_comp, εU.inv_hom_id, op_id,
      presheafOfModules_map_id_apply]
    exact (sheafOfModules_comp_eq_id_apply (eU.hom_inv_id_app M) (op (GU.obj ZU))
      (ψ.val.app (op (GU.obj ZU))
        (etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V)
          L Z.left (GU.obj ZU) sU m))).symm
  change n = ((etalePullbackHomToOverHom hY W
      (tri.inv.app L ≫
        (P(E[u, algebraicSpace_isDeligneMumford U.V, algebraicSpace_isDeligneMumford W.V])).map ψ ≫
        tri.hom.app M)).val.app (op Z)) m
  rw [etalePullbackHomToOverHom_val_app_apply hY W _ (op Z) m]
  dsimp only [unop_op]
  rw [overBridge_chosenIso_inv_eval hY W Z sW hsW L m,
    Stacks.Root.SheafOfModules.comp_val_app_apply,
    Stacks.Root.SheafOfModules.comp_val_app_apply]
  have h1 := overBridge_tri_eval hY (algebraicSpace_isDeligneMumford U.V)
    (algebraicSpace_isDeligneMumford W.V) u f.iso (etaleModuleTwoIso_symm_inv hY f)
    L Z.left (GU.obj ZU) ((overToSpaceEtale hY W).obj Z) sU t m
  have h2 := (etaleSectionPullbackPub_naturality_pub u (algebraicSpace_isDeligneMumford U.V)
    (algebraicSpace_isDeligneMumford W.V) ψ (GU.obj ZU) ((overToSpaceEtale hY W).obj Z) t
    (etaleSectionPullbackPub U.v hY (algebraicSpace_isDeligneMumford U.V)
      L Z.left (GU.obj ZU) sU m)).symm
  have h3 := congrArg (etaleSectionPullbackPub u (algebraicSpace_isDeligneMumford U.V)
    (algebraicSpace_isDeligneMumford W.V)
    ((Oet[Y].modulePullback Oet[ofAlgSpace U.V]
      E[U.v, hY, algebraicSpace_isDeligneMumford U.V]).obj M)
    (GU.obj ZU) ((overToSpaceEtale hY W).obj Z) t) hψxU
  have h4 := (overBridge_tri_eval hY (algebraicSpace_isDeligneMumford U.V)
    (algebraicSpace_isDeligneMumford W.V) u f.iso (etaleModuleTwoIso_symm_inv hY f)
    M Z.left (GU.obj ZU) ((overToSpaceEtale hY W).obj Z) sU t n).symm
  have hstep :
      (((P(E[u, algebraicSpace_isDeligneMumford U.V, algebraicSpace_isDeligneMumford W.V])).map ψ).val.app
          (op ((overToSpaceEtale hY W).obj Z)))
        ((tri.inv.app L).val.app (op ((overToSpaceEtale hY W).obj Z))
          (etaleSectionPullbackPub W.v hY (algebraicSpace_isDeligneMumford W.V)
            L Z.left ((overToSpaceEtale hY W).obj Z) sW m)) =
      (tri.inv.app M).val.app (op ((overToSpaceEtale hY W).obj Z))
        (etaleSectionPullbackPub W.v hY (algebraicSpace_isDeligneMumford W.V)
          M Z.left ((overToSpaceEtale hY W).obj Z) sW n) :=
    (congrArg _ h1).trans (h2.trans (h3.trans h4))
  have htri_cancel : (tri.hom.app M).val.app (op ((overToSpaceEtale hY W).obj Z))
      ((tri.inv.app M).val.app (op ((overToSpaceEtale hY W).obj Z))
        (etaleSectionPullbackPub W.v hY (algebraicSpace_isDeligneMumford W.V)
          M Z.left ((overToSpaceEtale hY W).obj Z) sW n)) =
      etaleSectionPullbackPub W.v hY (algebraicSpace_isDeligneMumford W.V)
        M Z.left ((overToSpaceEtale hY W).obj Z) sW n :=
    sheafOfModules_comp_eq_id_apply (tri.inv_hom_id_app M) (op ((overToSpaceEtale hY W).obj Z))
      (etaleSectionPullbackPub W.v hY (algebraicSpace_isDeligneMumford W.V)
        M Z.left ((overToSpaceEtale hY W).obj Z) sW n)
  refine (congrArg (fun z => M.val.map εW.hom.op
    ((((chosenEtalePullbackIso hY W).hom.app M).val.app (op ((overToSpaceEtale hY W).obj Z)))
      ((tri.hom.app M).val.app (op ((overToSpaceEtale hY W).obj Z)) z))) hstep).trans ?_ |>.symm
  refine (congrArg (fun z => M.val.map εW.hom.op
    ((((chosenEtalePullbackIso hY W).hom.app M).val.app (op ((overToSpaceEtale hY W).obj Z))) z))
    htri_cancel).trans ?_
  rw [chosenEtalePullbackIso_eval, hsW, presheafOfModules_map_comp_apply,
    ← op_comp, εW.hom_inv_id, op_id, presheafOfModules_map_id_apply]

end HodgeAtoms
