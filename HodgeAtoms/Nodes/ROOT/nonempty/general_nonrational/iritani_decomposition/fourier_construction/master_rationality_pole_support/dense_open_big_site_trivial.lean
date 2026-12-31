module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stack_line_descent_of_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctor.IsoLocusProjectiveSections
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
private lemma schemeStack_hom_eq' {U W : Scheme.{u}}
    {a b : (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim (α := a.down ⟶ b.down) f g

set_option backward.isDefEq.respectTransparency false in
private lemma schemeStack_hom_base_eq {V : Scheme.{u}}
    {y' y : (schemeStack V).toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    f.base ≫ y.fiber.down.as = y'.fiber.down.as :=
  (Discrete.eq_of_hom (f.fiber : y'.fiber.down ⟶ _)).symm

set_option backward.isDefEq.respectTransparency false in
private def structureSheafRingEquivGamma (X : StackInGroupoids.{u})
    (x : X.toSchPseudofunctor.CoGrothendieck) :
    (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x) ≃+*
      Γ(x.base, ⊤) :=
  RingEquiv.refl _

set_option backward.isDefEq.respectTransparency false in
private lemma structureSheaf_pullback_smul_eq {X : StackInGroupoids.{u}} {V : Scheme.{u}}
    (LN : StackFiniteLocallyFreeModule X) (p_V : StackInGroupoids.Hom (schemeStack V) X)
    (y : (schemeStack V).toSchPseudofunctor.CoGrothendieck)
    (r : (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf (schemeStack V).toSchPseudofunctor
        (schemeStack V).isGroupoid)).obj.obj (op y))
    (s : (stackFiniteLocallyFree_pullback p_V LN).carrier.val.obj (op y)) :
    r • s = (r : (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
        (op ((Pseudofunctor.CoGrothendieck.map p_V).obj y))) •
      (s : LN.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map p_V).obj y))) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma vcomp_ofPresheafHom_naturality_app {X : StackInGroupoids.{u}}
    {U₁ U₂ : Scheme.{u}} (pr : U₁ ⟶ U₂) (p : StackInGroupoids.Hom (schemeStack U₂) X)
    {T T' : Scheme.{u}ᵒᵖ} (v : T ⟶ T') (g : T.unop ⟶ U₁) :
    (((ofPresheafHom (yoneda.map pr)).vcomp p).naturality v.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk g)) =
      (p.app ⟨T'⟩).toFunctor.map (eqToHom (by
        change (ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr)) :
            (schemeStack U₂).toSchPseudofunctor.obj ⟨T'⟩) =
          ULift.up (Discrete.mk (v.unop ≫ g ≫ pr))
        rw [Category.assoc])) ≫
      (p.naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g ≫ pr))) := by
  let p' : (Pseudofunctor.ofPresheaf (yoneda.obj U₂)).StrongTrans X.toSchPseudofunctor := p
  change (((ofPresheafHom (yoneda.map pr)).vcomp p').naturality v.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk g)) = _
  have h1 : (((ofPresheafHom (yoneda.map pr)).vcomp p').naturality v.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk g)) =
      (p.app ⟨T'⟩).toFunctor.map
        (((ofPresheafHom (yoneda.map pr)).naturality v.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk g))) ≫
      (p.naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g ≫ pr))) := by
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    simp only [Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
      Cat.associator_inv_app, eqToHom_refl, Category.id_comp, Category.comp_id]
    erw [Category.id_comp]
    rfl
  exact h1.trans (congrArg (· ≫ _) (congrArg (p.app ⟨T'⟩).toFunctor.map (schemeStack_hom_eq' _ _)))

/-- Helper: conjugating a vertical morphism in `CoGrothendieck` by `eqToHom` along equalities of
index parameters reduces to conjugating its fibre morphism by `eqToHom`. -/
private lemma coGroth_vertHom_eqToHom_conj {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} {F : Type*} (f : F → X.toSchPseudofunctor.obj ⟨op U⟩)
    {k₁ k₂ pr₁ pr₂ : F} (hk₁ : k₁ = pr₁) (hk₂ : k₂ = pr₂)
    (β₁ : f k₁ ⟶ f k₂) (β₂ : f pr₁ ⟶ f pr₂)
    (hβ : eqToHom (congrArg f hk₁.symm) ≫ β₁ = β₂ ≫ eqToHom (congrArg f hk₂.symm)) :
    (⟨𝟙 U, β₁ ≫ (X.toSchPseudofunctor.mapId ⟨op U⟩).inv.toNatTrans.app _⟩ :
      (⟨U, f k₁⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨U, f k₂⟩) ≫
      eqToHom (congrArg (fun k => (⟨U, f k⟩ : X.toSchPseudofunctor.CoGrothendieck)) hk₂) =
    eqToHom (congrArg (fun k => (⟨U, f k⟩ : X.toSchPseudofunctor.CoGrothendieck)) hk₁) ≫
    (⟨𝟙 U, β₂ ≫ (X.toSchPseudofunctor.mapId ⟨op U⟩).inv.toNatTrans.app _⟩ :
      (⟨U, f pr₁⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨U, f pr₂⟩) := by
  subst hk₁
  subst hk₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hβ ⊢
  rw [hβ]

/-- The `n`-fold tensor power of a Cartesian finite locally free module on a stack, matching
the recursion convention of `TauCeti.SheafOfModules.nFoldSheafTensorPower`. -/
def stackFiniteLocallyFree_natPow {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) : ℕ → StackFiniteLocallyFreeModule Z
  | 0 => stackFiniteLocallyFree_unit Z
  | 1 => L
  | n + 2 => stackFiniteLocallyFree_tensor L (stackFiniteLocallyFree_natPow L (n + 1))

/-- Every natural tensor power of a rank-one module has rank one. -/
private theorem stackFiniteLocallyFree_natPow_rank {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    (hL : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1) :
    ∀ (n : ℕ) (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_natPow L n).pullback x).rank t = 1
  | 0, x, t => stackFiniteLocallyFree_unit_rank Z x t
  | 1, x, t => hL x t
  | n + 2, x, t =>
      stackFiniteLocallyFree_tensor_rank_one L (stackFiniteLocallyFree_natPow L (n + 1)) 1
        hL (stackFiniteLocallyFree_natPow_rank L hL (n + 1)) x t

/-- Restriction of scalars along an isomorphism of sheaves of rings preserves the unit module. -/
private def restrictScalars_unit_iso {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{u + 1}} (e : R ≅ R') :
    (_root_.SheafOfModules.restrictScalars.{u + 1} e.inv).obj (_root_.SheafOfModules.unit R) ≅
      _root_.SheafOfModules.unit R' :=
  (_root_.SheafOfModules.fullyFaithfulForget R').preimageIso
    (PresheafOfModules.isoMk
      (fun U => ModuleCat.restrictScalarsIsoOfEquiv
        (ringEquivAt ((sheafToPresheaf J RingCat).mapIso e) U).symm)
      (by
        intro U V f
        ext x
        change (e.hom.hom.app V).hom ((R.obj.map f).hom x) =
          (R'.obj.map f).hom ((e.hom.hom.app U).hom x)
        exact ConcreteCategory.congr_hom (e.hom.hom.naturality f) x))

/-- Small étale restriction intertwines `stackFiniteLocallyFree_natPow` with
`TauCeti.SheafOfModules.nFoldSheafTensorPower`. -/
private theorem stackFiniteLocallyFree_toEtale_natPow_iso {Z : StackInGroupoids.{u}}
    (hZ : IsDeligneMumford Z) (L : StackFiniteLocallyFreeModule Z) :
    ∀ n : ℕ,
      let toComm := _root_.SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom
      let fromComm := _root_.SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv
      Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_natPow L n) ≅
        fromComm.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing Z.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale L)) n).1)
  | 0 => by
      intro toComm fromComm
      obtain ⟨hu⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Z)
      exact ⟨hu ≪≫ (restrictScalars_unit_iso (structureSheafComparison Z)).symm⟩
  | 1 => by
      intro toComm fromComm
      exact ⟨(sheafRestrictEquiv (structureSheafComparison Z)).unitIso.app
        (stackFiniteLocallyFree_toEtale L)⟩
  | n + 2 => by
      intro toComm fromComm
      obtain ⟨hih⟩ := stackFiniteLocallyFree_toEtale_natPow_iso hZ L (n + 1)
      obtain ⟨ht⟩ := stackFiniteLocallyFree_toEtale_tensor hZ L
        (stackFiniteLocallyFree_natPow L (n + 1))
      have hcomm : toComm.obj (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_natPow L (n + 1))) ≅
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing Z.toSchPseudofunctor)
            (toComm.obj (stackFiniteLocallyFree_toEtale L)) (n + 1)).1 :=
        toComm.mapIso hih ≪≫
          (sheafRestrictEquiv (structureSheafComparison Z)).counitIso.app _
      exact ⟨ht ≪≫ fromComm.mapIso (TauCeti.SheafOfModules.tensorProductCongrRight
        (structureSheafCommRing Z.toSchPseudofunctor) hcomm)⟩

/-- Helper: representable étale implies representable smooth. -/
private theorem isRepresentableWith_smooth_of_etale {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} (hf : IsRepresentableWith (HoldsViaSome @Etale) f) :
    IsRepresentableWith (HoldsViaSome @Smooth) f := by
  refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
  obtain ⟨R, π, hπ⟩ := hf.2.2 T t
  have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  exact ⟨R, π, inferInstance⟩

/-- Helper: for any open immersion `ι : V ⟶ U`, the induced morphism `ofPresheafHom (yoneda.map ι)`
is representable étale. -/
private theorem isRepresentableEtale_of_openImmersion {V U : Scheme.{u}} (ι : V ⟶ U)
    [IsOpenImmersion ι] :
    IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom (yoneda.map ι)) :=
  (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map ι)).1
    ((schemeYoneda_morphism_isEtale_iff U V ι).1 inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: on a scheme chart `W = (U, p)`, evaluating a compatible section at `(op U, 𝟙 U)` is
bijective onto sections of `M` at `uObj = (CoGrothendieck.map p).obj ⟨U, 𝟙 U⟩`. -/
private lemma evalAtId_bijective {X : StackInGroupoids.{u}}
    (M : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)))
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
    let W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U, p, hp⟩
    let j₀ : W.V.obj.Elements := W.V.obj.elementsMk (op U) (𝟙 U)
    Function.Bijective (fun s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M W) => s.1 j₀) := by
  intro W j₀
  let invFun : M.val.obj (op (etaleElemToCoGroth W j₀)) →
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor M W) := fun a =>
    ⟨fun j => M.val.presheaf.map
        (etaleElemHomToCoGroth W (⟨j.2.op, by change j.2 ≫ 𝟙 U = j.2; exact Category.comp_id _⟩ :
          j₀ ⟶ j)).op a, by
      intro j₁ j₂ g
      let h₁ : j₀ ⟶ j₁ := ⟨j₁.2.op, by change j₁.2 ≫ 𝟙 U = j₁.2; exact Category.comp_id _⟩
      let h₂ : j₀ ⟶ j₂ := ⟨j₂.2.op, by change j₂.2 ≫ 𝟙 U = j₂.2; exact Category.comp_id _⟩
      have hcomp : h₁ ≫ g = h₂ := by
        ext
        change g.hom.unop ≫ j₁.2 = j₂.2
        exact g.2
      show M.val.presheaf.map (etaleElemHomToCoGroth W g).op
          (M.val.presheaf.map (etaleElemHomToCoGroth W h₁).op a) =
        M.val.presheaf.map (etaleElemHomToCoGroth W h₂).op a
      rw [← hcomp]
      exact (etaleModuleMap_comp M W h₁ g a).symm⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨invFun, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    funext j
    exact s.2 (⟨j.2.op, by change j.2 ≫ 𝟙 U = j.2; exact Category.comp_id _⟩ : j₀ ⟶ j)
  · intro a
    change M.val.presheaf.map (etaleElemHomToCoGroth W (𝟙 j₀)).op a = a
    exact ConcreteCategory.congr_hom (etaleModuleMap_id M W j₀) a

/-- Helper: given a compatible section `sU` over an affine chart `V`, if `r ↦ r • sU` is
bijective from the big-site structure sheaf at `vObj` to `LN(vObj)`, then `sU` does not vanish
at any field point of `V`. -/
private theorem section_ne_zero_at_fieldPoint_of_affine_basis {X : StackInGroupoids.{u}}
    (LN : StackFiniteLocallyFreeModule X)
    {V : Scheme.{u}} [IsAffine V] (p_V : StackInGroupoids.Hom (schemeStack V) X)
    (s_V : LN.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map p_V).obj
      ⟨V, ULift.up (Discrete.mk (𝟙 V))⟩)))
    (hbij : Function.Bijective (fun r : (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
          (op ((Pseudofunctor.CoGrothendieck.map p_V).obj ⟨V, ULift.up (Discrete.mk (𝟙 V))⟩)) =>
      r • s_V))
    (K : Type u) [Field K] (g : Spec (CommRingCat.of K) ⟶ V) :
    LN.carrier.val.map
      (Quiver.Hom.op (⟨g, 𝟙 _⟩ : (⟨Spec (CommRingCat.of K),
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((Pseudofunctor.CoGrothendieck.map p_V).obj ⟨V, ULift.up (Discrete.mk (𝟙 V))⟩).fiber⟩ :
          X.toSchPseudofunctor.CoGrothendieck) ⟶
        (Pseudofunctor.CoGrothendieck.map p_V).obj ⟨V, ULift.up (Discrete.mk (𝟙 V))⟩)) s_V ≠ 0 := by
  intro hzero
  let LN_V := stackFiniteLocallyFree_pullback p_V LN
  let R_V := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf (schemeStack V).toSchPseudofunctor (schemeStack V).isGroupoid)
  let topV : (schemeStack V).toSchPseudofunctor.CoGrothendieck :=
    ⟨V, ULift.up (Discrete.mk (𝟙 V))⟩
  let toTop : ∀ y : (schemeStack V).toSchPseudofunctor.CoGrothendieck, y ⟶ topV := fun y =>
    ⟨y.fiber.down.as, eqToHom (by
      change y.fiber = ULift.up (Discrete.mk (y.fiber.down.as ≫ 𝟙 V))
      rw [Category.comp_id]; rfl)⟩
  have htoTop_nat : ∀ {y' y : (schemeStack V).toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      f ≫ toTop y = toTop y' := by
    intro y' y f
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ (schemeStack_hom_eq' _ _)
    exact schemeStack_hom_base_eq f
  -- Build the global section `sec_V` of `LN_V.carrier.val` from `s_V`.
  let sec_V : LN_V.carrier.val.sections :=
    ⟨fun y => LN_V.carrier.val.presheaf.map (toTop y.unop).op s_V, by
      intro y y' f
      change LN_V.carrier.val.presheaf.map f (LN_V.carrier.val.presheaf.map (toTop y.unop).op s_V) =
        LN_V.carrier.val.presheaf.map (toTop y'.unop).op s_V
      have hcomp := ConcreteCategory.congr_hom
        ((LN_V.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp (toTop y.unop).op f) s_V
      exact hcomp.symm.trans
        (congrArg (fun k : y'.unop ⟶ topV => LN_V.carrier.val.presheaf.map k.op s_V)
          (htoTop_nat f.unop))⟩
  let ψPre : _root_.PresheafOfModules.unit R_V.obj ⟶ LN_V.carrier.val :=
    (_root_.PresheafOfModules.unitHomEquiv LN_V.carrier.val).symm sec_V
  let ψ_V : _root_.SheafOfModules.unit R_V ⟶ LN_V.carrier := ⟨ψPre⟩
  obtain ⟨eUnit_V⟩ := stackFiniteLocallyFree_unit_carrierIso (schemeStack V)
  let φ_V : (stackFiniteLocallyFree_unit (schemeStack V)).carrier ⟶ LN_V.carrier :=
    eUnit_V.hom ≫ ψ_V
  let b := stackFiniteLocallyFree_pullbackHom φ_V topV
  -- Step 1: Show `b.hom.app ⊤` is an isomorphism in `ModuleCat Γ(V, ⊤)`!
  have hb_top : IsIso (b.hom.app ⊤) := by
    -- Use `stackFiniteLocallyFree_pullbackHom_arrowApp φ_V (𝟙 topV)` and `hbij`!
    let eL := (Scheme.Modules.pullbackId V).app (LN_V.pullback topV).obj
    let eU := (Scheme.Modules.pullbackId V).app ((stackFiniteLocallyFree_unit (schemeStack V)).pullback topV).obj
    let eqU := ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).hom.app (op (Over.mk (𝟙 topV)))
    let eqUinv := ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).inv.app (op (Over.mk (𝟙 topV)))
    let eqL := (LN_V.pullbackIso topV).hom.app (op (Over.mk (𝟙 topV)))
    let eqLinv := (LN_V.pullbackIso topV).inv.app (op (Over.mk (𝟙 topV)))
    have hnat_id := (Scheme.Modules.pullbackId V).hom.naturality b.hom
    have hpb_top : IsIso (((Scheme.Modules.pullback (𝟙 V)).map b.hom).app ⊤) := by
      -- Show `((Scheme.Modules.pullback (𝟙 V)).map b.hom).app ⊤` is bijective!
      rw [ConcreteCategory.isIso_iff_bijective]
      have hcomm : ∀ x, (((Scheme.Modules.pullback (𝟙 V)).map b.hom).app ⊤) (eqU x) =
          eqL (φ_V.val.app (op topV) x) := fun x => by
        have h := stackFiniteLocallyFree_pullbackHom_arrowApp φ_V (𝟙 topV) (eqU x)
        have hc : eqUinv (eqU x) = x :=
          congrArg (fun α => α.app (op (Over.mk (𝟙 topV))) x)
            ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).hom_inv_id
        rw [hc] at h
        exact h
      -- Show `φ_V.val.app (op topV)` is bijective!
      have hφ_bij : Function.Bijective (φ_V.val.app (op topV)) := by
        have he_bij : Function.Bijective (eUnit_V.hom.val.app (op topV)) := by
          refine Function.bijective_iff_has_inverse.mpr ⟨eUnit_V.inv.val.app (op topV), ?_, ?_⟩
          · intro x; exact congrArg (fun α => α.val.app (op topV) x) eUnit_V.hom_inv_id
          · intro x; exact congrArg (fun α => α.val.app (op topV) x) eUnit_V.inv_hom_id
        have hψ_bij : Function.Bijective (ψPre.app (op topV)) := by
          let eTop : R_V.obj.obj (op topV) ≃+*
              (TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
                (op ((Pseudofunctor.CoGrothendieck.map p_V).obj topV)) :=
            (structureSheafRingEquivGamma (schemeStack V) topV).trans
              (structureSheafRingEquivGamma X ((Pseudofunctor.CoGrothendieck.map p_V).obj topV)).symm
          have hformula : ∀ r : R_V.obj.obj (op topV),
              ψPre.app (op topV) r = (eTop r) • s_V := by
            intro r
            have hsmul : ψPre.app (op topV) (r • (1 : R_V.obj.obj (op topV))) =
                r • ψPre.app (op topV) (1 : R_V.obj.obj (op topV)) :=
              (ψPre.app (op topV)).hom.map_smul r (1 : R_V.obj.obj (op topV))
            rw [smul_eq_mul, mul_one] at hsmul
            have h1 : ψPre.app (op topV) (1 : R_V.obj.obj (op topV)) = s_V := by
              have hu := _root_.PresheafOfModules.unitHomEquiv_apply_coe LN_V.carrier.val ψPre (op topV)
              rw [Equiv.apply_symm_apply] at hu
              have htid : toTop topV = 𝟙 topV := by
                refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (schemeStack_hom_eq' _ _)
              have hid : LN_V.carrier.val.presheaf.map (toTop topV).op s_V = s_V := by
                rw [htid]
                exact ConcreteCategory.congr_hom
                  ((LN_V.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_id (op topV)) s_V
              exact hu.symm.trans hid
            rw [h1] at hsmul
            exact hsmul.trans (structureSheaf_pullback_smul_eq LN p_V topV r s_V)
          have heq : (ψPre.app (op topV) : R_V.obj.obj (op topV) → _) =
              (fun r' => r' • s_V) ∘ eTop :=
            funext hformula
          rw [heq]
          exact hbij.comp eTop.bijective
        exact hψ_bij.comp he_bij
      have heqU_bij : Function.Bijective eqU := by
        refine Function.bijective_iff_has_inverse.mpr ⟨eqUinv, ?_, ?_⟩
        · intro x
          exact congrArg (fun α => α.app (op (Over.mk (𝟙 topV))) x)
            ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).hom_inv_id
        · intro x
          exact congrArg (fun α => α.app (op (Over.mk (𝟙 topV))) x)
            ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).inv_hom_id
      have heqL_bij : Function.Bijective eqL := by
        refine Function.bijective_iff_has_inverse.mpr ⟨eqLinv, ?_, ?_⟩
        · intro x
          exact congrArg (fun α => α.app (op (Over.mk (𝟙 topV))) x) (LN_V.pullbackIso topV).hom_inv_id
        · intro x
          exact congrArg (fun α => α.app (op (Over.mk (𝟙 topV))) x) (LN_V.pullbackIso topV).inv_hom_id
      have hcomp_bij : Function.Bijective (fun x =>
          (((Scheme.Modules.pullback (𝟙 V)).map b.hom).app ⊤) (eqU x)) := by
        have : (fun x => (((Scheme.Modules.pullback (𝟙 V)).map b.hom).app ⊤) (eqU x)) =
            fun x => eqL (φ_V.val.app (op topV) x) := funext hcomm
        rw [this]
        exact heqL_bij.comp hφ_bij
      exact (Function.Bijective.of_comp_iff _ heqU_bij).mp hcomp_bij
    -- Transport `IsIso` across `Scheme.Modules.pullbackId V`!
    have hnat_app : (((Scheme.Modules.pullback (𝟙 V)).map b.hom).app ⊤) ≫ (eL.hom.app ⊤) =
        (eU.hom.app ⊤) ≫ (b.hom.app ⊤) := by
      have h := congrArg (fun m => m.app ⊤) hnat_id
      exact h
    have heq_b : b.hom.app ⊤ = (eU.inv.app ⊤) ≫ (((Scheme.Modules.pullback (𝟙 V)).map b.hom).app ⊤) ≫
        (eL.hom.app ⊤) := by
      rw [hnat_app, ← Category.assoc]
      have hinv : eU.inv.app ⊤ ≫ eU.hom.app ⊤ = 𝟙 _ := by
        have := congrArg (fun m => m.app ⊤) eU.inv_hom_id
        exact this
      rw [hinv, Category.id_comp]
    rw [heq_b]
    have : IsIso (eU.inv.app ⊤) := inferInstance
    have : IsIso (eL.hom.app ⊤) := inferInstance
    infer_instance
  -- Step 2: Since `V` is affine and both sheaves are quasicoherent, `b.hom` is an isomorphism!
  have : ((stackFiniteLocallyFree_unit (schemeStack V)).pullback topV).obj.IsLocallyFree :=
    ((stackFiniteLocallyFree_unit (schemeStack V)).pullback topV).property.1
  have : (LN_V.pullback topV).obj.IsLocallyFree := (LN_V.pullback topV).property.1
  have hb_iso : IsIso b.hom :=
    (Stacks.AlgebraicGeometry.isIso_iff_isIso_appTop_of_isAffine b.hom).mpr hb_top
  -- Step 3: Pull back `b.hom` along `g : Spec K ⟶ V` and evaluate at `1`!
  have hbg_iso : IsIso (((Scheme.Modules.pullback g).map b.hom).app ⊤) := inferInstance
  let SK := Spec (CommRingCat.of K)
  let yK_V : (schemeStack V).toSchPseudofunctor.CoGrothendieck :=
    ⟨SK, ULift.up (Discrete.mk g)⟩
  let q_V : yK_V ⟶ topV := toTop yK_V
  let oneR : R_V.obj.obj (op yK_V) := 1
  let oneK : (stackFiniteLocallyFree_unit (schemeStack V)).carrier.val.obj (op yK_V) :=
    eUnit_V.inv.val.app (op yK_V) oneR
  let sK : Γ((Scheme.Modules.pullback q_V.base).obj
      ((stackFiniteLocallyFree_unit (schemeStack V)).pullback topV).obj, ⊤) :=
    ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).hom.app (op (Over.mk q_V)) oneK
  have happ := stackFiniteLocallyFree_pullbackHom_arrowApp φ_V q_V sK
  have hinv_cancel : ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).inv.app
      (op (Over.mk q_V)) sK = oneK :=
    congrArg (fun α => α.app (op (Over.mk q_V)) oneK)
      ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV).hom_inv_id
  rw [hinv_cancel] at happ
  -- Show `φ_V.val.app (op yK_V) oneK = 0` from `hzero`!
  have hφ_val : φ_V.val.app (op yK_V) oneK = LN_V.carrier.val.presheaf.map q_V.op s_V := by
    have h1 : φ_V.val.app (op yK_V) oneK = ψPre.app (op yK_V) oneR := by
      have hcancel : eUnit_V.hom.val.app (op yK_V) oneK = oneR :=
        congrArg (fun α => α.val.app (op yK_V) oneR) eUnit_V.inv_hom_id
      change ψPre.app (op yK_V) (eUnit_V.hom.val.app (op yK_V) oneK) = _
      rw [hcancel]
    have h2 : ψPre.app (op yK_V) oneR = LN_V.carrier.val.presheaf.map q_V.op s_V := by
      have hu := _root_.PresheafOfModules.unitHomEquiv_apply_coe LN_V.carrier.val ψPre (op yK_V)
      rw [Equiv.apply_symm_apply] at hu
      exact hu.symm
    exact h1.trans h2
  -- Compare `(CoGrothendieck.map p_V).map q_V` with `⟨g, 𝟙 _⟩` via `StackBigFlatSite.factor_over`!
  let yK_X : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨SK, (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
      ((Pseudofunctor.CoGrothendieck.map p_V).obj topV).fiber⟩
  let g_X : yK_X ⟶ (Pseudofunctor.CoGrothendieck.map p_V).obj topV := ⟨g, 𝟙 _⟩
  obtain ⟨e, -, hecomp⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
    ((Pseudofunctor.CoGrothendieck.map p_V).map q_V) g_X (𝟙 SK) (Category.id_comp g)
  have h0_qV : LN_V.carrier.val.presheaf.map q_V.op s_V = 0 := by
    have h1 : LN.carrier.val.presheaf.map ((Pseudofunctor.CoGrothendieck.map p_V).map q_V).op s_V =
        LN.carrier.val.presheaf.map (e ≫ g_X).op s_V :=
      congrArg (fun q => LN.carrier.val.presheaf.map q.op s_V) hecomp.symm
    have h2 : LN.carrier.val.presheaf.map (e ≫ g_X).op s_V =
        LN.carrier.val.presheaf.map e.op (LN.carrier.val.presheaf.map g_X.op s_V) :=
      ConcreteCategory.congr_hom
        ((LN.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp g_X.op e.op) s_V
    have h3 : LN.carrier.val.presheaf.map e.op (LN.carrier.val.presheaf.map g_X.op s_V) = 0 :=
      (congrArg (LN.carrier.val.presheaf.map e.op) hzero).trans
        (map_zero (LN.carrier.val.presheaf.map e.op).hom)
    exact h1.trans (h2.trans h3)
  have hrhs0 : ((LN_V.pullbackIso topV).hom.app (op (Over.mk q_V))) 0 = 0 :=
    map_zero ((LN_V.pullbackIso topV).hom.app (op (Over.mk q_V))).hom
  have happ0 : (((Scheme.Modules.pullback q_V.base).map b.hom).app ⊤) sK = 0 :=
    happ.trans ((congrArg ((LN_V.pullbackIso topV).hom.app (op (Over.mk q_V)))
      (hφ_val.trans h0_qV)).trans hrhs0)
  -- Since `((Scheme.Modules.pullback g).map b.hom).app ⊤` is an isomorphism, `sK = 0`!
  have hsK0 : sK = 0 := by
    have hinj := ((ConcreteCategory.isIso_iff_bijective _).mp hbg_iso).1
    apply hinj
    rw [map_zero]
    exact happ0
  have honeK0 : oneK = 0 := by
    rw [← hinv_cancel, hsK0]
    exact map_zero ((stackFiniteLocallyFree_unit (schemeStack V)).pullbackIso topV |>.inv.app _).hom
  have honeR0 : oneR = 0 := by
    have hcancel : eUnit_V.hom.val.app (op yK_V) oneK = oneR :=
      congrArg (fun α => α.val.app (op yK_V) oneR) eUnit_V.inv_hom_id
    rw [← hcancel, honeK0]
    exact map_zero (eUnit_V.hom.val.app (op yK_V)).hom
  -- Contradiction: `1 ≠ 0` in `Γ(Spec K, ⊤) ≃ K`!
  have hK0 : (1 : K) = 0 := by
    have hγ : (1 : Γ(SK, ⊤)) = 0 := by
      have h := congrArg (structureSheafRingEquivGamma (schemeStack V) yK_V)
        (show (1 : R_V.obj.obj (op yK_V)) = 0 from honeR0)
      simpa only [map_one, map_zero] using h
    have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom hγ
    simpa only [map_one, map_zero] using h
  exact one_ne_zero hK0

/-- Helper: the canonical constant section `1` of the unit line on an étale object `W`,
built from a big-site isomorphism `eUnit : unit.carrier ≅ SheafOfModules.unit R_big`. -/
private def etaleUnitOneSection {X : StackInGroupoids.{u}}
    (eUnit : (stackFiniteLocallyFree_unit X).carrier ≅
      _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_unit X).carrier W) :=
  let R_big := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)
  ⟨fun j => eUnit.inv.val.app (op (etaleElemToCoGroth W j)) (1 : R_big.obj.obj _), by
    intro j₁ j₂ g
    change (stackFiniteLocallyFree_unit X).carrier.val.map (etaleElemHomToCoGroth W g).op
        (eUnit.inv.val.app (op (etaleElemToCoGroth W j₁)) (1 : R_big.obj.obj _)) =
      eUnit.inv.val.app (op (etaleElemToCoGroth W j₂)) (1 : R_big.obj.obj _)
    have hnat := ConcreteCategory.congr_hom
      (eUnit.inv.val.naturality (etaleElemHomToCoGroth W g).op) (1 : R_big.obj.obj _)
    have hone : (PresheafOfModules.unit R_big.obj).map (etaleElemHomToCoGroth W g).op
        (1 : R_big.obj.obj _) = (1 : R_big.obj.obj _) :=
      map_one (R_big.obj.map (etaleElemHomToCoGroth W g).op).hom
    exact hnat.symm.trans (congrArg (eUnit.inv.val.app (op (etaleElemToCoGroth W j₂))) hone)⟩

private lemma etaleUnitOneSection_nat {X : StackInGroupoids.{u}}
    (eUnit : (stackFiniteLocallyFree_unit X).carrier ≅
      _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)))
    {W₁ W₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : W₁ ⟶ W₂) :
    ((stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier).map f.op)
      (etaleUnitOneSection eUnit W₂) = etaleUnitOneSection eUnit W₁ := by
  let R_big := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)
  apply Subtype.ext
  funext j
  change (stackFiniteLocallyFree_unit X).carrier.val.map (etaleSiteHomToCoGroth f j).op
      (eUnit.inv.val.app (op (etaleElemToCoGroth W₂ _)) (1 : R_big.obj.obj _)) =
    eUnit.inv.val.app (op (etaleElemToCoGroth W₁ j)) (1 : R_big.obj.obj _)
  have hnat := ConcreteCategory.congr_hom
    (eUnit.inv.val.naturality (etaleSiteHomToCoGroth f j).op) (1 : R_big.obj.obj _)
  have hone : (PresheafOfModules.unit R_big.obj).map (etaleSiteHomToCoGroth f j).op
      (1 : R_big.obj.obj _) = (1 : R_big.obj.obj _) :=
    map_one (R_big.obj.map (etaleSiteHomToCoGroth f j).op).hom
  exact hnat.symm.trans (congrArg (eUnit.inv.val.app (op (etaleElemToCoGroth W₁ j))) hone)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: naturality of the overlap transition isomorphism `α₂` for an étale presentation
`π_ov` of `U_A ×_X U_A`. -/
private lemma overlapEtaleSiteHom_compat {X : StackInGroupoids.{u}}
    {U_A : Scheme.{u}} (p_A : StackInGroupoids.Hom (schemeStack U_A) X)
    (hp_A : IsRepresentableWith (HoldsViaSome @Etale) p_A)
    (R_ov : SpaceRep p_A p_A) (π_ov : EtalePresentation R_ov.space)
    (hpr₁_rep : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom (yoneda.map (yoneda.preimage (π_ov.a ≫ R_ov.toSource))))) :
    let pr₁ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toSource)
    let pr₂ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toBase)
    let p_ov : StackInGroupoids.Hom (schemeStack π_ov.U) X :=
      (ofPresheafHom (yoneda.map pr₁)).vcomp p_A
    let hp_ov : IsRepresentableWith (HoldsViaSome @Etale) p_ov :=
      compositionRepresentableEtale _ p_A hpr₁_rep hp_A
    let W_A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U_A, p_A, hp_A⟩
    let W_ov : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj π_ov.U, p_ov, hp_ov⟩
    ∀ (hr_app : ∀ (T : Scheme.{u}ᵒᵖ) (g : T.unop ⟶ π_ov.U),
        ULift.up (Discrete.mk (g ≫ pr₁)) = (R_ov.objOf (π_ov.a.app T g)).fst ∧
        ULift.up (Discrete.mk (g ≫ pr₂)) = (R_ov.objOf (π_ov.a.app T g)).snd),
    let α₂ : ∀ (T : Scheme.{u}ᵒᵖ) (g : W_ov.V.obj.obj T),
        (W_ov.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
          (W_A.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((AlgSpace.ofScheme.map pr₂).hom.app T g))) := fun T g =>
      (p_A.app ⟨T⟩).toFunctor.mapIso (eqToIso (hr_app T g).1) ≪≫
        (R_ov.objOf (π_ov.a.app T g)).iso ≪≫
        (p_A.app ⟨T⟩).toFunctor.mapIso (eqToIso (hr_app T g).2.symm)
    ∀ {T T' : Scheme.{u}ᵒᵖ} (v : T ⟶ T') (g : W_ov.V.obj.obj T),
      ((W_ov.v.naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk g))) ≫
        ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map (α₂ T g).hom) =
      (α₂ T' (W_ov.V.obj.map v g)).hom ≫
        ((W_A.v.app ⟨T'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply (AlgSpace.ofScheme.map pr₂).hom v g⟩ :
            (ULift.up (Discrete.mk ((AlgSpace.ofScheme.map pr₂).hom.app T' (W_ov.V.obj.map v g))) :
              (schemeStack U_A).toSchPseudofunctor.obj ⟨T'⟩) ⟶
            ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk ((AlgSpace.ofScheme.map pr₂).hom.app T g))))) ≫
        ((W_A.v.naturality v.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((AlgSpace.ofScheme.map pr₂).hom.app T g)))) := by
  intro pr₁ pr₂ p_ov hp_ov W_A W_ov hr_app α₂ T T' v g
  have hnat_pi : R_ov.space.map v (π_ov.a.app T g) = π_ov.a.app T' (v.unop ≫ g) :=
    (ConcreteCategory.congr_hom (π_ov.a.naturality v) g).symm
  let e_nat := ((R_ov.naturality v).app (ULift.up (Discrete.mk (π_ov.a.app T g)))).symm ≪≫
    (R_ov.equiv T').mapIso (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) hnat_pi))
  have hw := e_nat.hom.w
  have heq1 : e_nat.hom.fst = eqToHom (by
      show ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (R_ov.objOf (π_ov.a.app T g)).fst =
        (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).fst
      rw [← (hr_app T g).1, ← (hr_app T' (v.unop ≫ g)).1]
      change ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₁)) =
        ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₁))
      rw [Category.assoc]) := schemeStack_hom_eq' _ _
  have heq2 : e_nat.hom.snd = eqToHom (by
      show ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (R_ov.objOf (π_ov.a.app T g)).snd =
        (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).snd
      rw [← (hr_app T g).2, ← (hr_app T' (v.unop ≫ g)).2]
      change ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₂)) =
        ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₂))
      rw [Category.assoc]) := schemeStack_hom_eq' _ _
  rw [heq1, heq2] at hw
  have hw' : (p_A.app ⟨T'⟩).toFunctor.map (eqToHom (by
        show ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (R_ov.objOf (π_ov.a.app T g)).fst =
          (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).fst
        rw [← (hr_app T g).1, ← (hr_app T' (v.unop ≫ g)).1]
        change ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₁)) =
          ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₁))
        rw [Category.assoc])) ≫
      (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).iso.hom =
    (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p_A p_A v
        (R_ov.objOf (π_ov.a.app T g))).hom ≫
      (p_A.app ⟨T'⟩).toFunctor.map (eqToHom (by
        show ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (R_ov.objOf (π_ov.a.app T g)).snd =
          (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).snd
        rw [← (hr_app T g).2, ← (hr_app T' (v.unop ≫ g)).2]
        change ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₂)) =
          ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₂))
        rw [Category.assoc])) := hw
  have hnat_f1 := (p_A.naturality v.toLoc).hom.toNatTrans.naturality (eqToHom (hr_app T g).1)
  have hnat_f2 := (p_A.naturality v.toLoc).hom.toNatTrans.naturality (eqToHom (hr_app T g).2.symm)
  simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.comp_obj] at hnat_f1 hnat_f2
  have hcancel_nat : (p_A.naturality v.toLoc).inv.toNatTrans.app
        (R_ov.objOf (π_ov.a.app T g)).snd ≫
      (p_A.naturality v.toLoc).hom.toNatTrans.app
        (R_ov.objOf (π_ov.a.app T g)).snd = 𝟙 _ := by
    have := congrArg (fun m => m.toNatTrans.app (R_ov.objOf (π_ov.a.app T g)).snd)
      (p_A.naturality v.toLoc).inv_hom_id
    exact this
  have hnat_ov := vcomp_ofPresheafHom_naturality_app pr₁ p_A v g
  dsimp only [α₂, W_ov, W_A, p_ov, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
  rw [hnat_ov, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rw [Category.assoc ((p_A.app ⟨T'⟩).toFunctor.map _),
    Category.assoc ((p_A.app ⟨T'⟩).toFunctor.map _),
    ← Category.assoc ((p_A.naturality v.toLoc).hom.toNatTrans.app _),
    ← hnat_f1, ← Category.assoc ((p_A.app ⟨T'⟩).toFunctor.map _), ← CategoryTheory.Functor.map_comp]
  have hstep : (p_A.naturality v.toLoc).hom.toNatTrans.app (R_ov.objOf (π_ov.a.app T g)).fst ≫
      (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (R_ov.objOf (π_ov.a.app T g)).iso.hom =
    (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p_A p_A v
        (R_ov.objOf (π_ov.a.app T g))).hom ≫
      (p_A.naturality v.toLoc).hom.toNatTrans.app (R_ov.objOf (π_ov.a.app T g)).snd := by
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom, Category.assoc, Category.assoc, hcancel_nat]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm
  rw [CategoryTheory.Functor.map_comp, Category.assoc ((p_A.app ⟨T'⟩).toFunctor.map _),
    Category.assoc ((p_A.app ⟨T'⟩).toFunctor.map _),
    ← Category.assoc ((p_A.naturality v.toLoc).hom.toNatTrans.app _), hstep,
    Category.assoc ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p_A p_A v _).hom),
    ← hnat_f2]
  have hfst_eq : (eqToHom (by
        change (ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₁)) :
            (schemeStack U_A).toSchPseudofunctor.obj ⟨T'⟩) =
          ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₁))
        rw [Category.assoc]) ≫
      ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.map (eqToHom (hr_app T g).1)) ≫
      eqToHom (by
        show ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (R_ov.objOf (π_ov.a.app T g)).fst =
          (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).fst
        rw [← (hr_app T g).1, ← (hr_app T' (v.unop ≫ g)).1]
        change ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₁)) =
          ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₁))
        rw [Category.assoc]) = eqToHom (hr_app T' (v.unop ≫ g)).1 := schemeStack_hom_eq' _ _
  let δ : (ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₂)) :
      (schemeStack U_A).toSchPseudofunctor.obj ⟨T'⟩) ⟶
      ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk ((AlgSpace.ofScheme.map pr₂).hom.app T g))) :=
    ⟨NatTrans.naturality_apply (AlgSpace.ofScheme.map pr₂).hom v g⟩
  have hsnd_eq : eqToHom (by
        show ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (R_ov.objOf (π_ov.a.app T g)).snd =
          (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).snd
        rw [← (hr_app T g).2, ← (hr_app T' (v.unop ≫ g)).2]
        change ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₂)) =
          ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₂))
        rw [Category.assoc]) ≫
      eqToHom (hr_app T' (v.unop ≫ g)).2.symm ≫ δ =
      ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.map
        (eqToHom (hr_app T g).2.symm) := schemeStack_hom_eq' _ _
  have hinner : ((p_A.app ⟨T'⟩).toFunctor.map (eqToHom (by
        change (ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₁)) :
            (schemeStack U_A).toSchPseudofunctor.obj ⟨T'⟩) =
          ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₁))
        rw [Category.assoc])) ≫
      (p_A.app ⟨T'⟩).toFunctor.map
        (((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.map (eqToHom (hr_app T g).1))) ≫
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p_A p_A v
          (R_ov.objOf (π_ov.a.app T g))).hom ≫
        (p_A.app ⟨T'⟩).toFunctor.map (eqToHom (by
          show ((schemeStack U_A).toSchPseudofunctor.map v.toLoc).toFunctor.obj
              (R_ov.objOf (π_ov.a.app T g)).snd =
            (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).snd
          rw [← (hr_app T g).2, ← (hr_app T' (v.unop ≫ g)).2]
          change ULift.up (Discrete.mk (v.unop ≫ g ≫ pr₂)) =
            ULift.up (Discrete.mk ((v.unop ≫ g) ≫ pr₂))
          rw [Category.assoc])) =
    (p_A.app ⟨T'⟩).toFunctor.map (eqToHom (hr_app T' (v.unop ≫ g)).1) ≫
      (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).iso.hom := by
    calc ((p_A.app ⟨T'⟩).toFunctor.map _ ≫ (p_A.app ⟨T'⟩).toFunctor.map _) ≫
          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p_A p_A v
              (R_ov.objOf (π_ov.a.app T g))).hom ≫ (p_A.app ⟨T'⟩).toFunctor.map _
        = ((p_A.app ⟨T'⟩).toFunctor.map _ ≫ (p_A.app ⟨T'⟩).toFunctor.map _) ≫
            ((p_A.app ⟨T'⟩).toFunctor.map _ ≫
              (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).iso.hom) :=
          congrArg (_ ≫ ·) hw'.symm
      _ = (((p_A.app ⟨T'⟩).toFunctor.map _ ≫ (p_A.app ⟨T'⟩).toFunctor.map _) ≫
            (p_A.app ⟨T'⟩).toFunctor.map _) ≫
            (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).iso.hom :=
          (Category.assoc _ _ _).symm
      _ = (p_A.app ⟨T'⟩).toFunctor.map (eqToHom (hr_app T' (v.unop ≫ g)).1) ≫
            (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).iso.hom := by
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hfst_eq]
  rw [← hsnd_eq, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  calc _ = (((p_A.app ⟨T'⟩).toFunctor.map _ ≫ (p_A.app ⟨T'⟩).toFunctor.map _) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p_A p_A v
          (R_ov.objOf (π_ov.a.app T g))).hom ≫
          (p_A.app ⟨T'⟩).toFunctor.map _) ≫
        ((p_A.app ⟨T'⟩).toFunctor.map (eqToHom (hr_app T' (v.unop ≫ g)).2.symm) ≫
          (p_A.app ⟨T'⟩).toFunctor.map δ ≫
          (p_A.naturality v.toLoc).hom.toNatTrans.app _) := by
        simp only [Category.assoc]; rfl
    _ = ((p_A.app ⟨T'⟩).toFunctor.map (eqToHom (hr_app T' (v.unop ≫ g)).1) ≫
        (R_ov.objOf (π_ov.a.app T' (v.unop ≫ g))).iso.hom) ≫ _ :=
      congrArg (· ≫ _) hinner
    _ = _ := by simp only [Category.assoc]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Helper (Part 1a): given two parallel étale-site arrows `f₁, f₂ : W_ov ⟶ W_A` in
`denseOpenEtaleSubcategory X A` and an element `j_ov` of `W_ov` with arrows `g₁_hom, g₂_hom` from
`j_A` to the images of `j_ov`, naturality of `θ.inv` equates the two pullbacks of `sU`. -/
private theorem denseOpen_section_overlap_from_iso
    {X : StackInGroupoids.{u}}
    (LN : StackFiniteLocallyFreeModule X)
    (eUnit : (stackFiniteLocallyFree_unit X).carrier ≅
      _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)))
    (A : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s})
    (θ : @Iso _ (@PresheafOfModules.instCategory (denseOpenEtaleSubcategory X A)
        (ObjectProperty.FullSubcategory.category _) _)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf LN.carrier))
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier)))
    {W_A W_ov : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (hW_A : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W_A.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T ((ofPresheafHom g.hom).vcomp W_A.v) t ∈ A.1)
    (hW_ov : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W_ov.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T ((ofPresheafHom g.hom).vcomp W_ov.v) t ∈ A.1)
    (f₁ f₂ : W_ov ⟶ W_A)
    (j_A : W_A.V.obj.Elements) (j_ov : W_ov.V.obj.Elements)
    (g₁_hom : j_A ⟶ (NatTrans.mapElements f₁.φ.hom).obj j_ov)
    (g₂_hom : j_A ⟶ (NatTrans.mapElements f₂.φ.hom).obj j_ov) :
    let : Category (denseOpenEtaleSubcategory X A) := ObjectProperty.FullSubcategory.category _
    let sU : LN.carrier.val.obj (op (etaleElemToCoGroth W_A j_A)) :=
      ((θ.inv.app (op (⟨W_A, hW_A⟩ : denseOpenEtaleSubcategory X A)))
        (etaleUnitOneSection eUnit W_A)).1 j_A
    LN.carrier.val.presheaf.map
        (etaleSiteHomToCoGroth f₁ j_ov ≫ etaleElemHomToCoGroth W_A g₁_hom).op sU =
      LN.carrier.val.presheaf.map
        (etaleSiteHomToCoGroth f₂ j_ov ≫ etaleElemHomToCoGroth W_A g₂_hom).op sU := by
  intro _ sU
  let mkOne := etaleUnitOneSection eUnit
  let W_A' : denseOpenEtaleSubcategory X A := ⟨W_A, hW_A⟩
  let W_ov' : denseOpenEtaleSubcategory X A := ⟨W_ov, hW_ov⟩
  let s_et : ModuleCat.sectionsSubmodule (etaleSectionsFunctor LN.carrier W_A) :=
    (θ.inv.app (op W_A')) (mkOne W_A)
  let f₁' : W_ov' ⟶ W_A' := ObjectProperty.homMk f₁
  let f₂' : W_ov' ⟶ W_A' := ObjectProperty.homMk f₂
  have hnat₁ := (ConcreteCategory.congr_hom (θ.inv.naturality f₁'.op) (mkOne W_A)).symm
  have hnat₂ := (ConcreteCategory.congr_hom (θ.inv.naturality f₂'.op) (mkOne W_A)).symm
  change ((stackFiniteLocallyFree_etalePresheaf LN.carrier).map f₁.op) s_et =
      (θ.inv.app (op W_ov'))
        (((stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier).map f₁.op)
          (mkOne W_A)) at hnat₁
  change ((stackFiniteLocallyFree_etalePresheaf LN.carrier).map f₂.op) s_et =
      (θ.inv.app (op W_ov'))
        (((stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier).map f₂.op)
          (mkOne W_A)) at hnat₂
  rw [etaleUnitOneSection_nat eUnit f₁] at hnat₁
  rw [etaleUnitOneSection_nat eUnit f₂] at hnat₂
  have hval := congrArg (fun t => t.1 j_ov) (hnat₁.trans hnat₂.symm)
  have hs₁ : s_et.1 ((NatTrans.mapElements f₁.φ.hom).obj j_ov) =
      LN.carrier.val.presheaf.map (etaleElemHomToCoGroth W_A g₁_hom).op sU :=
    (s_et.2 g₁_hom).symm
  have hs₂ : s_et.1 ((NatTrans.mapElements f₂.φ.hom).obj j_ov) =
      LN.carrier.val.presheaf.map (etaleElemHomToCoGroth W_A g₂_hom).op sU :=
    (s_et.2 g₂_hom).symm
  change LN.carrier.val.presheaf.map (etaleSiteHomToCoGroth f₁ j_ov).op
        (s_et.1 ((NatTrans.mapElements f₁.φ.hom).obj j_ov)) =
      LN.carrier.val.presheaf.map (etaleSiteHomToCoGroth f₂ j_ov).op
        (s_et.1 ((NatTrans.mapElements f₂.φ.hom).obj j_ov)) at hval
  rw [hs₁, hs₂] at hval
  have hcomp_pres : ∀ {a b c : X.toSchPseudofunctor.CoGrothendieck} (q₁ : a ⟶ b) (q₂ : b ⟶ c)
      (v : LN.carrier.val.obj (op c)),
      LN.carrier.val.presheaf.map q₁.op (LN.carrier.val.presheaf.map q₂.op v) =
        LN.carrier.val.presheaf.map (q₁ ≫ q₂).op v := fun q₁ q₂ v => by
    change (LN.carrier.val.presheaf.map q₂.op ≫ LN.carrier.val.presheaf.map q₁.op) v = _
    rw [← CategoryTheory.Functor.map_comp, ← op_comp]
  rw [hcomp_pres, hcomp_pres] at hval
  exact hval

set_option backward.isDefEq.respectTransparency false in
/-- Helper (Part 1b): purely in `X.toSchPseudofunctor.CoGrothendieck`, identify the two composite
arrows induced by the overlap site morphisms `f₁, f₂ : W_ov ⟶ W_A` with `toTop₁` and
`vert ≫ toTop₂`. -/
private theorem denseOpen_section_overlap_arrows_eq
    {X : StackInGroupoids.{u}}
    {U_A : Scheme.{u}} (p_A : StackInGroupoids.Hom (schemeStack U_A) X)
    (hp_A : IsRepresentableWith (HoldsViaSome @Etale) p_A)
    (R_ov : SpaceRep p_A p_A) (π_ov : EtalePresentation R_ov.space)
    (hpr₁_rep : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom (yoneda.map (yoneda.preimage (π_ov.a ≫ R_ov.toSource)))))
    (hr₁_id : ULift.up (Discrete.mk (𝟙 π_ov.U ≫ yoneda.preimage (π_ov.a ≫ R_ov.toSource))) =
      (R_ov.objOf (π_ov.a.app (op π_ov.U) (𝟙 π_ov.U))).fst)
    (hr₂_id : ULift.up (Discrete.mk (𝟙 π_ov.U ≫ yoneda.preimage (π_ov.a ≫ R_ov.toBase))) =
      (R_ov.objOf (π_ov.a.app (op π_ov.U) (𝟙 π_ov.U))).snd)
    (iso₂ :
      let pr₁ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toSource)
      let pr₂ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toBase)
      let p_ov : (ofAlgSpace (AlgSpace.ofScheme.obj π_ov.U)).toSchPseudofunctor ⟶
          X.toSchPseudofunctor :=
        (ofPresheafHom (yoneda.map pr₁)).vcomp p_A
      let W_A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj U_A, p_A, hp_A⟩
      p_ov ≅ (ofPresheafHom (AlgSpace.ofScheme.map pr₂).hom).vcomp W_A.v)
    (hiso₂ :
      let pr₁ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toSource)
      let pr₂ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toBase)
      let p_ov : StackInGroupoids.Hom (schemeStack π_ov.U) X :=
        (ofPresheafHom (yoneda.map pr₁)).vcomp p_A
      let hp_ov : IsRepresentableWith (HoldsViaSome @Etale) p_ov :=
        compositionRepresentableEtale _ p_A hpr₁_rep hp_A
      let W_A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj U_A, p_A, hp_A⟩
      let W_ov : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj π_ov.U, p_ov, hp_ov⟩
      let f₂ : W_ov ⟶ W_A := ⟨AlgSpace.ofScheme.map pr₂, iso₂⟩
      (f₂.α (op π_ov.U) (𝟙 π_ov.U)).hom =
        ((p_A.app ⟨op π_ov.U⟩).toFunctor.mapIso (eqToIso hr₁_id) ≪≫
          (R_ov.objOf (π_ov.a.app (op π_ov.U) (𝟙 π_ov.U))).iso ≪≫
          (p_A.app ⟨op π_ov.U⟩).toFunctor.mapIso (eqToIso hr₂_id.symm)).hom) :
    let x₀ : R_ov.space.obj (op π_ov.U) := π_ov.a.app (op π_ov.U) (𝟙 π_ov.U)
    let pr₁ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toSource)
    let pr₂ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toBase)
    let p_ov : StackInGroupoids.Hom (schemeStack π_ov.U) X :=
      (ofPresheafHom (yoneda.map pr₁)).vcomp p_A
    let hp_ov : IsRepresentableWith (HoldsViaSome @Etale) p_ov :=
      compositionRepresentableEtale _ p_A hpr₁_rep hp_A
    let W_A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U_A, p_A, hp_A⟩
    let W_ov : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj π_ov.U, p_ov, hp_ov⟩
    let f₁ : W_ov ⟶ W_A := ⟨AlgSpace.ofScheme.map pr₁, Iso.refl _⟩
    let f₂ : W_ov ⟶ W_A := ⟨AlgSpace.ofScheme.map pr₂, iso₂⟩
    let j_A : W_A.V.obj.Elements := W_A.V.obj.elementsMk (op U_A) (𝟙 U_A)
    let j_ov : W_ov.V.obj.Elements := W_ov.V.obj.elementsMk (op π_ov.U) (𝟙 π_ov.U)
    let g₁_hom : j_A ⟶ (NatTrans.mapElements f₁.φ.hom).obj j_ov :=
      ⟨(𝟙 π_ov.U ≫ pr₁).op, by change (𝟙 π_ov.U ≫ pr₁) ≫ 𝟙 U_A = _; exact Category.comp_id _⟩
    let g₂_hom : j_A ⟶ (NatTrans.mapElements f₂.φ.hom).obj j_ov :=
      ⟨(𝟙 π_ov.U ≫ pr₂).op, by change (𝟙 π_ov.U ≫ pr₂) ≫ 𝟙 U_A = _; exact Category.comp_id _⟩
    let hr₁ : (ULift.up (Discrete.mk pr₁) : (schemeStack U_A).toSchPseudofunctor.obj ⟨op π_ov.U⟩) =
        (R_ov.objOf x₀).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_A) (op π_ov.U)).injective
      change pr₁ = (π_ov.a ≫ R_ov.toSource).app (op π_ov.U) (𝟙 π_ov.U)
      rw [← yoneda.map_preimage (π_ov.a ≫ R_ov.toSource)]
      exact (Category.id_comp pr₁).symm
    let hr₂ : (ULift.up (Discrete.mk pr₂) : (schemeStack U_A).toSchPseudofunctor.obj ⟨op π_ov.U⟩) =
        (R_ov.objOf x₀).snd := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_A) (op π_ov.U)).injective
      change pr₂ = (π_ov.a ≫ R_ov.toBase).app (op π_ov.U) (𝟙 π_ov.U)
      rw [← yoneda.map_preimage (π_ov.a ≫ R_ov.toBase)]
      exact (Category.id_comp pr₂).symm
    let θ₀ : (p_A.app ⟨op π_ov.U⟩).toFunctor.obj (ULift.up (Discrete.mk pr₁)) ≅
        (p_A.app ⟨op π_ov.U⟩).toFunctor.obj (ULift.up (Discrete.mk pr₂)) :=
      (p_A.app ⟨op π_ov.U⟩).toFunctor.mapIso (eqToIso hr₁) ≪≫
        (R_ov.objOf x₀).iso ≪≫
        (p_A.app ⟨op π_ov.U⟩).toFunctor.mapIso (eqToIso hr₂.symm)
    let toTop₁ : (⟨π_ov.U, ULift.up (Discrete.mk pr₁)⟩ :
        (schemeStack U_A).toSchPseudofunctor.CoGrothendieck) ⟶
          ⟨U_A, ULift.up (Discrete.mk (𝟙 U_A))⟩ :=
      ⟨pr₁, eqToHom (by
        change ULift.up (Discrete.mk pr₁) = ULift.up (Discrete.mk (pr₁ ≫ 𝟙 U_A))
        rw [Category.comp_id])⟩
    let toTop₂ : (⟨π_ov.U, ULift.up (Discrete.mk pr₂)⟩ :
        (schemeStack U_A).toSchPseudofunctor.CoGrothendieck) ⟶
          ⟨U_A, ULift.up (Discrete.mk (𝟙 U_A))⟩ :=
      ⟨pr₂, eqToHom (by
        change ULift.up (Discrete.mk pr₂) = ULift.up (Discrete.mk (pr₂ ≫ 𝟙 U_A))
        rw [Category.comp_id])⟩
    let vert : (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk pr₁)⟩ ⟶
        (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk pr₂)⟩ :=
      ⟨𝟙 π_ov.U, θ₀.hom ≫ (X.toSchPseudofunctor.mapId ⟨op π_ov.U⟩).inv.toNatTrans.app _⟩
    ∃ e : etaleElemToCoGroth W_ov j_ov =
        (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk pr₁)⟩,
      etaleSiteHomToCoGroth f₁ j_ov ≫ etaleElemHomToCoGroth W_A g₁_hom =
        eqToHom e ≫ (Pseudofunctor.CoGrothendieck.map p_A).map toTop₁ ∧
      etaleSiteHomToCoGroth f₂ j_ov ≫ etaleElemHomToCoGroth W_A g₂_hom =
        eqToHom e ≫ (vert ≫ (Pseudofunctor.CoGrothendieck.map p_A).map toTop₂) := by
  intro x₀ pr₁ pr₂ p_ov hp_ov W_A W_ov f₁ f₂ j_A j_ov g₁_hom g₂_hom hr₁ hr₂ θ₀ toTop₁ toTop₂ vert
  have h_id1 : (𝟙 π_ov.U ≫ pr₁ : π_ov.U ⟶ U_A) = pr₁ := Category.id_comp pr₁
  have h_id2 : (𝟙 π_ov.U ≫ pr₂ : π_ov.U ⟶ U_A) = pr₂ := Category.id_comp pr₂
  have eq_obj : etaleElemToCoGroth W_ov j_ov =
      (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk pr₁)⟩ :=
    congrArg (fun k : π_ov.U ⟶ U_A =>
      (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk k)⟩) h_id1
  have eq_obj2 : etaleElemToCoGroth W_A ((NatTrans.mapElements f₂.φ.hom).obj j_ov) =
      (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk pr₂)⟩ :=
    congrArg (fun k : π_ov.U ⟶ U_A =>
      (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk k)⟩) h_id2
  have helem_eq : ∀ {k₁ k₂ : π_ov.U ⟶ U_A} (hk : k₁ = k₂),
      etaleElemHomToCoGroth W_A
          (⟨k₁.op, by change k₁ ≫ 𝟙 U_A = k₁; exact Category.comp_id _⟩ :
            j_A ⟶ W_A.V.obj.elementsMk (op π_ov.U) (k₁ : W_A.V.obj.obj (op π_ov.U))) =
        eqToHom (congrArg (fun k : π_ov.U ⟶ U_A =>
          (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨π_ov.U, ULift.up (Discrete.mk k)⟩) hk) ≫
        (Pseudofunctor.CoGrothendieck.map p_A).map
          (⟨k₂, eqToHom (by
            change ULift.up (Discrete.mk k₂) = ULift.up (Discrete.mk (k₂ ≫ 𝟙 U_A))
            rw [Category.comp_id])⟩ :
            (⟨π_ov.U, ULift.up (Discrete.mk k₂)⟩ : (schemeStack U_A).toSchPseudofunctor.CoGrothendieck) ⟶
              ⟨U_A, ULift.up (Discrete.mk (𝟙 U_A))⟩) := by
    intro k₁ k₂ hk
    subst hk
    rw [eqToHom_refl, Category.id_comp]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [eqToHom_refl, Category.comp_id]
    dsimp only [etaleElemHomToCoGroth, W_A]
    congr 1
  refine ⟨eq_obj, ?_, ?_⟩
  · -- First leg: `f₁`!
    have hf₁_id : etaleSiteHomToCoGroth f₁ j_ov = 𝟙 _ := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      have hα : (f₁.α (op π_ov.U) (𝟙 π_ov.U)).hom = 𝟙 _ :=
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (𝟙 π_ov.U))))
          (Pseudofunctor.StrongTrans.isoApp_hom f₁.iso ⟨op π_ov.U⟩)
      dsimp only [etaleSiteHomToCoGroth]
      rw [hα, eqToHom_refl, Category.comp_id]
      exact Category.id_comp ((X.toSchPseudofunctor.mapId ⟨op π_ov.U⟩).inv.toNatTrans.app _)
    rw [hf₁_id, Category.id_comp]
    exact helem_eq h_id1
  · -- Second leg: `f₂`!
    have hleg2_step1 : etaleSiteHomToCoGroth f₂ j_ov ≫ etaleElemHomToCoGroth W_A g₂_hom =
        (etaleSiteHomToCoGroth f₂ j_ov ≫ eqToHom eq_obj2) ≫
          (Pseudofunctor.CoGrothendieck.map p_A).map toTop₂ :=
      (congrArg (etaleSiteHomToCoGroth f₂ j_ov ≫ ·) (helem_eq h_id2)).trans
        (Category.assoc _ _ _).symm
    refine hleg2_step1.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    apply coGroth_vertHom_eqToHom_conj
      (fun k : π_ov.U ⟶ U_A => (p_A.app ⟨op π_ov.U⟩).toFunctor.obj (ULift.up (Discrete.mk k)))
      h_id1 h_id2
    have hmap1 : eqToHom (congrArg (fun k : π_ov.U ⟶ U_A =>
          (p_A.app ⟨op π_ov.U⟩).toFunctor.obj (ULift.up (Discrete.mk k))) h_id1.symm) =
        (p_A.app ⟨op π_ov.U⟩).toFunctor.map
          (eqToHom (congrArg (fun k : π_ov.U ⟶ U_A =>
            (ULift.up (Discrete.mk k) : (schemeStack U_A).toSchPseudofunctor.obj ⟨op π_ov.U⟩))
            h_id1.symm)) :=
      (eqToHom_map (p_A.app ⟨op π_ov.U⟩).toFunctor _).symm
    have hmap2 : eqToHom (congrArg (fun k : π_ov.U ⟶ U_A =>
          (p_A.app ⟨op π_ov.U⟩).toFunctor.obj (ULift.up (Discrete.mk k))) h_id2.symm) =
        (p_A.app ⟨op π_ov.U⟩).toFunctor.map
          (eqToHom (congrArg (fun k : π_ov.U ⟶ U_A =>
            (ULift.up (Discrete.mk k) : (schemeStack U_A).toSchPseudofunctor.obj ⟨op π_ov.U⟩))
            h_id2.symm)) :=
      (eqToHom_map (p_A.app ⟨op π_ov.U⟩).toFunctor _).symm
    rw [hmap1, hmap2]
    change _ ≫ (f₂.α (op π_ov.U) (𝟙 π_ov.U)).hom = _
    rw [hiso₂]
    dsimp only [θ₀, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
    have hL : (p_A.app ⟨op π_ov.U⟩).toFunctor.map
            (eqToHom (congrArg (fun k : π_ov.U ⟶ U_A =>
              (ULift.up (Discrete.mk k) : (schemeStack U_A).toSchPseudofunctor.obj ⟨op π_ov.U⟩))
              h_id1.symm)) ≫
          ((p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₁_id) ≫
            (R_ov.objOf x₀).iso.hom ≫
            (p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₂_id.symm)) =
        (p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₁) ≫
          ((R_ov.objOf x₀).iso.hom ≫
            (p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₂_id.symm)) := by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
      exact congrArg (· ≫ _) (congrArg (p_A.app ⟨op π_ov.U⟩).toFunctor.map (schemeStack_hom_eq' _ _))
    have hR : ((p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₁) ≫
          (R_ov.objOf x₀).iso.hom ≫
          (p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₂.symm)) ≫
          (p_A.app ⟨op π_ov.U⟩).toFunctor.map
            (eqToHom (congrArg (fun k : π_ov.U ⟶ U_A =>
              (ULift.up (Discrete.mk k) : (schemeStack U_A).toSchPseudofunctor.obj ⟨op π_ov.U⟩))
              h_id2.symm)) =
        (p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₁) ≫
          ((R_ov.objOf x₀).iso.hom ≫
            (p_A.app ⟨op π_ov.U⟩).toFunctor.map (eqToHom hr₂_id.symm)) := by
      rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp]
      exact congrArg (_ ≫ _ ≫ ·)
        (congrArg (p_A.app ⟨op π_ov.U⟩).toFunctor.map (schemeStack_hom_eq' _ _))
    exact hL.trans hR.symm

set_option backward.isDefEq.respectTransparency false in
/-- Helper (Part 1): the section `sU` extracted from a small-étale presheaf isomorphism `θ` over
`denseOpenEtaleSubcategory X A` satisfies overlap compatibility on all parallel arrows into `uObj`. -/
private theorem denseOpen_section_overlap_compat
    {X : StackInGroupoids.{u}}
    (LN : StackFiniteLocallyFreeModule X)
    (eUnit : (stackFiniteLocallyFree_unit X).carrier ≅
      _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)))
    (A : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s})
    (θ : @Iso _ (@PresheafOfModules.instCategory (denseOpenEtaleSubcategory X A)
        (ObjectProperty.FullSubcategory.category _) _)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf LN.carrier))
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier)))
    {U_A : Scheme.{u}} (p_A : StackInGroupoids.Hom (schemeStack U_A) X)
    (hp_A : IsRepresentableWith (HoldsViaSome @Etale) p_A)
    (hW_A : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ AlgSpace.ofScheme.obj U_A) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        ((ofPresheafHom g.hom).vcomp p_A) t ∈ A.1) :
    let : Category (denseOpenEtaleSubcategory X A) := ObjectProperty.FullSubcategory.category _
    let W_A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U_A, p_A, hp_A⟩
    let j_A : W_A.V.obj.Elements := W_A.V.obj.elementsMk (op U_A) (𝟙 U_A)
    let uObj := (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨U_A, ULift.up (Discrete.mk (𝟙 U_A))⟩
    let sU : LN.carrier.val.obj (op uObj) :=
      ((θ.inv.app (op (⟨W_A, hW_A⟩ : denseOpenEtaleSubcategory X A)))
        (etaleUnitOneSection eUnit W_A)).1 j_A
    ∀ (w : X.toSchPseudofunctor.CoGrothendieck) (a₁ a₂ : w ⟶ uObj),
      LN.carrier.val.map a₁.op sU = LN.carrier.val.map a₂.op sU := by
  intro _ W_A j_A uObj sU
  obtain ⟨R_ov, π_ov, _⟩ := hp_A.2.2 U_A p_A
  refine section_overlap_compat_of_spaceRep_eq p_A R_ov π_ov LN.carrier sU ?_
  · let pr₁ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toSource)
    let pr₂ : π_ov.U ⟶ U_A := yoneda.preimage (π_ov.a ≫ R_ov.toBase)
    have hpr₁_et : Etale pr₁ := etale_of_atlas_toSource R_ov hp_A π_ov
    have hpr₁_rep : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom (yoneda.map pr₁)) :=
      (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map pr₁)).1
        ((schemeYoneda_morphism_isEtale_iff U_A π_ov.U pr₁).1 hpr₁_et)
    let p_ov : StackInGroupoids.Hom (schemeStack π_ov.U) X :=
      (ofPresheafHom (yoneda.map pr₁)).vcomp p_A
    have hp_ov : IsRepresentableWith (HoldsViaSome @Etale) p_ov :=
      compositionRepresentableEtale _ p_A hpr₁_rep hp_A
    let W_ov : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj π_ov.U, p_ov, hp_ov⟩
    let f₁ : W_ov ⟶ W_A := ⟨AlgSpace.ofScheme.map pr₁, Iso.refl _⟩
    have hW_ov : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W_ov.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T ((ofPresheafHom g.hom).vcomp W_ov.v) t ∈ A.1 :=
      denseOpenEtale_mem_of_hom A.1 f₁ hW_A
    have hr_app : ∀ (T : Scheme.{u}ᵒᵖ) (g : T.unop ⟶ π_ov.U),
        ULift.up (Discrete.mk (g ≫ pr₁)) = (R_ov.objOf (π_ov.a.app T g)).fst ∧
        ULift.up (Discrete.mk (g ≫ pr₂)) = (R_ov.objOf (π_ov.a.app T g)).snd := by
      intro T g
      constructor
      · apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_A) T).injective
        change g ≫ pr₁ = (π_ov.a ≫ R_ov.toSource).app T g
        rw [← yoneda.map_preimage (π_ov.a ≫ R_ov.toSource)]
        rfl
      · apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_A) T).injective
        change g ≫ pr₂ = (π_ov.a ≫ R_ov.toBase).app T g
        rw [← yoneda.map_preimage (π_ov.a ≫ R_ov.toBase)]
        rfl
    let α₂ : ∀ (T : Scheme.{u}ᵒᵖ) (g : W_ov.V.obj.obj T),
        (W_ov.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
          (W_A.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((AlgSpace.ofScheme.map pr₂).hom.app T g))) := fun T g =>
      (p_A.app ⟨T⟩).toFunctor.mapIso (eqToIso (hr_app T g).1) ≪≫
        (R_ov.objOf (π_ov.a.app T g)).iso ≪≫
        (p_A.app ⟨T⟩).toFunctor.mapIso (eqToIso (hr_app T g).2.symm)
    let hf₂_compat := fun {T T' : Scheme.{u}ᵒᵖ} (v : T ⟶ T') (g : W_ov.V.obj.obj T) =>
      overlapEtaleSiteHom_compat p_A hp_A R_ov π_ov hpr₁_rep hr_app v g
    let f₂ : W_ov ⟶ W_A := EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map pr₂) α₂ hf₂_compat
    let j_ov : W_ov.V.obj.Elements := W_ov.V.obj.elementsMk (op π_ov.U) (𝟙 π_ov.U)
    let g₁_hom : j_A ⟶ (NatTrans.mapElements f₁.φ.hom).obj j_ov :=
      ⟨(𝟙 π_ov.U ≫ pr₁).op, by change (𝟙 π_ov.U ≫ pr₁) ≫ 𝟙 U_A = _; exact Category.comp_id _⟩
    let g₂_hom : j_A ⟶ (NatTrans.mapElements f₂.φ.hom).obj j_ov :=
      ⟨(𝟙 π_ov.U ≫ pr₂).op, by change (𝟙 π_ov.U ≫ pr₂) ≫ 𝟙 U_A = _; exact Category.comp_id _⟩
    have hval := denseOpen_section_overlap_from_iso LN eUnit A θ hW_A hW_ov f₁ f₂ j_A j_ov
      g₁_hom g₂_hom
    obtain ⟨e, he1, he2⟩ := denseOpen_section_overlap_arrows_eq p_A hp_A R_ov π_ov hpr₁_rep
      (hr_app (op π_ov.U) (𝟙 π_ov.U)).1 (hr_app (op π_ov.U) (𝟙 π_ov.U)).2 f₂.iso
      (congrArg Iso.hom (@etaleSiteHom_α_ofComponents X.toSchPseudofunctor W_ov W_A
        (AlgSpace.ofScheme.map pr₂) α₂ hf₂_compat (op π_ov.U) (𝟙 π_ov.U)))
    have htrans : ∀ {a b : X.toSchPseudofunctor.CoGrothendieck} (eq : a = b)
        (q₁' q₂' : a ⟶ uObj) (q₁ q₂ : b ⟶ uObj),
        q₁' = eqToHom eq ≫ q₁ → q₂' = eqToHom eq ≫ q₂ →
        LN.carrier.val.presheaf.map q₁'.op sU = LN.carrier.val.presheaf.map q₂'.op sU →
        LN.carrier.val.presheaf.map q₁.op sU = LN.carrier.val.presheaf.map q₂.op sU := by
      intro a b eq q₁' q₂' q₁ q₂ h1 h2 heq
      subst eq
      simpa [h1, h2] using heq
    exact htrans e _ _ _ _ he1 he2 hval

set_option backward.isDefEq.respectTransparency false in
/-- Helper (Part 2): the section `sU` extracted from a small-étale presheaf isomorphism `θ` over
`denseOpenEtaleSubcategory X A` is nowhere-vanishing at every field-valued point of `U_A`. -/
private theorem denseOpen_section_nowhere_vanishing
    {X : StackInGroupoids.{u}}
    (LN : StackFiniteLocallyFreeModule X)
    (eUnit : (stackFiniteLocallyFree_unit X).carrier ≅
      _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)))
    (A : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s})
    (θ : @Iso _ (@PresheafOfModules.instCategory (denseOpenEtaleSubcategory X A)
        (ObjectProperty.FullSubcategory.category _) _)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf LN.carrier))
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier)))
    {U_A : Scheme.{u}} (p_A : StackInGroupoids.Hom (schemeStack U_A) X)
    (hp_A : IsRepresentableWith (HoldsViaSome @Etale) p_A)
    (hW_A : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ AlgSpace.ofScheme.obj U_A) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        ((ofPresheafHom g.hom).vcomp p_A) t ∈ A.1) :
    let : Category (denseOpenEtaleSubcategory X A) := ObjectProperty.FullSubcategory.category _
    let W_A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U_A, p_A, hp_A⟩
    let j_A : W_A.V.obj.Elements := W_A.V.obj.elementsMk (op U_A) (𝟙 U_A)
    let uObj := (Pseudofunctor.CoGrothendieck.map p_A).obj ⟨U_A, ULift.up (Discrete.mk (𝟙 U_A))⟩
    let sU : LN.carrier.val.obj (op uObj) :=
      ((θ.inv.app (op (⟨W_A, hW_A⟩ : denseOpenEtaleSubcategory X A)))
        (etaleUnitOneSection eUnit W_A)).1 j_A
    ∀ (K : Type u) [Field K] (f : Spec (CommRingCat.of K) ⟶ uObj.base),
      LN.carrier.val.map
        (Quiver.Hom.op (⟨f, 𝟙 _⟩ : (⟨Spec (CommRingCat.of K),
          (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj.fiber⟩ :
            X.toSchPseudofunctor.CoGrothendieck) ⟶ uObj)) sU ≠ 0 := by
  intro _ W_A j_A uObj sU K _ f hzero
  let R_big := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)
  let mkOne := etaleUnitOneSection eUnit
  have hmkOne_nat : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : W₁ ⟶ W₂),
      ((stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier).map f.op)
        (mkOne W₂) = mkOne W₁ := etaleUnitOneSection_nat eUnit
  let W_A' : denseOpenEtaleSubcategory X A := ⟨W_A, hW_A⟩
  let s_et : ModuleCat.sectionsSubmodule (etaleSectionsFunctor LN.carrier W_A) :=
    (θ.inv.app (op W_A')) (mkOne W_A)
  · let pt : U_A := f (default : Spec (CommRingCat.of K))
    let i := U_A.affineCover.idx pt
    let V := U_A.affineCover.X i
    let ι : V ⟶ U_A := U_A.affineCover.f i
    have hrange : Set.range f ⊆ Set.range ι := by
      rintro _ ⟨x, rfl⟩
      have hx : x = (default : Spec (CommRingCat.of K)) := Subsingleton.elim _ _
      rw [hx]
      exact U_A.affineCover.covers pt
    let g : Spec (CommRingCat.of K) ⟶ V := IsOpenImmersion.lift ι f hrange
    have hgf : g ≫ ι = f := IsOpenImmersion.lift_fac ι f hrange
    let p_V : StackInGroupoids.Hom (schemeStack V) X :=
      (ofPresheafHom (yoneda.map ι)).vcomp p_A
    have hp_V : IsRepresentableWith (HoldsViaSome @Etale) p_V :=
      compositionRepresentableEtale _ p_A (isRepresentableEtale_of_openImmersion ι) hp_A
    let W_V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj V, p_V, hp_V⟩
    let i_V : W_V ⟶ W_A := ⟨AlgSpace.ofScheme.map ι, Iso.refl _⟩
    have hW_V : ∀ (T : Scheme.{u}) (h : AlgSpace.ofScheme.obj T ⟶ W_V.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T ((ofPresheafHom h.hom).vcomp W_V.v) t ∈ A.1 :=
      denseOpenEtale_mem_of_hom A.1 i_V hW_A
    let W_V' : denseOpenEtaleSubcategory X A := ⟨W_V, hW_V⟩
    let j_V : W_V.V.obj.Elements := W_V.V.obj.elementsMk (op V) (𝟙 V)
    let vObj : X.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map p_V).obj ⟨V, ULift.up (Discrete.mk (𝟙 V))⟩
    let s_V_et : ModuleCat.sectionsSubmodule (etaleSectionsFunctor LN.carrier W_V) :=
      (θ.inv.app (op W_V')) (mkOne W_V)
    let s_V : LN.carrier.val.obj (op vObj) := s_V_et.1 j_V
    -- Show `r ↦ r • s_V` is bijective from `R_big(vObj)` to `LN.carrier.val.obj (op vObj)`!
    let eV : R_big.obj.obj (op vObj) ≃+* Γ(V, ⊤) := structureSheafRingEquivGamma X vObj
    let toGlobV : R_big.obj.obj (op vObj) → globalFunctions W_V.V.obj := fun r =>
      (representedGlobalSectionsEvaluation V).symm (eV r)
    have hbij : Function.Bijective (fun r : R_big.obj.obj (op vObj) => r • s_V) := by
      have h1 : Function.Bijective (fun r : R_big.obj.obj (op vObj) => toGlobV r • mkOne W_V) := by
        have hev := evalAtId_bijective (stackFiniteLocallyFree_unit X).carrier p_V hp_V
        have hcomp_eval : (fun r : R_big.obj.obj (op vObj) => ((toGlobV r • mkOne W_V).1 j_V)) =
            fun r : R_big.obj.obj (op vObj) => eUnit.inv.val.app (op vObj) r := by
          funext r
          change (representedGlobalSectionsEvaluation V ((representedGlobalSectionsEvaluation V).symm (eV r)) :
              R_big.obj.obj (op vObj)) • eUnit.inv.val.app (op vObj) (1 : R_big.obj.obj (op vObj)) = _
          rw [RingEquiv.apply_symm_apply]
          have hm := (eUnit.inv.val.app (op vObj)).hom.map_smul r (1 : R_big.obj.obj (op vObj))
          rw [smul_eq_mul, mul_one] at hm
          exact hm.symm
        have heUnit_bij : Function.Bijective (eUnit.inv.val.app (op vObj)) := by
          refine Function.bijective_iff_has_inverse.mpr ⟨eUnit.hom.val.app (op vObj), ?_, ?_⟩
          · intro x; exact congrArg (fun α => α.val.app (op vObj) x) eUnit.inv_hom_id
          · intro x; exact congrArg (fun α => α.val.app (op vObj) x) eUnit.hom_inv_id
        have hev' : Function.Bijective (fun s : ModuleCat.sectionsSubmodule
            (etaleSectionsFunctor (stackFiniteLocallyFree_unit X).carrier W_V) => s.1 j_V) := hev
        have hcomp_bij : Function.Bijective ((fun s : ModuleCat.sectionsSubmodule
              (etaleSectionsFunctor (stackFiniteLocallyFree_unit X).carrier W_V) => s.1 j_V) ∘
            (fun r : R_big.obj.obj (op vObj) => toGlobV r • mkOne W_V)) := by
          change Function.Bijective (fun r : R_big.obj.obj (op vObj) => (toGlobV r • mkOne W_V).1 j_V)
          rw [hcomp_eval]
          exact heUnit_bij
        exact (Function.Bijective.of_comp_iff' hev' _).mp hcomp_bij
      have h2 : Function.Bijective (θ.inv.app (op W_V')) := by
        refine Function.bijective_iff_has_inverse.mpr ⟨θ.hom.app (op W_V'), ?_, ?_⟩
        · intro x; exact congrArg (fun α => α.app (op W_V') x) θ.inv_hom_id
        · intro x; exact congrArg (fun α => α.app (op W_V') x) θ.hom_inv_id
      have h3 : Function.Bijective (fun s : ModuleCat.sectionsSubmodule
          (etaleSectionsFunctor LN.carrier W_V) => s.1 j_V) :=
        evalAtId_bijective LN.carrier p_V hp_V
      have hcomp_eq : (fun r : R_big.obj.obj (op vObj) => r • s_V) =
          (fun s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor LN.carrier W_V) => s.1 j_V) ∘
            (θ.inv.app (op W_V')) ∘
            (fun r : R_big.obj.obj (op vObj) => toGlobV r • mkOne W_V) := by
        funext r
        dsimp only [Function.comp_apply]
        symm
        rw [(θ.inv.app (op W_V')).hom.map_smul]
        change (representedGlobalSectionsEvaluation V ((representedGlobalSectionsEvaluation V).symm (eV r)) :
            R_big.obj.obj (op vObj)) • s_V = _
        rw [RingEquiv.apply_symm_apply]
        rfl
      rw [hcomp_eq]
      exact h3.comp (h2.comp h1)
    -- Apply `section_ne_zero_at_fieldPoint_of_affine_basis` to get a contradiction with `hzero`!
    apply section_ne_zero_at_fieldPoint_of_affine_basis LN p_V s_V hbij K g
    -- Relate `s_V` to `sU` via naturality of `θ.inv` along `i_V : W_V' ⟶ W_A'`!
    let i_V' : W_V' ⟶ W_A' := ObjectProperty.homMk i_V
    have hnat_V := (ConcreteCategory.congr_hom (θ.inv.naturality i_V'.op) (mkOne W_A)).symm
    change ((stackFiniteLocallyFree_etalePresheaf LN.carrier).map i_V.op) s_et =
        (θ.inv.app (op W_V'))
          (((stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit X).carrier).map i_V.op)
            (mkOne W_A)) at hnat_V
    rw [hmkOne_nat i_V] at hnat_V
    let gV_hom : j_A ⟶ (NatTrans.mapElements i_V.φ.hom).obj j_V :=
      ⟨(𝟙 V ≫ ι).op, by change (𝟙 V ≫ ι) ≫ 𝟙 U_A = _; exact Category.comp_id _⟩
    let arrowV : vObj ⟶ uObj :=
      etaleSiteHomToCoGroth i_V j_V ≫ etaleElemHomToCoGroth W_A gV_hom
    have hsV_eq : s_V = LN.carrier.val.map arrowV.op sU := by
      have h1 := congrArg (fun t => t.1 j_V) hnat_V.symm
      change s_V = LN.carrier.val.presheaf.map (etaleSiteHomToCoGroth i_V j_V).op
        (s_et.1 ((NatTrans.mapElements i_V.φ.hom).obj j_V)) at h1
      have h2 : s_et.1 ((NatTrans.mapElements i_V.φ.hom).obj j_V) =
          LN.carrier.val.presheaf.map (etaleElemHomToCoGroth W_A gV_hom).op sU :=
        (s_et.2 gV_hom).symm
      rw [h2] at h1
      have hcomp := ConcreteCategory.congr_hom
        ((LN.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp
          (etaleElemHomToCoGroth W_A gV_hom).op (etaleSiteHomToCoGroth i_V j_V).op) sU
      exact h1.trans hcomp.symm
    have harrowV_base : arrowV.base = ι := by
      change 𝟙 V ≫ (𝟙 V ≫ ι) = ι
      rw [Category.id_comp, Category.id_comp]
    let g_V : (⟨Spec (CommRingCat.of K),
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj vObj.fiber⟩ :
        X.toSchPseudofunctor.CoGrothendieck) ⟶ vObj := ⟨g, 𝟙 _⟩
    let f_U : (⟨Spec (CommRingCat.of K),
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj.fiber⟩ :
        X.toSchPseudofunctor.CoGrothendieck) ⟶ uObj := ⟨f, 𝟙 _⟩
    obtain ⟨e, -, hecomp⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
      (g_V ≫ arrowV) f_U (𝟙 _) (by
        change 𝟙 _ ≫ f = g ≫ arrowV.base
        rw [Category.id_comp, harrowV_base, hgf])
    have h1 : LN.carrier.val.presheaf.map g_V.op s_V =
        LN.carrier.val.presheaf.map (g_V ≫ arrowV).op sU :=
      (congrArg (LN.carrier.val.presheaf.map g_V.op) hsV_eq).trans
        (ConcreteCategory.congr_hom
          ((LN.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp arrowV.op g_V.op) sU).symm
    have h2 : LN.carrier.val.presheaf.map (g_V ≫ arrowV).op sU =
        LN.carrier.val.presheaf.map (e ≫ f_U).op sU :=
      congrArg (fun q => LN.carrier.val.presheaf.map q.op sU) hecomp.symm
    have h3 : LN.carrier.val.presheaf.map (e ≫ f_U).op sU =
        LN.carrier.val.presheaf.map e.op (LN.carrier.val.presheaf.map f_U.op sU) :=
      ConcreteCategory.congr_hom
        ((LN.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp f_U.op e.op) sU
    have h4 : LN.carrier.val.presheaf.map e.op (LN.carrier.val.presheaf.map f_U.op sU) = 0 :=
      (congrArg (LN.carrier.val.presheaf.map e.op) hzero).trans
        (map_zero (LN.carrier.val.presheaf.map e.op).hom)
    exact h1.trans (h2.trans (h3.trans h4))

/-- Every family `LN : ℕ → StackFiniteLocallyFreeModule V.W.toStack` of rank-one Cartesian finite
locally free modules on an integral closed substack `V` of a separated finite-type DM stack `Y`
whose small-étale restrictions agree with the `n`-fold sheaf tensor powers of a rank-one module `L`
has a positive term `LN N` (`1 ≤ N`) that is trivial on the big fppf site of the open complement
of a proper closed substack `T_A ⊂ V`. -/
theorem exists_denseOpen_of_toEtale_natPow_iso {B : Scheme.{u}} (Y : StackOver B)
    (V : IntegralClosedSubstack Y)
    (L : StackFiniteLocallyFreeModule V.W.toStack)
    (hL : ∀ (x : V.W.toStack.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (LN_fam : ℕ → StackFiniteLocallyFreeModule V.W.toStack)
    (hLN_rank : ∀ (n : ℕ) (x : V.W.toStack.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((LN_fam n).pullback x).rank t = 1)
    (hLN_etale : ∀ n : ℕ,
      let toComm := _root_.SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison V.W.toStack).hom
      let fromComm := _root_.SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison V.W.toStack).inv
      Nonempty (stackFiniteLocallyFree_toEtale (LN_fam n) ≅
        fromComm.obj (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing V.W.toStack.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale L)) n).1)) :
    ∃ (N : ℕ) (_ : 1 ≤ N)
      (A : Set (dmFiniteTypeProperStacks.points V.W.toStack))
      (_ : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A)
      (_ : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A)
      (T_A : ClosedSubstack V.W.toStack),
      (∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        T_A.objects.prop ⟨op a.S⟩ a.x ↔
          (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ A) ∧
      Nonempty ((stackFiniteLocallyFree_pullback
          (T_A.openComplement (V.W.toStackOver Y)).2.left (LN_fam N)).carrier ≅
        (stackFiniteLocallyFree_unit (T_A.openComplement (V.W.toStackOver Y)).1.X).carrier) := by
  let VX := V.W.toStackOver Y
  let Vtop := wholeIntegralClosedSubstack Y V
  have hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : VX.X.toSchPseudofunctor.obj T),
      Vtop.W.objects.prop T x := by
    intro T x
    change (ClosedSubstack.top V.W.toStack).objects.prop T x
    rw [ClosedSubstack.top_objects_prop]
    trivial
  let eComp := structureSheafComparison VX.X
  let toComm := _root_.SheafOfModules.restrictScalars.{u + 1} eComp.hom
  let fromComm := _root_.SheafOfModules.restrictScalars.{u + 1} eComp.inv
  let L_et := stackFiniteLocallyFree_toEtale L
  have hL_inv : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf VX.X.toSchPseudofunctor)
      L_et :=
    etaleModuleHasRank_one_isInvertible L_et
      (stackFiniteLocallyFree_toEtale_hasRank Vtop.isDeligneMumford L 1 hL)
  let L_comm := toComm.obj L_et
  have hL_comm_inv : TauCeti.SheafOfModules.IsInvertible
      (C := AlgebraicSpaceEtaleObject VX.X.toSchPseudofunctor)
      (J := etaleTopology VX.X.toSchPseudofunctor) L_comm :=
    isInvertible_restrictScalars_of_isIso eComp.hom L_et
  obtain ⟨N, hN, A, ⟨η⟩⟩ :=
    @exists_tensorPower_iso_structureSheaf_on_denseOpen _ VX Vtop hall L_comm hL_comm_inv
  let LN := LN_fam N
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points VX.X) :=
    dmFiniteTypeProperStacks.pointsTopology VX.X
  obtain ⟨T_A, hT_A⟩ := exists_closedSubstack_of_isClosed VX
    ⟨Vtop.isDeligneMumford, Vtop.isSeparated, Vtop.isFiniteType⟩ A.1ᶜ A.2.1.isClosed_compl
  refine ⟨N, hN, A.1, A.2.1, A.2.2, T_A, hT_A, ?_⟩
  obtain ⟨hNatPow⟩ := hLN_etale N
  obtain ⟨hUnitEt⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := VX.X)
  let : Category (denseOpenEtaleSubcategory VX.X A) := ObjectProperty.FullSubcategory.category _
  let φ := toSheafify (etaleTopology VX.X.toSchPseudofunctor)
    (structurePresheaf VX.X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  have := stackFiniteLocallyFree_toEtaleUnit_isIso LN
  have := stackFiniteLocallyFree_toEtaleUnit_isIso (stackFiniteLocallyFree_unit VX.X)
  have hθ : Nonempty (@Iso _ (@PresheafOfModules.instCategory (denseOpenEtaleSubcategory VX.X A)
        (ObjectProperty.FullSubcategory.category _) _)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory VX.X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf VX.X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf LN.carrier))
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory VX.X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (structurePresheaf VX.X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit VX.X).carrier))) := by
    let P_A : ObjectProperty (AlgebraicSpaceEtaleObject VX.X.toSchPseudofunctor) :=
      fun V => ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme VX.X T ((ofPresheafHom g.hom).vcomp V.v) t ∈ A.1
    let _ : Category P_A.FullSubcategory := ObjectProperty.FullSubcategory.category P_A
    let psh := PresheafOfModules.pushforward₀ (ObjectProperty.ι P_A)
      (structurePresheaf VX.X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
    let u₁ : psh.obj (stackFiniteLocallyFree_etalePresheaf LN.carrier) ≅
        psh.obj ((PresheafOfModules.pushforward (F := 𝟭 _) φ).obj
          ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf VX.X.toSchPseudofunctor).obj)).obj
            (stackFiniteLocallyFree_toEtale LN).val)) :=
      psh.mapIso (@asIso _ _ _ _ (stackFiniteLocallyFree_toEtaleUnit LN)
        (stackFiniteLocallyFree_toEtaleUnit_isIso LN))
    let u₂ : psh.obj (stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit VX.X).carrier) ≅
        psh.obj ((PresheafOfModules.pushforward (F := 𝟭 _) φ).obj
          ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf VX.X.toSchPseudofunctor).obj)).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit VX.X)).val)) :=
      psh.mapIso (@asIso _ _ _ _ (stackFiniteLocallyFree_toEtaleUnit (stackFiniteLocallyFree_unit VX.X))
        (stackFiniteLocallyFree_toEtaleUnit_isIso (stackFiniteLocallyFree_unit VX.X)))
    let e1 := psh.mapIso ((PresheafOfModules.pushforward (F := 𝟭 _) φ).mapIso
      ((PresheafOfModules.restrictScalars (𝟙 _)).mapIso
        ((_root_.SheafOfModules.forget _).mapIso hNatPow)))
    let e3 := psh.mapIso ((PresheafOfModules.pushforward (F := 𝟭 _) φ).mapIso
      ((PresheafOfModules.restrictScalars (𝟙 _)).mapIso
        ((_root_.SheafOfModules.forget _).mapIso
          (restrictScalars_unit_iso eComp ≪≫ hUnitEt.symm))))
    let η_res := (PresheafOfModules.restrictScalars
        (Functor.whiskerLeft (ObjectProperty.ι P_A).op φ)).mapIso
      ((PresheafOfModules.restrictScalars
        (Functor.whiskerLeft (ObjectProperty.ι P_A).op eComp.inv.hom)).mapIso η)
    exact ⟨u₁ ≪≫ e1 ≪≫ η_res ≪≫ e3 ≪≫ u₂.symm⟩
  obtain ⟨θ⟩ := hθ
  -- Restrict an étale surjective atlas `p : schemeStack U ⟶ VX.X` of `V` to `U_A = p⁻¹(A)`.
  obtain ⟨U, p, hp_et, hp_surj⟩ := V.etaleAtlas_exists
  have hp_cont : Continuous (dmFiniteTypeProperStacks.pointOfScheme VX.X U p) :=
    continuous_iSup_rng (i := U) (continuous_iSup_rng (i := p) continuous_coinduced_rng)
  let U_A : U.Opens := ⟨(dmFiniteTypeProperStacks.pointOfScheme VX.X U p) ⁻¹' A.1,
    A.2.1.preimage hp_cont⟩
  let p_A : StackInGroupoids.Hom (schemeStack U_A.toScheme) VX.X :=
    (ofPresheafHom (yoneda.map U_A.ι)).vcomp p
  have hp_A : IsRepresentableWith (HoldsViaSome @Etale) p_A :=
    compositionRepresentableEtale _ p (isRepresentableEtale_of_openImmersion U_A.ι) hp_et
  have hW_A : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ AlgSpace.ofScheme.obj U_A.toScheme)
      (t : T), dmFiniteTypeProperStacks.pointOfScheme VX.X T ((ofPresheafHom g.hom).vcomp p_A) t ∈ A.1 := by
    intro T g t
    let g₀ : T ⟶ U_A.toScheme := yoneda.preimage g.hom
    have hg : g.hom = yoneda.map g₀ := (yoneda.map_preimage g.hom).symm
    have hpt1 : dmFiniteTypeProperStacks.pointOfScheme VX.X T ((ofPresheafHom g.hom).vcomp p_A) t =
        dmFiniteTypeProperStacks.pointOfScheme VX.X U_A.toScheme p_A (g₀ t) := by
      rw [hg]
      exact pointOfScheme_vcomp_ofPresheafHom g₀ p_A t
    have hpt2 : dmFiniteTypeProperStacks.pointOfScheme VX.X U_A.toScheme p_A (g₀ t) =
        dmFiniteTypeProperStacks.pointOfScheme VX.X U p (U_A.ι (g₀ t)) :=
      pointOfScheme_vcomp_ofPresheafHom U_A.ι p (g₀ t)
    rw [hpt1, hpt2]
    exact (g₀ t).2
  obtain ⟨eUnit⟩ := stackFiniteLocallyFree_unit_carrierIso VX.X
  let W_A : AlgebraicSpaceEtaleObject VX.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U_A.toScheme, p_A, hp_A⟩
  let j_A_elem : W_A.V.obj.Elements := W_A.V.obj.elementsMk (op U_A.toScheme) (𝟙 U_A.toScheme)
  let uObj_VX := (Pseudofunctor.CoGrothendieck.map p_A).obj
    ⟨U_A.toScheme, ULift.up (Discrete.mk (𝟙 U_A.toScheme))⟩
  let sU : LN.carrier.val.obj (op uObj_VX) :=
    ((θ.inv.app (op (⟨W_A, hW_A⟩ : denseOpenEtaleSubcategory VX.X A)))
      (etaleUnitOneSection eUnit W_A)).1 j_A_elem
  have hcompat_VX := denseOpen_section_overlap_compat LN eUnit A θ p_A hp_A hW_A
  have hnz_VX := denseOpen_section_nowhere_vanishing LN eUnit A θ p_A hp_A hW_A
  -- Lift `uObj` to `V_A := (T_A.openComplement VX).1`, verify `hcov`, `hcompat`, `hnz`, and apply
  -- `stackFiniteLocallyFree_iso_unit_of_fppf_cover_section`!
  let V_A := (T_A.openComplement VX).1
  let j_A := (T_A.openComplement VX).2.left
  have huObj_mem : (T_A.openComplementObjects VX.X).prop ⟨op uObj_VX.base⟩ uObj_VX.fiber := by
    intro K _ f hf
    let ptK : dmFiniteTypeProperStacks.points VX.X :=
      Quot.mk _ ⟨Spec (CommRingCat.of K), ⟨CommRingCat.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
        (VX.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj_VX.fiber⟩
    have hnotA : ptK ∉ A.1 :=
      (hT_A ⟨Spec (CommRingCat.of K), ⟨CommRingCat.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, _⟩).mp hf
    apply hnotA
    -- Compare `ptK` with `pointOfScheme VX.X (Spec K) ((ofPresheafHom (yoneda.map f)).vcomp p_A) default`!
    let k0 : Spec (CommRingCat.of K) := default
    have hpt_eq : ptK = dmFiniteTypeProperStacks.pointOfScheme VX.X (Spec (CommRingCat.of K))
        ((ofPresheafHom (yoneda.map f)).vcomp p_A) k0 := by
      have hiso : (VX.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj_VX.fiber ≅
          (((ofPresheafHom (yoneda.map f)).vcomp p_A).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K))))) :=
        ((Cat.Hom.toNatIso (p_A.naturality f.op.toLoc)).app (ULift.up (Discrete.mk (𝟙 U_A.toScheme)))).symm ≪≫
          (p_A.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso (eqToIso
            (congrArg (fun k : Spec (CommRingCat.of K) ⟶ U_A.toScheme =>
              (ULift.up (Discrete.mk k) :
                (schemeStack U_A.toScheme).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩))
              ((Category.comp_id f).trans (Category.id_comp f).symm)))
      have h1 := coarseGenericPoint_eq_of_iso _ _ hiso k0
      -- `StackPoints.ofObj y k0` for `y` over `Spec K` equals `Quot.mk _ ⟨Spec K, ..., y⟩`!
      have h2 : ptK = StackPoints.ofObj
          ((VX.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj_VX.fiber) k0 := by
        apply Quot.sound
        let ι0 := (Spec (CommRingCat.of K)).fromSpecResidueField k0
        refine ⟨Spec ((Spec (CommRingCat.of K)).residueField k0),
          ⟨(Spec (CommRingCat.of K)).residueField k0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ι0, 𝟙 _, ⟨((Cat.Hom.toNatIso (VX.X.toSchPseudofunctor.mapId _)).app _).symm⟩⟩
      exact h2.trans h1
    rw [hpt_eq]
    exact hW_A (Spec (CommRingCat.of K)) (AlgSpace.ofScheme.map f) k0
  let uObj_VA : V_A.X.toSchPseudofunctor.CoGrothendieck :=
    ⟨uObj_VX.base, ⟨uObj_VX.fiber, huObj_mem⟩⟩
  have hcov_VA : ∀ y : V_A.X.toSchPseudofunctor.CoGrothendieck,
      ∃ (w : V_A.X.toSchPseudofunctor.CoGrothendieck) (q : w ⟶ y) (_ : w ⟶ uObj_VA),
        Flat q.base ∧ LocallyOfFinitePresentation q.base ∧ Surjective q.base := by
    intro y
    obtain ⟨wV, qw, aw, hflat, hlfp, hsurj⟩ :=
      fppf_cover_of_representable_smooth_surjective p (isRepresentableWith_smooth_of_etale hp_et)
        hp_surj ((Pseudofunctor.CoGrothendieck.map j_A).obj y)
    -- Step 1: `wV.fiber` lies in `T_A.openComplementObjects VX.X`.
    have hwV_mem : (T_A.openComplementObjects VX.X).prop ⟨op wV.base⟩ wV.fiber := by
      have hpull : (T_A.openComplementObjects VX.X).prop ⟨op wV.base⟩
          ((VX.X.toSchPseudofunctor.map qw.base.op.toLoc).toFunctor.obj y.fiber.1) :=
        (T_A.openComplementObjects VX.X).map_obj y.fiber.2 qw.base.op.toLoc
      have hgrp : IsGroupoid (VX.X.toSchPseudofunctor.obj ⟨op wV.base⟩) := VX.X.isGroupoid wV.base
      have : IsIso qw.fiber := hgrp.all_isIso qw.fiber
      exact ((T_A.openComplementObjects VX.X).prop ⟨op wV.base⟩).prop_of_iso
        (asIso qw.fiber).symm hpull
    -- Step 2: `Set.range aw.base ⊆ Set.range U_A.ι`.
    have hrange : Set.range aw.base ⊆ Set.range U_A.ι := by
      rintro _ ⟨pt, rfl⟩
      have hmem_pt : dmFiniteTypeProperStacks.pointOfScheme VX.X U p (aw.base pt) ∈ A.1 := by
        let K' := wV.base.residueField pt
        let ι_pt : Spec (CommRingCat.of K') ⟶ wV.base := wV.base.fromSpecResidueField pt
        have hnotT : ¬ T_A.objects.prop ⟨op (Spec (CommRingCat.of K'))⟩
            ((VX.X.toSchPseudofunctor.map ι_pt.op.toLoc).toFunctor.obj wV.fiber) :=
          hwV_mem K' ι_pt
        have hmemA : (show dmFiniteTypeProperStacks.points VX.X from
            Quot.mk _ ⟨Spec (CommRingCat.of K'), ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩,
              (VX.X.toSchPseudofunctor.map ι_pt.op.toLoc).toFunctor.obj wV.fiber⟩) ∈ A.1 := by
          by_contra hnot
          exact hnotT ((hT_A ⟨Spec (CommRingCat.of K'),
            ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩, _⟩).mpr hnot)
        -- Show this point equals `pointOfScheme VX.X U p (aw.base pt)`!
        have hpt_eq : (show dmFiniteTypeProperStacks.points VX.X from
            Quot.mk _ ⟨Spec (CommRingCat.of K'), ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩,
              (VX.X.toSchPseudofunctor.map ι_pt.op.toLoc).toFunctor.obj wV.fiber⟩) =
            dmFiniteTypeProperStacks.pointOfScheme VX.X U p (aw.base pt) := by
          let hgrp : IsGroupoid (VX.X.toSchPseudofunctor.obj ⟨op wV.base⟩) := VX.X.isGroupoid wV.base
          let e1 := (VX.X.toSchPseudofunctor.map ι_pt.op.toLoc).toFunctor.mapIso
            (@asIso _ _ _ _ aw.fiber (hgrp.all_isIso aw.fiber))
          let e2 := (Cat.Hom.toNatIso (VX.X.toSchPseudofunctor.mapComp aw.base.op.toLoc ι_pt.op.toLoc)).symm.app
            ((Pseudofunctor.CoGrothendieck.map p).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩).fiber
          let e3 := ((Cat.Hom.toNatIso (p.naturality (ι_pt ≫ aw.base).op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 U)))).symm
          let e4 := (p.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.mapIso (eqToIso
            (congrArg (fun k : Spec (CommRingCat.of K') ⟶ U =>
              (ULift.up (Discrete.mk k) :
                (schemeStack U).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K'))⟩))
              ((Category.comp_id (ι_pt ≫ aw.base)).trans (Category.id_comp (ι_pt ≫ aw.base)).symm)))
          let k0 : Spec (CommRingCat.of K') := default
          have h1 := coarseGenericPoint_eq_of_iso _ _ (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4) k0
          have h2 : (show dmFiniteTypeProperStacks.points VX.X from
              Quot.mk _ ⟨Spec (CommRingCat.of K'), ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩,
                (VX.X.toSchPseudofunctor.map ι_pt.op.toLoc).toFunctor.obj wV.fiber⟩) =
              StackPoints.ofObj ((VX.X.toSchPseudofunctor.map ι_pt.op.toLoc).toFunctor.obj wV.fiber) k0 := by
            apply Quot.sound
            let ι0 := (Spec (CommRingCat.of K')).fromSpecResidueField k0
            refine ⟨Spec ((Spec (CommRingCat.of K')).residueField k0),
              ⟨(Spec (CommRingCat.of K')).residueField k0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              ι0, 𝟙 _, ⟨((Cat.Hom.toNatIso (VX.X.toSchPseudofunctor.mapId _)).app _).symm⟩⟩
          have h3 : StackPoints.ofObj
                (((ofPresheafHom (yoneda.map (ι_pt ≫ aw.base))).vcomp p).app
                    ⟨op (Spec (CommRingCat.of K'))⟩ |>.toFunctor.obj
                  (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K')))))) k0 =
              dmFiniteTypeProperStacks.pointOfScheme VX.X U p (aw.base pt) := by
            have hpt_vc : dmFiniteTypeProperStacks.pointOfScheme VX.X (Spec (CommRingCat.of K'))
                ((ofPresheafHom (yoneda.map (ι_pt ≫ aw.base))).vcomp p) k0 =
                dmFiniteTypeProperStacks.pointOfScheme VX.X U p ((ι_pt ≫ aw.base) k0) :=
              pointOfScheme_vcomp_ofPresheafHom (ι_pt ≫ aw.base) p k0
            have hpt_val : (ι_pt ≫ aw.base) k0 = aw.base pt := by
              change aw.base (ι_pt k0) = aw.base pt
              congr 1
              exact wV.base.fromSpecResidueField_apply pt k0
            exact hpt_vc.trans (congrArg (dmFiniteTypeProperStacks.pointOfScheme VX.X U p) hpt_val)
          exact h2.trans (h1.trans h3)
        rw [← hpt_eq]
        exact hmemA
      exact ⟨⟨aw.base pt, hmem_pt⟩, rfl⟩
    -- Step 3: Lift `aw` to `uObj_VA` using `IsOpenImmersion.lift` and `StackBigFlatSite.factor_over`!
    let r_A : wV.base ⟶ U_A.toScheme := IsOpenImmersion.lift U_A.ι aw.base hrange
    have hr_A : r_A ≫ U_A.ι = aw.base := IsOpenImmersion.lift_fac U_A.ι aw.base hrange
    let uA_to_U : uObj_VX ⟶ (Pseudofunctor.CoGrothendieck.map p).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩ :=
      (Pseudofunctor.CoGrothendieck.map p).map
        (⟨U_A.ι, eqToHom (by
          change ULift.up (Discrete.mk (𝟙 U_A.toScheme ≫ U_A.ι)) =
            ULift.up (Discrete.mk (U_A.ι ≫ 𝟙 U))
          rw [Category.id_comp, Category.comp_id])⟩ :
          (⟨U_A.toScheme, ULift.up (Discrete.mk (𝟙 U_A.toScheme ≫ U_A.ι))⟩ :
            (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
            ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩)
    obtain ⟨a_VX, -, -⟩ := StackBigFlatSite.factor_over VX.X.toSchPseudofunctor VX.X.isGroupoid
      aw uA_to_U r_A hr_A
    let w : V_A.X.toSchPseudofunctor.CoGrothendieck := ⟨wV.base, ⟨wV.fiber, hwV_mem⟩⟩
    let q : w ⟶ y := ⟨qw.base, ObjectProperty.homMk qw.fiber⟩
    let a : w ⟶ uObj_VA := ⟨a_VX.base, ObjectProperty.homMk a_VX.fiber⟩
    exact ⟨w, q, a, hflat, hlfp, hsurj⟩
  have hL_VA : ∀ (x : V_A.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback j_A LN).pullback x).rank t = 1 :=
    fun x t => hLN_rank N ((Pseudofunctor.CoGrothendieck.map j_A).obj x) t
  exact stackFiniteLocallyFree_iso_unit_of_fppf_cover_section
    (stackFiniteLocallyFree_pullback j_A LN) hL_VA uObj_VA hcov_VA sU
    (fun w a₁ a₂ => hcompat_VX ((Pseudofunctor.CoGrothendieck.map j_A).obj w)
      ((Pseudofunctor.CoGrothendieck.map j_A).map a₁)
      ((Pseudofunctor.CoGrothendieck.map j_A).map a₂))
    (fun K _ f hzero => by
      let f_VA : (⟨Spec (CommRingCat.of K),
          (V_A.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj_VA.fiber⟩ :
          V_A.X.toSchPseudofunctor.CoGrothendieck) ⟶ uObj_VA := ⟨f, 𝟙 _⟩
      let f_VX : (⟨Spec (CommRingCat.of K),
          (VX.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj_VX.fiber⟩ :
          VX.X.toSchPseudofunctor.CoGrothendieck) ⟶ uObj_VX := ⟨f, 𝟙 _⟩
      obtain ⟨e, -, hecomp⟩ := StackBigFlatSite.factor_over VX.X.toSchPseudofunctor VX.X.isGroupoid
        f_VX ((Pseudofunctor.CoGrothendieck.map j_A).map f_VA) (𝟙 _) (Category.id_comp f)
      apply hnz_VX K f
      have h1 : LN.carrier.val.presheaf.map f_VX.op sU =
          LN.carrier.val.presheaf.map (e ≫ (Pseudofunctor.CoGrothendieck.map j_A).map f_VA).op sU :=
        congrArg (fun q => LN.carrier.val.presheaf.map q.op sU) hecomp.symm
      have h2 : LN.carrier.val.presheaf.map (e ≫ (Pseudofunctor.CoGrothendieck.map j_A).map f_VA).op sU =
          LN.carrier.val.presheaf.map e.op
            (LN.carrier.val.presheaf.map ((Pseudofunctor.CoGrothendieck.map j_A).map f_VA).op sU) :=
        ConcreteCategory.congr_hom
          ((LN.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp
            ((Pseudofunctor.CoGrothendieck.map j_A).map f_VA).op e.op) sU
      have h3 : LN.carrier.val.presheaf.map e.op
            (LN.carrier.val.presheaf.map ((Pseudofunctor.CoGrothendieck.map j_A).map f_VA).op sU) = 0 :=
        (congrArg (LN.carrier.val.presheaf.map e.op) hzero).trans
          (map_zero (LN.carrier.val.presheaf.map e.op).hom)
      exact h1.trans (h2.trans h3))

/-- Every rank-one Cartesian finite locally free module `L` on an integral closed substack `V` of
a separated finite-type DM stack `Y` has a positive tensor power `L^{⊗N}` (`1 ≤ N`) that is
trivial on the big fppf site of the open complement of a proper closed substack `T_A ⊂ V`. -/
theorem exists_denseOpen_tensorPower_iso_unit {B : Scheme.{u}} (Y : StackOver B)
    (V : IntegralClosedSubstack Y)
    (L : StackFiniteLocallyFreeModule V.W.toStack)
    (hL : ∀ (x : V.W.toStack.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1) :
    ∃ (N : ℕ) (_ : 1 ≤ N)
      (A : Set (dmFiniteTypeProperStacks.points V.W.toStack))
      (_ : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A)
      (_ : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A)
      (T_A : ClosedSubstack V.W.toStack),
      (∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        T_A.objects.prop ⟨op a.S⟩ a.x ↔
          (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ A) ∧
      Nonempty ((stackFiniteLocallyFree_pullback
          (T_A.openComplement (V.W.toStackOver Y)).2.left
          (stackFiniteLocallyFree_natPow L N)).carrier ≅
        (stackFiniteLocallyFree_unit (T_A.openComplement (V.W.toStackOver Y)).1.X).carrier) :=
  exists_denseOpen_of_toEtale_natPow_iso Y V L hL
    (stackFiniteLocallyFree_natPow L)
    (stackFiniteLocallyFree_natPow_rank L hL)
    (stackFiniteLocallyFree_toEtale_natPow_iso (wholeIntegralClosedSubstack Y V).isDeligneMumford L)

end HodgeAtoms.Stack
