module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.exists_postcomp_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.equiv_integral_substacks_and_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_relative_dm
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_integral_nbhd
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairNativeComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.spaceRep_etalePres_mod
import HodgeAtoms.Nodes.«def».stack_layer.normFieldPullback_proj

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open _root_.HodgeAtoms.Stack.IntegralSubstack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

private lemma transfer_rep_prop {A₁ A₂ : StackInGroupoids.{u}}
    (eA : StackInGroupoids.Hom A₁ A₂) (eA' : StackInGroupoids.Hom A₂ A₁)
    (hAA' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (eA.vcomp eA') (Pseudofunctor.StrongTrans.id _)))
    (hA'A : Nonempty (Pseudofunctor.StrongTrans.Modification
      (eA'.vcomp eA) (Pseudofunctor.StrongTrans.id _)))
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) A₁)
    {P : BaseHomProperty.{u}} (hp : IsRepresentableWith P p) :
    IsRepresentableWith P (p.vcomp eA) := by
  obtain ⟨ηAA'⟩ := hAA'
  obtain ⟨ηA'A⟩ := hA'A
  refine ⟨hp.1, A₂.isGroupoid, ?_⟩
  intro T t
  obtain ⟨R₁, hR₁⟩ := hp.2.2 T (t.vcomp eA')
  obtain ⟨R₂, hS, hB⟩ := exists_postcompSpaceRep p eA eA' ηAA' ηA'A t R₁
  refine ⟨R₂, ?_⟩
  cases R₂ with | mk sp isSp eqv isEq nat =>
  dsimp only at hS hB
  subst hS
  rw [eq_of_heq hB]
  exact hR₁

private lemma coarseModuliSpace_of_equiv {B : Scheme.{u}}
    (F₁ F₂ : StackOver B)
    (hDM₁ : IsDeligneMumford F₁.X) (hSep₁ : dmFiniteTypeProperStacks.IsSeparatedStack F₁)
    (hFT₁ : dmFiniteTypeProperStacks.IsFiniteTypeStack F₁)
    (hDM₂ : IsDeligneMumford F₂.X) (hSep₂ : dmFiniteTypeProperStacks.IsSeparatedStack F₂)
    (hFT₂ : dmFiniteTypeProperStacks.IsFiniteTypeStack F₂)
    (e : StackInGroupoids.Hom F₁.X F₂.X) (e' : StackInGroupoids.Hom F₂.X F₁.X)
    (hee' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (e.vcomp e') (Pseudofunctor.StrongTrans.id _)))
    (he'e : Nonempty (Pseudofunctor.StrongTrans.Modification
      (e'.vcomp e) (Pseudofunctor.StrongTrans.id _)))
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom F₂.X (ofAlgSpace M))
    (hC : coarseModuliSpaceDMStack F₂ hDM₂ hSep₂ hFT₂ M π) :
    coarseModuliSpaceDMStack F₁ hDM₁ hSep₁ hFT₁ M (e.vcomp π) := by
  constructor
  · intro A g
    obtain ⟨f, hf, huniq⟩ := hC.1 A (e'.vcomp g)
    refine ⟨f, ?_, fun f' hf' => ?_⟩
    · have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft e ⟨Γ⟩).as) hf)
      have h2 := (hee'.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ g).as)
      exact nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator e π _).hom.as⟩)
        (nonempty_modification_trans h1 (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator e e' g).inv.as⟩) (nonempty_modification_trans h2 (⟨(Pseudofunctor.StrongTrans.leftUnitor g).hom.as⟩))))
    · apply huniq f'
      have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft e' ⟨Γ⟩).as) hf')
      have h2 := ((nonempty_modification_symm_stack he'e).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ (π.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))).as)
      exact nonempty_modification_trans (nonempty_modification_symm_stack (G := ofAlgSpace A)
          (⟨(Pseudofunctor.StrongTrans.leftUnitor (π.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))).hom.as⟩))
        (nonempty_modification_trans h2 (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator e' e _).hom.as⟩)
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft e' ((Pseudofunctor.StrongTrans.associator e π _).inv)).as⟩) h1)))
  · refine IsGeometricPointBijection.of_obj (fun L _ _ m => ?_) (fun L _ _ x₁ x₂ hEq => ?_)
    · obtain ⟨y, hy⟩ := hC.2.exists_obj L m
      let x : F₁.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩ :=
        (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj y
      obtain ⟨Γ⟩ := he'e
      have _ : IsGroupoid (F₂.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
        F₂.X.isGroupoid (Spec (.of L))
      let hIso : (e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x ≅ y :=
        @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app y) (IsGroupoid.all_isIso _)
      refine ⟨x, ?_⟩
      exact (hom_eq M.obj ((π.app ⟨op (Spec (.of L))⟩).toFunctor.map hIso.hom)).trans hy
    · obtain ⟨i⟩ := hC.2.nonempty_iso_obj L hEq
      obtain ⟨Γ⟩ := hee'
      have _ : IsGroupoid (F₁.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
        F₁.X.isGroupoid (Spec (.of L))
      let a₁ : (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj
          ((e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₁) ≅ x₁ :=
        @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₁) (IsGroupoid.all_isIso _)
      let a₂ : (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj
          ((e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₂) ≅ x₂ :=
        @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₂) (IsGroupoid.all_isIso _)
      exact ⟨a₁.symm ≪≫ (e'.app ⟨op (Spec (.of L))⟩).toFunctor.mapIso i ≪≫ a₂⟩

private lemma liftOver_naturality_hom_app {B : Scheme.{u}} {S₁ S₂ : StackOver B}
    (D₁ : ClosedSubstack S₁.X) (D₂ : ClosedSubstack S₂.X) (F : StackOver.Hom S₁ S₂)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : D₁.toStack.toSchPseudofunctor.obj T),
      D₂.objects.prop T (((Pseudofunctor.StrongTrans.vcomp (D₁.inclusionOver S₁).left F.left).app
        T).toFunctor.obj w))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : a ⟶ b) (x : D₁.toStack.toSchPseudofunctor.obj a) :
    (((ClosedSubstack.liftOver D₁ D₂ F h).left.naturality u).hom.toNatTrans.app x).hom =
      (F.left.naturality u).hom.toNatTrans.app x.obj := by
  change (((ClosedSubstack.inclusionOver S₁ D₁).left.vcomp F.left).naturality u).hom.toNatTrans.app x = _
  erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  have hinc : ((ClosedSubstack.inclusionOver S₁ D₁).left.naturality u).hom.toNatTrans.app x = 𝟙 _ := rfl
  erw [hinc, (F.left.app b).toFunctor.map_id, Category.id_comp]
  rfl

private lemma restrictToSubstack_comp_incl {B : Scheme.{u}}
    {S₁ S₂ : StackOver B}
    (D₁ : ClosedSubstack S₁.X) (D₂ : ClosedSubstack S₂.X)
    (F : StackOver.Hom S₁ S₂)
    (hMem : ∀ T s, D₁.objects.prop T s → D₂.objects.prop T ((F.left.app T).toFunctor.obj s)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (((ClosedSubstack.liftOver D₁ D₂ F (fun T w => hMem T w.obj w.property)).left).vcomp (ClosedSubstack.inclusionOver S₂ D₂).left)
      ((ClosedSubstack.inclusionOver S₁ D₁).left.vcomp F.left)) :=
  ⟨{ app := fun T => ({ app := fun x => 𝟙 ((F.left.app T).toFunctor.obj x.obj)
                        naturality := fun {x y} k => by erw [Category.id_comp, Category.comp_id]; rfl } :
        ((((ClosedSubstack.liftOver D₁ D₂ F (fun T w => hMem T w.obj w.property)).left).vcomp (ClosedSubstack.inclusionOver S₂ D₂).left).app T).toFunctor ⟶
          (((ClosedSubstack.inclusionOver S₁ D₁).left.vcomp F.left).app T).toFunctor).toCatHom₂
     naturality := fun {a b} u => by
       ext x
       change 𝟙 _ ≫ (((ClosedSubstack.inclusionOver S₁ D₁).left.vcomp F.left).naturality u).hom.toNatTrans.app x =
         ((((ClosedSubstack.liftOver D₁ D₂ F (fun T w => hMem T w.obj w.property)).left).vcomp (ClosedSubstack.inclusionOver S₂ D₂).left).naturality u).hom.toNatTrans.app x ≫
           (S₂.X.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
       erw [Category.id_comp, (S₂.X.toSchPseudofunctor.map u).toFunctor.map_id, Category.comp_id,
         Pseudofunctor.StrongTrans.comp_naturality_hom_app,
         Pseudofunctor.StrongTrans.comp_naturality_hom_app]
       have h1 : ((ClosedSubstack.inclusionOver S₂ D₂).left.naturality u).hom.toNatTrans.app
           ((((ClosedSubstack.liftOver D₁ D₂ F (fun T w => hMem T w.obj w.property)).left).app a).toFunctor.obj x) = 𝟙 _ := rfl
       have h2 : ((ClosedSubstack.inclusionOver S₁ D₁).left.naturality u).hom.toNatTrans.app x = 𝟙 _ := rfl
       erw [h1, h2, (F.left.app b).toFunctor.map_id, Category.id_comp, Category.comp_id]
       exact (liftOver_naturality_hom_app D₁ D₂ F (fun T w => hMem T w.obj w.property) u x).symm }⟩


private theorem fieldIso_compat {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack X)
    (ν₁ ν₂ : normalizationDatum X W)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.2.1]
    (Φ : StackOver.Hom ν₁.source ν₂.source)
    (Ψ : StackOver.Hom ν₂.source ν₁.source)
    (_hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _)))
    (_hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp Φ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp ν₂.nu.left) ν₁.nu.left))
    (_hΨν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp ν₁.nu.left) ν₂.nu.left))
    (Φ_w : StackInGroupoids.Hom ν₁.sourceWhole.W.toStack ν₂.sourceWhole.W.toStack)
    (Ψ_w : StackInGroupoids.Hom ν₂.sourceWhole.W.toStack ν₁.sourceWhole.W.toStack)
    (hΦw_incl : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ_w.vcomp (ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left)
      ((ClosedSubstack.inclusionOver ν₁.source ν₁.sourceWhole.W).left.vcomp Φ.left)))
    (hΦΨw : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ_w.vcomp Ψ_w) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦw : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ_w.vcomp Φ_w) (Pseudofunctor.StrongTrans.id _)))
    (eM : (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).1.left ≅
      (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).1.left)
    (C : Scheme.{u})
    (pC₁ : C ⟶ (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.2.1)
    (pC₂ : C ⟶ (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.2.1)
    (φ : substackFunctionField ν₁.source ν₁.sourceWhole ≃+*
      substackFunctionField ν₂.source ν₂.sourceWhole)
    (hModM : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom eM.hom.hom))
      (Φ_w.vcomp (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.1.left)))
    (hCommM : yoneda.map pC₂ ≫ (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.2.2.1 =
      yoneda.map pC₁ ≫ (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.2.2.1 ≫ eM.hom.hom)
    (hpC₁_open : IsOpenImmersion pC₁) (_hpC₂_open : IsOpenImmersion pC₂)
    (hpC₁_dense : DenseRange pC₁) (hpC₂_dense : DenseRange pC₂)
    (hφ_pull : ∀ [AlgebraicGeometry.IsIntegral C] [IsDominant pC₁] [IsDominant pC₂]
      (x : substackFunctionField ν₁.source ν₁.sourceWhole),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂) (φ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁) x) :
    ∀ x : substackFunctionField X W, φ (ν₁.fieldIso x) = ν₂.fieldIso x := by
  classical
  let AW := selectedCoarseDenseAffineOpen X W
  let AS₁ := selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole
  let AS₂ := selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole
  let _ : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let _ : Nonempty C := hpC₁_dense.nonempty
  let _ : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion pC₁
  let _ : IsDominant pC₁ := ⟨hpC₁_dense⟩
  let _ : IsDominant pC₂ := ⟨hpC₂_dense⟩
  have hfp₁ := ν₁.fieldIso_pullback
  have hfp₂ := ν₂.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hfp₁ hfp₂
  obtain ⟨_, _, _, _, hfp₁⟩ := hfp₁
  obtain ⟨_, _, _, _, hfp₂⟩ := hfp₂
  obtain ⟨U₁, T₁, a₁, i₁, g₁, hT₁, hi₁, hg₁, tProd₁, _, _, tOpen₁, tS₁, _, hEt_tS₁,
    hm₁_open, hm₁_S, hm₁_W, hm₁_AS, hfield₁⟩ := hfp₁
  obtain ⟨U₂, T₂, a₂, i₂, g₂, hT₂, hi₂, hg₂, tProd₂, _, _, tOpen₂, tS₂, _, hEt_tS₂,
    hm₂_open, hm₂_S, hm₂_W, hm₂_AS, hfield₂⟩ := hfp₂
  -- Pull back `tS₂ : h_{T₂} ⟶ S₂'` along `tS₁ ≫ Φ_w : h_{T₁} ⟶ S₂'`
  let tS₁_Φ : StackInGroupoids.Hom (schemeStack T₁) ν₂.sourceWhole.W.toStack := tS₁.vcomp Φ_w
  have hEt_tS₁_Φ : IsRepresentableWith (HoldsViaSome @Etale) tS₁_Φ :=
    transfer_rep_prop Φ_w Ψ_w hΦΨw hΨΦw tS₁ hEt_tS₁
  obtain ⟨R, π, hπ_et⟩ := hEt_tS₂.2.2 T₁ tS₁_Φ
  let Z : Scheme.{u} := π.U
  let z₁ : Z ⟶ T₁ := yoneda.preimage (π.a ≫ R.toBase)
  have hz₁_et : Etale z₁ := hπ_et
  let z₂ : Z ⟶ T₂ := yoneda.preimage (π.a ≫ R.toSource)
  -- `Z` is nonempty because `tS₁_Φ` and `tS₂` have nonempty open images in irreducible `|S₂'|`
  have hZne : Nonempty Z := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ν₂.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology ν₂.sourceWhole.W.toStack
    have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points ν₂.sourceWhole.W.toStack) :=
      ν₂.sourceWhole.irreducible
    have representableFlatLfp {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
        (t : StackInGroupoids.Hom (schemeStack T) Y)
        (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
        IsRepresentableWith
          (HoldsViaSome (fun {V W : Scheme.{u}} (f : V ⟶ W) =>
            Flat f ∧ LocallyOfFinitePresentation f)) t := by
      rcases ht with ⟨hSource, hTarget, hRepresentations⟩
      refine ⟨hSource, hTarget, ?_⟩
      intro S p
      obtain ⟨R, hEtale⟩ := hRepresentations S p
      obtain ⟨π, hπ⟩ := hEtale
      refine ⟨R, ⟨π, ?_⟩⟩
      exact ⟨(Etale.iff_flat_and_formallyUnramified.mp hπ).1,
        (Etale.iff_flat_and_formallyUnramified.mp hπ).2.2⟩
    have hOpen₁ : IsOpen (Set.range (StackPoints.ofScheme tS₁_Φ)) := by
      rw [← Set.image_univ]
      exact etaleAtlas_isOpenMap tS₁_Φ (representableFlatLfp tS₁_Φ hEt_tS₁_Φ)
        Set.univ isOpen_univ
    have hOpen₂ : IsOpen (Set.range (StackPoints.ofScheme tS₂)) := by
      rw [← Set.image_univ]
      exact etaleAtlas_isOpenMap tS₂ (representableFlatLfp tS₂ hEt_tS₂)
        Set.univ isOpen_univ
    have _ : AlgebraicGeometry.IsIntegral T₁ := hT₁
    have _ : AlgebraicGeometry.IsIntegral T₂ := hT₂
    obtain ⟨t₁⟩ : Nonempty T₁ := inferInstance
    obtain ⟨t₂⟩ : Nonempty T₂ := inferInstance
    have hne₁ : (Set.univ ∩ Set.range (StackPoints.ofScheme tS₁_Φ)).Nonempty :=
      ⟨StackPoints.ofScheme tS₁_Φ t₁, trivial, t₁, rfl⟩
    have hne₂ : (Set.univ ∩ Set.range (StackPoints.ofScheme tS₂)).Nonempty :=
      ⟨StackPoints.ofScheme tS₂ t₂, trivial, t₂, rfl⟩
    obtain ⟨_, -, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ :=
      @PreirreducibleSpace.isPreirreducible_univ _
        (dmFiniteTypeProperStacks.pointsTopology ν₂.sourceWhole.W.toStack)
        ν₂.sourceWhole.irreducible.toPreirreducibleSpace
        _ _ hOpen₁ hOpen₂ hne₁ hne₂
    have hptEq : StackPoints.ofScheme tS₂ y₂ = StackPoints.ofScheme tS₁_Φ y₁ :=
      hy₂.trans hy₁.symm
    obtain ⟨S, hS, k₂, k₁, ⟨hiso⟩⟩ := stackPoints_exact.mp hptEq
    let u₁ : S ⟶ T₁ := k₁ ≫ T₁.fromSpecResidueField y₁
    let u₂ : S ⟶ T₂ := k₂ ≫ T₂.fromSpecResidueField y₂
    have hnat : ∀ {A : Scheme.{u}} {G : StackInGroupoids.{u}}
        (f : StackInGroupoids.Hom (schemeStack A) G) {B : Scheme.{u}} (m : B ⟶ A),
        (f.app ⟨op B⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (B ⟶ A)) from ⟨⟨m⟩⟩) ≅
          (G.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj
            ((f.app ⟨op A⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩)) := by
      intro A G f B m
      let x₀ : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩ := ⟨⟨m⟩⟩
      let x₁ : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩ :=
        ((schemeStack A).toSchPseudofunctor.map m.op.toLoc).toFunctor.obj
          (show (schemeStack A).toSchPseudofunctor.obj ⟨op A⟩ from ⟨⟨𝟙 A⟩⟩)
      have hm : pt (yoneda.obj A) x₀ = pt (yoneda.obj A) x₁ := (Category.comp_id m).symm
      exact (f.app ⟨op B⟩).toFunctor.mapIso
        ⟨homOfEq (yoneda.obj A) hm, homOfEq (yoneda.obj A) hm.symm,
          Discrete.hom_eq, Discrete.hom_eq⟩ ≪≫
        (Cat.Hom.toNatIso (f.naturality m.op.toLoc)).app
          (show (schemeStack A).toSchPseudofunctor.obj ⟨op A⟩ from ⟨⟨𝟙 A⟩⟩)
    let G := ν₂.sourceWhole.W.toStack.toSchPseudofunctor
    let cS : CategoricalPullback (tS₂.app ⟨op S⟩).toFunctor (tS₁_Φ.app ⟨op S⟩).toFunctor :=
      ⟨⟨⟨u₂⟩⟩, ⟨⟨u₁⟩⟩,
        hnat tS₂ u₂ ≪≫
        (Cat.Hom.toNatIso (G.mapComp (T₂.fromSpecResidueField y₂).op.toLoc k₂.op.toLoc)).app _ ≪≫
        hiso ≪≫
        ((Cat.Hom.toNatIso (G.mapComp (T₁.fromSpecResidueField y₁).op.toLoc k₁.op.toLoc)).app _).symm ≪≫
        (hnat tS₁_Φ u₁).symm⟩
    let τ : yoneda.obj S ⟶ R.space := yonedaEquiv.symm (R.pointOf cS)
    have hSurjS : Surjective (π.isEtaleAtlas.relativelyRepresentable.snd τ) :=
      π.isEtaleAtlas.surjective_snd τ
    obtain ⟨s0⟩ : Nonempty S := (isSpecOfField_subsingleton hS).2
    obtain ⟨w, _⟩ := hSurjS.surj s0
    exact ⟨π.isEtaleAtlas.relativelyRepresentable.fst' τ w⟩
  obtain ⟨z₀⟩ := hZne
  -- Build the étale chart `h_Z ⟶ ν₁.source.X` to get an integral affine open `Ω ⊆ Z` around `z₀`
  let mz₁ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₁) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₁)
  have hmz₁_et : IsRepresentableWith (HoldsViaSome @Etale) mz₁ := by
    refine ⟨fun T => isGroupoid (yoneda.obj Z) T, fun T => isGroupoid (yoneda.obj T₁) T, ?_⟩
    intro T t
    let t_sch : T ⟶ T₁ := yoneda.preimage (homOfStrongTrans (C := Scheme.{u}) t)
    have hpb : IsPullback (yoneda.map (pullback.fst z₁ t_sch))
        (yoneda.map (pullback.snd z₁ t_sch))
        (homOfStrongTrans (C := Scheme.{u}) mz₁) (homOfStrongTrans (C := Scheme.{u}) t) := by
      have hm : homOfStrongTrans (C := Scheme.{u}) mz₁ = yoneda.map z₁ := rfl
      have ht : homOfStrongTrans (C := Scheme.{u}) t = yoneda.map t_sch :=
        (yoneda.map_preimage _).symm
      rw [hm, ht]
      exact (IsPullback.of_hasPullback z₁ t_sch).map yoneda
    obtain ⟨Rp, e, hRp⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj Z) (Y := AlgSpace.ofScheme.obj T₁) (m := mz₁) (t := t)
      (IsAlgebraicSpace.yoneda_obj (pullback z₁ t_sch)) hpb
    let Rp' : SpaceRep mz₁ t := Rp
    have e' : Rp'.space = yoneda.obj (pullback z₁ t_sch) := e
    have hRp' : Rp'.toBase = eqToHom e' ≫ yoneda.map (pullback.snd z₁ t_sch) := hRp
    let πp : EtalePresentation Rp'.space :=
      ⟨pullback z₁ t_sch, eqToHom e'.symm, EtaleAtlas.of_isIso (eqToHom e'.symm)⟩
    refine ⟨Rp', πp, ?_⟩
    have hcomp : yoneda.preimage (πp.a ≫ Rp'.toBase) = pullback.snd z₁ t_sch := by
      simp [πp, hRp']
    change Etale (yoneda.preimage (πp.a ≫ Rp'.toBase))
    rw [hcomp]
    exact MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback z₁ t_sch) hz₁_et
  let incl₁ : StackInGroupoids.Hom ν₁.sourceWhole.W.toStack ν₁.source.X :=
    (ClosedSubstack.inclusionOver ν₁.source ν₁.sourceWhole.W).left
  let lift₁ : StackInGroupoids.Hom ν₁.source.X ν₁.sourceWhole.W.toStack :=
    { app := fun T =>
        ({ obj := fun s => ⟨s, by rw [ν₁.source_is_whole]; trivial⟩
           map := fun m => ⟨m⟩
           map_id := fun _ => by apply InducedCategory.hom_ext; rfl
           map_comp := fun _ _ => by apply InducedCategory.hom_ext; rfl } :
          ν₁.source.X.toSchPseudofunctor.obj T ⥤ ν₁.sourceWhole.W.toStack.toSchPseudofunctor.obj T).toCatHom
      naturality := fun {a b} u => Cat.Hom.isoMk (NatIso.ofComponents
        (fun s => Iso.refl _)
        (fun {x y} m => by apply InducedCategory.hom_ext; erw [Category.comp_id, Category.id_comp]; rfl))
      naturality_naturality := fun {a b} {u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        ext x; apply InducedCategory.hom_ext; simp
      naturality_id := fun a => by
        ext x; apply InducedCategory.hom_ext
        change 𝟙 _ ≫ (ν₁.source.X.toSchPseudofunctor.mapId a).hom.toNatTrans.app x =
          (ν₁.source.X.toSchPseudofunctor.mapId a).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, Category.comp_id]
      naturality_comp := fun {a b c} u v => by
        ext x; apply InducedCategory.hom_ext
        change 𝟙 _ ≫ (ν₁.source.X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app x =
          (ν₁.source.X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app x ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
              (ν₁.source.X.toSchPseudofunctor.map v).toFunctor.map (𝟙 _) ≫ 𝟙 _
        rw [(ν₁.source.X.toSchPseudofunctor.map v).toFunctor.map_id]
        simp only [Category.id_comp, Category.comp_id]
        exact (Category.comp_id _).symm }
  have hIncl₁_eqv : IsRepresentableWith (HoldsViaSome @Etale) (tS₁.vcomp incl₁) :=
    transfer_rep_prop incl₁ lift₁
      ⟨{ app := fun T =>
           ({ app := fun x => ⟨𝟙 x.obj⟩
              naturality := fun {x y} m => by apply InducedCategory.hom_ext; erw [Category.comp_id, Category.id_comp]; rfl } :
             ((incl₁.vcomp lift₁).app T).toFunctor ⟶
               ((Pseudofunctor.StrongTrans.id ν₁.sourceWhole.W.toStack.toSchPseudofunctor).app T).toFunctor).toCatHom₂
         naturality := fun {a b} u => by
           ext x; apply InducedCategory.hom_ext
           have hcp : ((incl₁.vcomp lift₁).naturality u).hom.toNatTrans.app x =
               (lift₁.app b).toFunctor.map ((incl₁.naturality u).hom.toNatTrans.app x) ≫
                 (lift₁.naturality u).hom.toNatTrans.app ((incl₁.app a).toFunctor.obj x) :=
             Pseudofunctor.StrongTrans.comp_naturality_hom_app incl₁ lift₁ u x
           have h1 : (lift₁.naturality u).hom.toNatTrans.app ((incl₁.app a).toFunctor.obj x) = 𝟙 _ := rfl
           have h2 : (incl₁.naturality u).hom.toNatTrans.app x = 𝟙 _ := rfl
           have hcp' : (((incl₁.vcomp lift₁).naturality u).hom.toNatTrans.app x).hom = 𝟙 _ := by
             have := congrArg (fun k => k.hom) hcp
             rw [h1, h2] at this
             exact this.trans (Category.comp_id _)
           have hid : (((Pseudofunctor.StrongTrans.id ν₁.sourceWhole.W.toStack.toSchPseudofunctor).naturality u).hom.toNatTrans.app x).hom = 𝟙 _ := by
             have : ((Pseudofunctor.StrongTrans.id ν₁.sourceWhole.W.toStack.toSchPseudofunctor).naturality u).hom.toNatTrans.app x = 𝟙 _ := by
               simp [Pseudofunctor.StrongTrans.id]
             exact congrArg (fun k => k.hom) this
           change 𝟙 _ ≫ (((Pseudofunctor.StrongTrans.id ν₁.sourceWhole.W.toStack.toSchPseudofunctor).naturality u).hom.toNatTrans.app x).hom =
             (((incl₁.vcomp lift₁).naturality u).hom.toNatTrans.app x).hom ≫
               (ν₁.source.X.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
           rw [hid, hcp', (ν₁.source.X.toSchPseudofunctor.map u).toFunctor.map_id]; rfl }⟩
      ⟨{ app := fun T =>
           ({ app := fun s => 𝟙 s
              naturality := fun {x y} m => by erw [Category.comp_id, Category.id_comp]; rfl } :
             ((lift₁.vcomp incl₁).app T).toFunctor ⟶
               ((Pseudofunctor.StrongTrans.id ν₁.source.X.toSchPseudofunctor).app T).toFunctor).toCatHom₂
         naturality := fun {a b} u => by
           ext s
           have hcp : ((lift₁.vcomp incl₁).naturality u).hom.toNatTrans.app s =
               (incl₁.app b).toFunctor.map ((lift₁.naturality u).hom.toNatTrans.app s) ≫
                 (incl₁.naturality u).hom.toNatTrans.app ((lift₁.app a).toFunctor.obj s) :=
             Pseudofunctor.StrongTrans.comp_naturality_hom_app lift₁ incl₁ u s
           have h1 : (incl₁.naturality u).hom.toNatTrans.app ((lift₁.app a).toFunctor.obj s) = 𝟙 _ := rfl
           have h2 : (lift₁.naturality u).hom.toNatTrans.app s = 𝟙 _ := rfl
           have hcp' : ((lift₁.vcomp incl₁).naturality u).hom.toNatTrans.app s = 𝟙 _ := by
             rw [h1, h2] at hcp
             exact hcp.trans (Category.comp_id _)
           have hid : ((Pseudofunctor.StrongTrans.id ν₁.source.X.toSchPseudofunctor).naturality u).hom.toNatTrans.app s = 𝟙 _ := by
             simp [Pseudofunctor.StrongTrans.id]
           change 𝟙 _ ≫ ((Pseudofunctor.StrongTrans.id ν₁.source.X.toSchPseudofunctor).naturality u).hom.toNatTrans.app s =
             ((lift₁.vcomp incl₁).naturality u).hom.toNatTrans.app s ≫
               (ν₁.source.X.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
           rw [hid, hcp', (ν₁.source.X.toSchPseudofunctor.map u).toFunctor.map_id]; rfl }⟩ tS₁ hEt_tS₁
  let pZ : StackInGroupoids.Hom (schemeStack Z) ν₁.source.X := mz₁.vcomp (tS₁.vcomp incl₁)
  have hpZ_et : IsRepresentableWith (HoldsViaSome @Etale) pZ :=
    compositionRepresentableEtale mz₁ (tS₁.vcomp incl₁) hmz₁_et hIncl₁_eqv
  obtain ⟨Ω, _, hΩint, hz₀Ω⟩ := chartRegularRep_integralNbhd X W ν₁ Z pZ hpZ_et z₀
  let _ : AlgebraicGeometry.IsIntegral Ω.toScheme := hΩint
  -- `q₁ := Ω.ι ≫ z₁` and `q₂ := Ω.ι ≫ z₂` are dominant!
  let q₁ : Ω.toScheme ⟶ T₁ := Ω.ι ≫ z₁
  let q₂ : Ω.toScheme ⟶ T₂ := Ω.ι ≫ z₂
  have hq₁_dom : IsDominant q₁ := by
    have _ : Etale q₁ := inferInstance
    refine ⟨?_⟩
    have hopen : IsOpen (Set.range q₁) := by
      rw [← Set.image_univ]; exact q₁.isOpenMap Set.univ isOpen_univ
    have hne : (Set.range q₁).Nonempty := ⟨q₁ ⟨z₀, hz₀Ω⟩, ⟨z₀, hz₀Ω⟩, rfl⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyR⟩ := PreirreducibleSpace.isPreirreducible_univ A (Set.range q₁)
      hA hopen (by simpa using hAne) (by simpa using hne)
    exact ⟨y, hyA, hyR⟩
  -- `z₂` is also open (hence `q₂` is dominant) via `R.firstProjection_isRepresentableWith`
  have hq₂_dom : IsDominant q₂ := by
    let mz₂ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₂) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₂)
    have hfst_et : IsRepresentableWith (HoldsViaSome @Etale)
        (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tS₂ tS₁_Φ)) :=
      R.firstProjection_isRepresentableWith (schemeStack T₂).isGroupoid hEt_tS₁_Φ
    let mπ : StackInGroupoids.Hom (schemeStack Z) (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩) :=
      HodgeAtoms.Stack.ofPresheafHom π.a
    have hmπ_et : IsRepresentableWith (HoldsViaSome @Etale) mπ := by
      refine ⟨fun T => isGroupoid (yoneda.obj Z) T, fun T => isGroupoid R.space T, ?_⟩
      intro T t
      let g : yoneda.obj T ⟶ R.space := homOfStrongTrans (C := Scheme.{u}) t
      obtain ⟨W', w', fst', hpb⟩ := π.isEtaleAtlas.etale.1 g
      have hpb' : IsPullback fst' (yoneda.map w') (homOfStrongTrans mπ) g := hpb
      obtain ⟨Rp, e, hRp⟩ := exists_spaceRep_toBase_eq
        (X := AlgSpace.ofScheme.obj Z) (Y := ⟨R.space, R.isAlgebraicSpace⟩) (m := mπ) (t := t)
        (IsAlgebraicSpace.yoneda_obj W') hpb'
      let Rp' : SpaceRep mπ t := Rp
      have e' : Rp'.space = yoneda.obj W' := e
      have hRp' : Rp'.toBase = eqToHom e' ≫ yoneda.map w' := hRp
      let πp : EtalePresentation Rp'.space :=
        ⟨W', eqToHom e'.symm, EtaleAtlas.of_isIso (eqToHom e'.symm)⟩
      refine ⟨Rp', πp, ?_⟩
      have hcomp : yoneda.preimage (πp.a ≫ Rp'.toBase) = w' := by simp [πp, hRp']
      change Etale (yoneda.preimage (πp.a ≫ Rp'.toBase))
      rw [hcomp]
      exact π.isEtaleAtlas.etale.2 g fst' w' hpb
    have hmz₂_eq : mπ.vcomp (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tS₂ tS₁_Φ)) = mz₂ := by
      apply strongTrans_eq_of_pt
      intro T f
      let f' : T ⟶ Z := pt (yoneda.obj Z) f
      change (π.a ≫ R.toSource).app (op T) f' = (yoneda.map z₂).app (op T) f'
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (yoneda.map_preimage (π.a ≫ R.toSource)).symm (op T)) f'
    have hmz₂_et : IsRepresentableWith (HoldsViaSome @Etale) mz₂ := by
      rw [← hmz₂_eq]
      exact compositionRepresentableEtale mπ _ hmπ_et hfst_et
    obtain ⟨Rz, πz, hπz_et⟩ := hmz₂_et.2.2 T₂ (Pseudofunctor.StrongTrans.id _)
    have hpb_id : IsPullback (𝟙 (yoneda.obj Z)) (yoneda.map z₂)
        (homOfStrongTrans mz₂) (homOfStrongTrans (Pseudofunctor.StrongTrans.id _)) :=
      IsPullback.of_id_fst
    obtain ⟨Rz0, e0, hRz0⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj Z) (Y := AlgSpace.ofScheme.obj T₂) (m := mz₂)
      (t := Pseudofunctor.StrongTrans.id _) (IsAlgebraicSpace.yoneda_obj Z) hpb_id
    let Rz0' : SpaceRep mz₂ (Pseudofunctor.StrongTrans.id _) := Rz0
    obtain ⟨isoR, hisoR⟩ := space_representation_iso_over_base Rz Rz0'
    let fZ : πz.U ⟶ Z := yoneda.preimage (πz.a ≫ isoR.hom ≫ eqToHom e0)
    have hfZ_surj : Surjective fZ := by
      let τ : yoneda.obj Z ⟶ Rz.space := eqToHom e0.symm ≫ isoR.inv
      let hr := πz.isEtaleAtlas.relativelyRepresentable
      have hSurj2 : Surjective (hr.snd τ) := πz.isEtaleAtlas.surjective_snd τ
      have hcomp : hr.fst' τ ≫ fZ = hr.snd τ := by
        apply yoneda.map_injective
        dsimp only [fZ]
        rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage,
          ← Category.assoc, hr.w τ]
        simp [τ]
      refine ⟨fun z => ?_⟩
      obtain ⟨w, hw⟩ := hSurj2.surj z
      exact ⟨hr.fst' τ w, by rw [← Scheme.Hom.comp_apply, hcomp, hw]⟩
    have hcomp_et : Etale (fZ ≫ z₂) := by
      have heq : fZ ≫ z₂ = yoneda.preimage (πz.a ≫ Rz.toBase) := by
        apply yoneda.map_injective
        rw [CategoryTheory.Functor.map_comp,
          yoneda.map_preimage (πz.a ≫ isoR.hom ≫ eqToHom e0),
          yoneda.map_preimage (πz.a ≫ Rz.toBase),
          Category.assoc, Category.assoc]
        have h1 : eqToHom e0 ≫ yoneda.map z₂ = Rz0'.toBase := hRz0.symm
        rw [h1, hisoR]
      rw [heq]; exact hπz_et
    refine ⟨?_⟩
    have _ : Etale (fZ ≫ z₂) := hcomp_et
    have hA_open : IsOpen ((fZ ≫ z₂) '' (fZ ⁻¹' (Ω : Set Z))) :=
      (fZ ≫ z₂).isOpenMap _ (Ω.isOpen.preimage fZ.continuous)
    obtain ⟨w₀, hw₀⟩ := hfZ_surj.surj z₀
    have hA_ne : ((fZ ≫ z₂) '' (fZ ⁻¹' (Ω : Set Z))).Nonempty :=
      ⟨(fZ ≫ z₂) w₀, w₀, by show fZ w₀ ∈ Ω; rw [hw₀]; exact hz₀Ω, rfl⟩
    have hA_sub : (fZ ≫ z₂) '' (fZ ⁻¹' (Ω : Set Z)) ⊆ Set.range q₂ := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨fZ w, hw⟩, rfl⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyImg⟩ := PreirreducibleSpace.isPreirreducible_univ A _
      hA hA_open (by simpa using hAne) (by simpa using hA_ne)
    exact ⟨y, hyA, hA_sub hyImg⟩
  -- Key compatibility on `Z`: `mz₂ ≫ tS₂ ≈ mz₁ ≫ tS₁ ≫ Φ_w`
  let mz₂ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₂) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₂)
  have hModZ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (mz₂.vcomp tS₂) (mz₁.vcomp tS₁_Φ)) :=
    spaceRep_etalePres_mod tS₂ tS₁_Φ R π.a
  -- Deduce `z₁ ≫ g₁ = z₂ ≫ g₂` on `Z` (hence `q₁ ≫ g₁ = q₂ ≫ g₂` on `Ω`)
  have hZ_g : z₁ ≫ g₁ = z₂ ≫ g₂ := by
    apply openImmersion_presheaf_cancel AW.2.2.2.2.2.2.2.2.2.1
    have hProj1 := normFieldPullback_proj X W ν₁ a₁ g₁ tProd₁ tOpen₁ tS₁ hm₁_open hm₁_S hm₁_W
    have hProj2 := normFieldPullback_proj X W ν₂ a₂ g₂ tProd₂ tOpen₂ tS₂ hm₂_open hm₂_S hm₂_W
    have hModEq : Nonempty (Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (z₁ ≫ g₁) ≫ AW.2.2.2.1))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (z₂ ≫ g₂) ≫ AW.2.2.2.1))) := by
      let i₁s := (ClosedSubstack.inclusionOver ν₁.source ν₁.sourceWhole.W).left
      let i₂s := (ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left
      have h0 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (z₁ ≫ g₁) ≫ AW.2.2.2.1))
          (mz₁.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₁ ≫ AW.2.2.2.1)))) :=
        nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)
      have hL : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mz₁.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₁ ≫ AW.2.2.2.1)))
          (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp (ν₁.nu.left.vcomp AW.2.1.left)))) :=
        (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as) (nonempty_modification_symm_stack hProj1))
      have hA1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mz₁.vcomp ((tS₁.vcomp i₁s).vcomp (ν₁.nu.left.vcomp AW.2.1.left)))
          ((mz₁.vcomp (tS₁.vcomp i₁s)).vcomp (ν₁.nu.left.vcomp AW.2.1.left))) :=
        (⟨(Pseudofunctor.StrongTrans.associator mz₁ (tS₁.vcomp i₁s) (ν₁.nu.left.vcomp AW.2.1.left)).inv.as⟩)
      have hMid1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((mz₁.vcomp (tS₁.vcomp i₁s)).vcomp (ν₁.nu.left.vcomp AW.2.1.left))
          ((mz₁.vcomp (tS₁.vcomp i₁s)).vcomp ((Φ.left.vcomp ν₂.nu.left).vcomp AW.2.1.left))) :=
        (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft (mz₁.vcomp (tS₁.vcomp i₁s)) ⟨Γ⟩).as) ((nonempty_modification_symm_stack hΦν).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ AW.2.1.left).as))
      have hBridge : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((mz₁.vcomp (tS₁.vcomp i₁s)).vcomp ((Φ.left.vcomp ν₂.nu.left).vcomp AW.2.1.left))
          ((mz₁.vcomp tS₁_Φ).vcomp (i₂s.vcomp (ν₂.nu.left.vcomp AW.2.1.left)))) := by
        let tail := ν₂.nu.left.vcomp AW.2.1.left
        exact nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₁ (tS₁.vcomp i₁s) _).hom.as⟩)
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁ ((Pseudofunctor.StrongTrans.associator tS₁ i₁s _).hom)).as⟩)
            (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁ (Pseudofunctor.StrongTrans.whiskerLeft tS₁ (Pseudofunctor.StrongTrans.whiskerLeft i₁s ((Pseudofunctor.StrongTrans.associator Φ.left ν₂.nu.left AW.2.1.left).hom)))).as⟩)
              (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁ (Pseudofunctor.StrongTrans.whiskerLeft tS₁ ((Pseudofunctor.StrongTrans.associator i₁s Φ.left tail).inv))).as⟩)
                (nonempty_modification_trans ((Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as) (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft tS₁ ⟨Γ⟩).as) ((nonempty_modification_symm_stack hΦw_incl).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ tail).as))))
                  (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁ (Pseudofunctor.StrongTrans.whiskerLeft tS₁ ((Pseudofunctor.StrongTrans.associator Φ_w i₂s tail).hom))).as⟩)
                    (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁ ((Pseudofunctor.StrongTrans.associator tS₁ Φ_w (i₂s.vcomp tail)).inv)).as⟩)
                      (⟨(Pseudofunctor.StrongTrans.associator mz₁ tS₁_Φ (i₂s.vcomp tail)).inv.as⟩)))))))
      have hMid2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((mz₁.vcomp tS₁_Φ).vcomp (i₂s.vcomp (ν₂.nu.left.vcomp AW.2.1.left)))
          ((mz₂.vcomp tS₂).vcomp (i₂s.vcomp (ν₂.nu.left.vcomp AW.2.1.left)))) :=
        ((nonempty_modification_symm_stack hModZ).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ (i₂s.vcomp (ν₂.nu.left.vcomp AW.2.1.left))).as)
      have hA2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((mz₂.vcomp tS₂).vcomp (i₂s.vcomp (ν₂.nu.left.vcomp AW.2.1.left)))
          (mz₂.vcomp ((tS₂.vcomp i₂s).vcomp (ν₂.nu.left.vcomp AW.2.1.left)))) :=
        nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₂ tS₂ (i₂s.vcomp (ν₂.nu.left.vcomp AW.2.1.left))).hom.as⟩)
          (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₂ ((Pseudofunctor.StrongTrans.associator tS₂ i₂s (ν₂.nu.left.vcomp AW.2.1.left)).inv)).as⟩)
      have hR : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mz₂.vcomp ((tS₂.vcomp i₂s).vcomp (ν₂.nu.left.vcomp AW.2.1.left)))
          (mz₂.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₂ ≫ AW.2.2.2.1)))) :=
        (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₂ ⟨Γ⟩).as) hProj2)
      have hEnd : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mz₂.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₂ ≫ AW.2.2.2.1)))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (z₂ ≫ g₂) ≫ AW.2.2.2.1))) :=
        nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)
      exact nonempty_modification_trans h0 (nonempty_modification_trans hL (nonempty_modification_trans hA1 (nonempty_modification_trans hMid1
        (nonempty_modification_trans hBridge (nonempty_modification_trans hMid2 (nonempty_modification_trans hA2 (nonempty_modification_trans hR hEnd)))))))
    have hEq := strongTrans_eq_of_modification_ofAlgSpace hModEq
    ext b f
    have hpt := congrArg (fun η => pt AW.1.left.obj ((η.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) hEq
    change (yoneda.map (z₁ ≫ g₁) ≫ AW.2.2.2.1).app b f =
      (yoneda.map (z₂ ≫ g₂) ≫ AW.2.2.2.1).app b f at hpt
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hpt
    exact hpt
  -- Deduce `yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom = yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1`
  have hZ_i : yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom =
      yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1 := by
    have hModEq : Nonempty (Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1))) := by
      let em := HodgeAtoms.Stack.ofPresheafHom eM.hom.hom
      have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₁ ⟨Γ⟩).as) ((nonempty_modification_symm_stack hm₁_AS).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ em).as))
      have h2 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft (mz₁.vcomp tS₁) ⟨Γ⟩).as) hModM)
      have h3 := ((nonempty_modification_symm_stack hModZ).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ AS₂.2.1.left).as)
      have h4 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mz₂ ⟨Γ⟩).as) hm₂_AS)
      exact nonempty_modification_trans (nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl))
        (nonempty_modification_trans h1
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft mz₁ ((Pseudofunctor.StrongTrans.associator tS₁ AS₁.2.1.left em).hom)).as⟩)
            (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₁ tS₁ (AS₁.2.1.left.vcomp em)).inv.as⟩)
              (nonempty_modification_trans h2
                (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator (mz₁.vcomp tS₁) Φ_w AS₂.2.1.left).inv.as⟩)
                  (nonempty_modification_trans ⟨(Pseudofunctor.StrongTrans.whiskerRight (Pseudofunctor.StrongTrans.associator mz₁ tS₁ Φ_w).hom AS₂.2.1.left).as⟩
                    (nonempty_modification_trans h3
                      (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mz₂ tS₂ AS₂.2.1.left).hom.as⟩)
                        (nonempty_modification_trans h4 (nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)))))))))))
    have hEq := strongTrans_eq_of_modification_ofAlgSpace hModEq
    ext b f
    have hpt := congrArg (fun η => pt AS₂.1.left.obj ((η.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) hEq
    change (yoneda.map (z₁ ≫ i₁) ≫ AS₁.2.2.2.1 ≫ eM.hom.hom).app b f =
      (yoneda.map (z₂ ≫ i₂) ≫ AS₂.2.2.2.1).app b f at hpt
    exact hpt
  -- Restrict `Ω` to the nonempty open `Ω' := (q₁ ≫ i₁) ⁻¹ᵁ pC₁.opensRange`
  have _ : IsDominant (q₁ ≫ i₁) := inferInstance
  let Ω' : Ω.toScheme.Opens := (q₁ ≫ i₁) ⁻¹ᵁ pC₁.opensRange
  have hΩ'ne : Nonempty Ω'.toScheme := by
    have hd : DenseRange (q₁ ≫ i₁) := IsDominant.denseRange
    obtain ⟨w, hw⟩ := hd.exists_mem_open pC₁.opensRange.isOpen
      (by obtain ⟨c⟩ := ‹Nonempty C›; exact ⟨pC₁ c, c, rfl⟩)
    exact ⟨⟨w, hw⟩⟩
  have _ : Nonempty Ω'.toScheme := hΩ'ne
  have _ : AlgebraicGeometry.IsIntegral Ω'.toScheme := isIntegral_of_isOpenImmersion Ω'.ι
  have _ : IsDominant Ω'.ι := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyΩ'⟩ := PreirreducibleSpace.isPreirreducible_univ A (Ω' : Set Ω.toScheme)
      hA Ω'.isOpen (by simpa using hAne) (by obtain ⟨x⟩ := hΩ'ne; exact ⟨x.1, trivial, x.2⟩)
    exact ⟨y, hyA, ⟨y, hyΩ'⟩, rfl⟩
  let r₁ : Ω'.toScheme ⟶ T₁ := Ω'.ι ≫ q₁
  let r₂ : Ω'.toScheme ⟶ T₂ := Ω'.ι ≫ q₂
  have _ : IsDominant r₁ := inferInstance
  have _ : IsDominant r₂ := inferInstance
  let qC : Ω'.toScheme ⟶ C := IsOpenImmersion.lift pC₁ (r₁ ≫ i₁) (by
    rintro _ ⟨x, rfl⟩; exact x.2)
  have hqC₁ : qC ≫ pC₁ = r₁ ≫ i₁ := IsOpenImmersion.lift_fac _ _ _
  have hqC_dom : IsDominant qC := by
    have _ : IsDominant (qC ≫ pC₁) := by rw [hqC₁]; infer_instance
    have hd : DenseRange (qC ≫ pC₁) := IsDominant.denseRange
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    have hImgOpen : IsOpen (pC₁ '' A) := pC₁.isOpenMap A hA
    obtain ⟨_, ⟨y, hyA, rfl⟩, ⟨w, hw⟩⟩ :=
      hd.inter_open_nonempty _ hImgOpen (hAne.image pC₁)
    have hqCw : qC w = y := pC₁.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, hw])
    exact ⟨y, hyA, w, hqCw⟩
  have hqC₂ : qC ≫ pC₂ = r₂ ≫ i₂ := by
    apply openImmersion_presheaf_cancel AS₂.2.2.2.2.2.2.2.2.2.1
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hCommM, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, hqC₁]
    have h1 : r₁ ≫ i₁ = (Ω'.ι ≫ Ω.ι) ≫ (z₁ ≫ i₁) := by simp [r₁, q₁, Category.assoc]
    have h2 : r₂ ≫ i₂ = (Ω'.ι ≫ Ω.ι) ≫ (z₂ ≫ i₂) := by simp [r₂, q₂, Category.assoc]
    rw [h1, h2, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, hZ_i]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have hr_g : r₁ ≫ g₁ = r₂ ≫ g₂ := by
    simp only [r₁, r₂, q₁, q₂, Category.assoc, hZ_g]
  have hff_congr : ∀ {U' V' : Scheme.{u}} [AlgebraicGeometry.IsIntegral U'] [AlgebraicGeometry.IsIntegral V']
      {f g : U' ⟶ V'} [IsDominant f] [IsDominant g], f = g →
      ∀ y : V'.functionField, (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) y = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) y := by
    intro U' V' _ _ f g _ _ hfg y
    subst hfg; rfl
  -- Chase `x : κ(W)` around `functionFieldMap` on `Ω'`!
  intro x
  have hinj : Function.Injective ((AlgebraicGeometry.Scheme.Hom.functionFieldMap qC).hom.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂).hom) :=
    RingHom.injective _
  apply hinj
  change (AlgebraicGeometry.Scheme.Hom.functionFieldMap qC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (φ (ν₁.fieldIso x))) =
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap qC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (ν₂.fieldIso x))
  rw [hφ_pull (ν₁.fieldIso x)]
  have hL : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁ (ν₁.fieldIso x)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x := by
    have h1 : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁ (ν₁.fieldIso x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₁)) (ν₁.fieldIso x) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp qC pC₁) (ν₁.fieldIso x)).symm
    have h2 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₁) (ν₁.fieldIso x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ i₁)) (ν₁.fieldIso x) :=
      hff_congr hqC₁ (ν₁.fieldIso x)
    have h3 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ i₁) (ν₁.fieldIso x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁) (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₁ (ν₁.fieldIso x)) :=
      ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₁ i₁) (ν₁.fieldIso x)
    have h4 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁ (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₁ (ν₁.fieldIso x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁) (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₁ x) :=
      congrArg (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁) (hfield₁ x)
    have h5 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₁ (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₁ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₁ ≫ g₁)) x :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₁ g₁) x).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hR : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (ν₂.fieldIso x)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) x := by
    have h1 : AlgebraicGeometry.Scheme.Hom.functionFieldMap qC (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (ν₂.fieldIso x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₂)) (ν₂.fieldIso x) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp qC pC₂) (ν₂.fieldIso x)).symm
    have h2 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (qC ≫ pC₂) (ν₂.fieldIso x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ i₂)) (ν₂.fieldIso x) :=
      hff_congr hqC₂ (ν₂.fieldIso x)
    have h3 : AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ i₂) (ν₂.fieldIso x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂) (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₂ (ν₂.fieldIso x)) :=
      ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₂ i₂) (ν₂.fieldIso x)
    have h4 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂ (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₂ (ν₂.fieldIso x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂) (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₂ x) :=
      congrArg (AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂) (hfield₂ x)
    have h5 : AlgebraicGeometry.Scheme.Hom.functionFieldMap r₂ (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₂ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (r₂ ≫ g₂)) x :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp r₂ g₂) x).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  exact hL.trans ((hff_congr hr_g x).trans hR.symm)

private theorem chartRationalPullback_compat {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack X)
    (ν₁ ν₂ : normalizationDatum X W)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.2.1]
    (Φ : StackOver.Hom ν₁.source ν₂.source)
    (Φ_w : StackInGroupoids.Hom ν₁.sourceWhole.W.toStack ν₂.sourceWhole.W.toStack)
    (hΦw_incl : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ_w.vcomp (ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left)
      ((ClosedSubstack.inclusionOver ν₁.source ν₁.sourceWhole.W).left.vcomp Φ.left)))
    (eM : (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).1.left ≅
      (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).1.left)
    (C : Scheme.{u})
    (pC₁ : C ⟶ (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.2.1)
    (pC₂ : C ⟶ (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.2.1)
    (φ : substackFunctionField ν₁.source ν₁.sourceWhole ≃+*
      substackFunctionField ν₂.source ν₂.sourceWhole)
    (hModM : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom eM.hom.hom))
      (Φ_w.vcomp (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.1.left)))
    (hCommM : yoneda.map pC₂ ≫ (selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole).2.2.2.1 =
      yoneda.map pC₁ ≫ (selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole).2.2.2.1 ≫ eM.hom.hom)
    (hpC₁_open : IsOpenImmersion pC₁) (_hpC₂_open : IsOpenImmersion pC₂)
    (hpC₁_dense : DenseRange pC₁) (hpC₂_dense : DenseRange pC₂)
    (hφ_pull : ∀ [AlgebraicGeometry.IsIntegral C] [IsDominant pC₁] [IsDominant pC₂]
      (x : substackFunctionField ν₁.source ν₁.sourceWhole),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂) (φ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁) x)
    (U : Scheme.{u})
    (p₁ : StackInGroupoids.Hom (schemeStack U) ν₁.source.X)
    (hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hSurj₁ : IsRepresentableWith (HoldsViaSome @Surjective) p₁)
    (hEt₂ : IsRepresentableWith (HoldsViaSome @Etale) (p₁.vcomp Φ.left))
    (hSurj₂ : IsRepresentableWith (HoldsViaSome @Surjective) (p₁.vcomp Φ.left))
    (u : U) :
    (chartRationalPullback X W ν₂ U (p₁.vcomp Φ.left) hEt₂ hSurj₂ u).comp φ.toRingHom =
      chartRationalPullback X W ν₁ U p₁ hEt₁ hSurj₁ u := by
  classical
  let AS₁ := selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole
  let AS₂ := selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole
  let _ : IsAffine AS₁.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν₁.source ν₁.sourceWhole).1
  let _ : Nonempty AS₁.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν₁.source ν₁.sourceWhole).2.1
  let _ : IsAffine AS₂.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν₂.source ν₂.sourceWhole).1
  let _ : Nonempty AS₂.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν₂.source ν₂.sourceWhole).2.1
  let _ : Nonempty C := hpC₁_dense.nonempty
  let _ : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion pC₁
  let _ : IsDominant pC₁ := ⟨hpC₁_dense⟩
  let _ : IsDominant pC₂ := ⟨hpC₂_dense⟩
  let A := U.presheaf.stalk u
  have _ : IsDomain A := (ν₁.normal U p₁ hEt₁ hSurj₁).isDomain_stalk u
  obtain ⟨ρ₁, pW₁, e₁, hDom₁, hLift₁, hCoarse₁, hρ₁⟩ :=
    chartRationalPullback_genericMap X W ν₁ U p₁ hEt₁ hSurj₁ u
  obtain ⟨ρ₂, pW₂, e₂, hDom₂, hLift₂, hCoarse₂, hρ₂⟩ :=
    chartRationalPullback_genericMap X W ν₂ U (p₁.vcomp Φ.left) hEt₂ hSurj₂ u
  have hEq₁ : ρ₁ = chartRationalPullback X W ν₁ U p₁ hEt₁ hSurj₁ u :=
    (chartRationalPullback_existsUnique X W ν₁ U p₁ hEt₁ hSurj₁ u).unique
      (chartRationalPullback_representedValue X W ν₁ U p₁ hEt₁ hSurj₁ u ρ₁ pW₁ e₁ hDom₁ hLift₁ hCoarse₁ hρ₁)
      (chartRationalPullback_existsUnique X W ν₁ U p₁ hEt₁ hSurj₁ u).choose_spec.1
  have hEq₂ : ρ₂ = chartRationalPullback X W ν₂ U (p₁.vcomp Φ.left) hEt₂ hSurj₂ u :=
    (chartRationalPullback_existsUnique X W ν₂ U (p₁.vcomp Φ.left) hEt₂ hSurj₂ u).unique
      (chartRationalPullback_representedValue X W ν₂ U (p₁.vcomp Φ.left) hEt₂ hSurj₂ u ρ₂ pW₂ e₂ hDom₂ hLift₂ hCoarse₂ hρ₂)
      (chartRationalPullback_existsUnique X W ν₂ U (p₁.vcomp Φ.left) hEt₂ hSurj₂ u).choose_spec.1
  rw [← hEq₁, ← hEq₂]
  have hpW_mod : Nonempty (Pseudofunctor.StrongTrans.Modification (pW₁.vcomp Φ_w) pW₂) := by
    have hInc : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((pW₁.vcomp Φ_w).vcomp (ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left)
        (pW₂.vcomp (ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left)) := by
      have h1 := (hLift₁.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ Φ.left).as)
      have h2 := nonempty_modification_symm_stack hLift₂
      exact nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator pW₁ Φ_w _).hom.as⟩)
        (nonempty_modification_trans ((Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft pW₁ ⟨Γ⟩).as) hΦw_incl))
          (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator pW₁ _ Φ.left).inv.as⟩) (nonempty_modification_trans h1 h2)))
    obtain ⟨Γ⟩ := hInc
    refine ⟨{
      app := fun a =>
        ({ app := fun x => ⟨(Γ.app a).toNatTrans.app x⟩
           naturality := fun {x y} m => by apply InducedCategory.hom_ext; exact (Γ.app a).toNatTrans.naturality m } :
          ((pW₁.vcomp Φ_w).app a).toFunctor ⟶ (pW₂.app a).toFunctor).toCatHom₂
      naturality := fun {a b} f => by
        ext x; apply InducedCategory.hom_ext
        have h1 := congrArg (fun m => m.toNatTrans.app x) (Γ.naturality f)
        change (Γ.app b).toNatTrans.app _ ≫
            ((pW₂.vcomp (ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left).naturality f).hom.toNatTrans.app x =
          (((pW₁.vcomp Φ_w).vcomp (ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left).naturality f).hom.toNatTrans.app x ≫
            (ν₂.source.X.toSchPseudofunctor.map f).toFunctor.map ((Γ.app a).toNatTrans.app x) at h1
        erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h1
        have hinc : ∀ z, ((ClosedSubstack.inclusionOver ν₂.source ν₂.sourceWhole.W).left.naturality f).hom.toNatTrans.app z = 𝟙 _ :=
          fun _ => rfl
        erw [hinc, hinc, Category.comp_id, Category.comp_id] at h1
        exact h1 }⟩
  let ηSch : Spec (.of (FractionRing A)) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk u
  let mη : StackInGroupoids.Hom (schemeStack (Spec (.of (FractionRing A)))) (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ηSch)
  have he_comm : yoneda.map e₁ ≫ AS₁.2.2.2.1 ≫ eM.hom.hom = yoneda.map e₂ ≫ AS₂.2.2.2.1 := by
    have hModEq : Nonempty (Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e₁ ≫ AS₁.2.2.2.1 ≫ eM.hom.hom))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e₂ ≫ AS₂.2.2.2.1))) := by
      let em := HodgeAtoms.Stack.ofPresheafHom eM.hom.hom
      have h0 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map e₁ ≫ AS₁.2.2.2.1 ≫ eM.hom.hom))
          ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map e₁ ≫ AS₁.2.2.2.1)).vcomp em)) :=
        nonempty_modification_of_eq (by apply strongTrans_eq_of_pt; intro T f; rfl)
      have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map e₁ ≫ AS₁.2.2.2.1)).vcomp em)
          ((mη.vcomp (pW₁.vcomp AS₁.2.1.left)).vcomp em)) :=
        ((nonempty_modification_symm_stack hCoarse₁).map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ em).as)
      have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((mη.vcomp (pW₁.vcomp AS₁.2.1.left)).vcomp em)
          (mη.vcomp (pW₁.vcomp (AS₁.2.1.left.vcomp em)))) :=
        nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator mη (pW₁.vcomp AS₁.2.1.left) em).hom.as⟩)
          (⟨(Pseudofunctor.StrongTrans.whiskerLeft mη ((Pseudofunctor.StrongTrans.associator pW₁ AS₁.2.1.left em).hom)).as⟩)
      have h3 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mη.vcomp (pW₁.vcomp (AS₁.2.1.left.vcomp em)))
          (mη.vcomp ((pW₁.vcomp Φ_w).vcomp AS₂.2.1.left))) :=
        nonempty_modification_trans ((Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mη ⟨Γ⟩).as) (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft pW₁ ⟨Γ⟩).as) hModM)))
          (⟨(Pseudofunctor.StrongTrans.whiskerLeft mη ((Pseudofunctor.StrongTrans.associator pW₁ Φ_w AS₂.2.1.left).inv)).as⟩)
      have h4 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mη.vcomp ((pW₁.vcomp Φ_w).vcomp AS₂.2.1.left))
          (mη.vcomp (pW₂.vcomp AS₂.2.1.left))) :=
        (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft mη ⟨Γ⟩).as) (hpW_mod.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ AS₂.2.1.left).as))
      exact nonempty_modification_trans h0 (nonempty_modification_trans h1 (nonempty_modification_trans h2 (nonempty_modification_trans h3 (nonempty_modification_trans h4 hCoarse₂))))
    have hEq := strongTrans_eq_of_modification_ofAlgSpace hModEq
    ext b f
    exact congrArg (fun η => pt AS₂.1.left.obj ((η.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) hEq
  have he₁_range : Set.range e₁ ⊆ Set.range pC₁ := by
    rintro _ ⟨x, rfl⟩
    have hx : x = genericPoint (Spec (.of (FractionRing A))) := Subsingleton.elim _ _
    rw [hx, e₁.genericPoint_eq_of_isDominant]
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨genericPoint C, pC₁.genericPoint_eq_of_isDominant⟩
  let eC : Spec (.of (FractionRing A)) ⟶ C := IsOpenImmersion.lift pC₁ e₁ he₁_range
  have heC₁ : eC ≫ pC₁ = e₁ := IsOpenImmersion.lift_fac _ _ _
  have heC₂ : eC ≫ pC₂ = e₂ := by
    apply openImmersion_presheaf_cancel AS₂.2.2.2.2.2.2.2.2.2.1
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hCommM, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, heC₁, he_comm]
  have _ : IsDominant eC := by
    refine ⟨?_⟩
    have h1 : eC (genericPoint (Spec (.of (FractionRing A)))) = genericPoint C := by
      apply pC₁.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, heC₁, e₁.genericPoint_eq_of_isDominant,
        pC₁.genericPoint_eq_of_isDominant]
    rw [denseRange_iff_closure_range]
    have hcl : closure ({genericPoint (↥C)} : Set ↥C) = Set.univ := genericPoint_closure ↥C
    exact Set.eq_univ_of_univ_subset (hcl ▸ closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint _, h1⟩))
  -- Compare `ρ₁` and `ρ₂` via the injective ring hom `ιF : FractionRing A →+* (Spec Frac A).functionField`
  let ιF : FractionRing A →+* (Spec (.of (FractionRing A))).functionField :=
    ((Scheme.ΓSpecIso (.of (FractionRing A))).inv ≫
      (Spec (.of (FractionRing A))).germToFunctionField ⊤).hom
  have hρ_eq_ff : ∀ {V : Scheme.{u}} [IsAffine V] [AlgebraicGeometry.IsIntegral V]
      (e : Spec (.of (FractionRing A)) ⟶ V) [IsDominant e]
      (ρ : V.functionField →+* FractionRing A),
      (∀ r : Γ(V, ⊤), ρ (V.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r)) →
      ∀ x : V.functionField, ιF (ρ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) x := by
    intro V _ _ e _ ρ hρ
    have hAgree : ∀ r : Γ(V, ⊤), ιF (ρ (V.germToFunctionField ⊤ r)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) (V.germToFunctionField ⊤ r) := by
      intro r
      rw [hρ r]
      have h1 : ιF ((Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r)) =
          (Spec (.of (FractionRing A))).germToFunctionField ⊤ (e.appTop r) := by
        change (Spec (.of (FractionRing A))).germToFunctionField ⊤
          (((Scheme.ΓSpecIso (.of (FractionRing A))).hom ≫
            (Scheme.ΓSpecIso (.of (FractionRing A))).inv) (e.appTop r)) = _
        rw [Iso.hom_inv_id]; rfl
      rw [h1]
      have h2 := congrArg (fun f => f r) (e.germToFunctionField_functionFieldMap ⊤)
      change _ = (V.germToFunctionField ⊤ ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap e)) r
      rw [h2]
      change (Spec (.of (FractionRing A))).presheaf.germ ⊤ (genericPoint _) trivial
          ((e.app ⊤ ≫ (Spec (.of (FractionRing A))).presheaf.map (eqToHom (by simp))) r) =
        (Spec (.of (FractionRing A))).presheaf.germ (e ⁻¹ᵁ ⊤) (genericPoint _) trivial (e.app ⊤ r)
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    intro x
    have hLoc := (isAffineOpen_top V).isLocalization_stalk ⟨genericPoint V, trivial⟩
    obtain ⟨⟨a, b⟩, hab⟩ := @IsLocalization.surj _ _
      ((isAffineOpen_top V).primeIdealOf ⟨genericPoint V, trivial⟩).asIdeal.primeCompl
      _ _ _ hLoc x
    have hb_ne : V.germToFunctionField ⊤ (b : Γ(V, ⊤)) ≠ 0 := by
      intro h0
      have hb0 : (b : Γ(V, ⊤)) = 0 := V.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
      exact b.2 (hb0.symm ▸ ((isAffineOpen_top V).primeIdealOf ⟨genericPoint V, trivial⟩).asIdeal.zero_mem)
    have hmul : x * V.germToFunctionField ⊤ (b : Γ(V, ⊤)) = V.germToFunctionField ⊤ a := hab
    have hLmul : ιF (ρ x) * ιF (ρ (V.germToFunctionField ⊤ (b : Γ(V, ⊤)))) =
        ιF (ρ (V.germToFunctionField ⊤ a)) := by
      rw [← map_mul, ← map_mul, hmul]
    have hRmul : AlgebraicGeometry.Scheme.Hom.functionFieldMap e x * (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) (V.germToFunctionField ⊤ (b : Γ(V, ⊤))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap e) (V.germToFunctionField ⊤ a) := by
      rw [← map_mul, hmul]
    rw [hAgree b, hAgree a] at hLmul
    have heb_ne : AlgebraicGeometry.Scheme.Hom.functionFieldMap e (V.germToFunctionField ⊤ (b : Γ(V, ⊤))) ≠ 0 :=
      (RingHom.injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap e).hom).ne_iff' (map_zero _) |>.2 hb_ne
    exact mul_right_cancel₀ heb_ne (hLmul.trans hRmul.symm)
  have hff_congr : ∀ {U' V' : Scheme.{u}} [AlgebraicGeometry.IsIntegral U'] [AlgebraicGeometry.IsIntegral V']
      {f g : U' ⟶ V'} [IsDominant f] [IsDominant g], f = g →
      ∀ y : V'.functionField, (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) y = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) y := by
    intro U' V' _ _ f g _ _ hfg y
    subst hfg; rfl
  ext x
  change ρ₂ (φ x) = ρ₁ x
  apply RingHom.injective ιF
  rw [hρ_eq_ff e₂ ρ₂ hρ₂ (φ x), hρ_eq_ff e₁ ρ₁ hρ₁ x]
  rw [hff_congr heC₂.symm (φ x), hff_congr heC₁.symm x,
    Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp]
  change (AlgebraicGeometry.Scheme.Hom.functionFieldMap eC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂ (φ x)) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap eC) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁ x)
  rw [hφ_pull x]

private noncomputable def twoFibreProductFwd {B : Scheme.{u}}
    {S₁ S₂ : StackOver B}
    (D₁ : ClosedSubstack S₁.X) (D₂ : ClosedSubstack S₂.X)
    (Φ : StackOver.Hom S₁ S₂)
    (hMemΦD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : S₁.X.toSchPseudofunctor.obj T),
      D₁.objects.prop T s → D₂.objects.prop T ((Φ.left.app T).toFunctor.obj s))
    {U : Scheme.{u}} (p₁ : StackInGroupoids.Hom (schemeStack U) S₁.X) :
    Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S₁ D₁).left p₁)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S₂ D₂).left (p₁.vcomp Φ.left)) :=
  let Φ_D := (ClosedSubstack.liftOver D₁ D₂ Φ (fun T w => hMemΦD T w.obj w.property)).left
  let incl₁ := (ClosedSubstack.inclusionOver S₁ D₁).left
  let incl₂ := (ClosedSubstack.inclusionOver S₂ D₂).left
  let p₂ := p₁.vcomp Φ.left
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} incl₁ p₁
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} incl₁ p₁
  let hΦD : Φ_D ≫ incl₂ = incl₁ ≫ Φ.left :=
    ClosedSubstack.lift_comp_inclusion D₂ (incl₁ ≫ Φ.left) (fun T w => hMemΦD T w.obj w.property)
  let θ : (fst ≫ Φ_D) ≫ incl₂ ≅ snd ≫ p₂ :=
    α_ fst Φ_D incl₂ ≪≫
      CategoryTheory.Bicategory.whiskerLeftIso fst (eqToIso hΦD) ≪≫
      (α_ fst incl₁ Φ.left).symm ≪≫
      CategoryTheory.Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} incl₁ p₁) Φ.left ≪≫
      α_ snd p₁ Φ.left
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incl₂ p₂ (fst ≫ Φ_D) snd θ

private lemma twoFibreProductFwd_app_iso_hom {B : Scheme.{u}}
    {S₁ S₂ : StackOver B}
    (D₁ : ClosedSubstack S₁.X) (D₂ : ClosedSubstack S₂.X)
    (Φ : StackOver.Hom S₁ S₂)
    (hMemΦD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : S₁.X.toSchPseudofunctor.obj T),
      D₁.objects.prop T s → D₂.objects.prop T ((Φ.left.app T).toFunctor.obj s))
    {U : Scheme.{u}} (p₁ : StackInGroupoids.Hom (schemeStack U) S₁.X)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S₁ D₁).left p₁).obj T) :
    let Φ_D := (ClosedSubstack.liftOver D₁ D₂ Φ (fun T w => hMemΦD T w.obj w.property)).left
    let incl₂ := (ClosedSubstack.inclusionOver S₂ D₂).left
    let p₂ := p₁.vcomp Φ.left
    (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app T).toFunctor.obj c).iso.hom =
      ((Φ.left.app T).toFunctor.map c.iso.hom :
        (incl₂.app T).toFunctor.obj ((Φ_D.app T).toFunctor.obj c.fst) ⟶
          (p₂.app T).toFunctor.obj c.snd) := by
  intro Φ_D incl₂ p₂
  let incl₁ := (ClosedSubstack.inclusionOver S₁ D₁).left
  let hΦD : Φ_D ≫ incl₂ = incl₁ ≫ Φ.left :=
    ClosedSubstack.lift_comp_inclusion D₂ (incl₁ ≫ Φ.left) (fun T w => hMemΦD T w.obj w.property)
  have hT : ((Φ_D ≫ incl₂).app T).toFunctor = ((incl₁ ≫ Φ.left).app T).toFunctor :=
    congrArg (fun η => (η.app T).toFunctor) hΦD
  have hcomm : ((twoFibreProductComm.{u, u + 1} incl₁ p₁).hom.as.app T).toNatTrans.app c =
      c.iso.hom :=
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} incl₁ p₁ T c
  -- Evaluate the lift at c, then remove the identity components of the comparison.
  simp [twoFibreProductFwd, TauCeti.Stack.twoFiberProduct.lift]
  erw [Cat.whiskerLeft_app, eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app, eqToHom_app, eqToHom_refl,
    Category.id_comp, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Functor.associator_inv_app, Category.id_comp,
    Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app, hcomm,
    Functor.associator_hom_app, Category.comp_id]
  rfl
  exact hT

private lemma twoFibreProductFwd_naturality_w {B : Scheme.{u}}
    {S₁ S₂ : StackOver B}
    (D₁ : ClosedSubstack S₁.X) (D₂ : ClosedSubstack S₂.X)
    (Φ : StackOver.Hom S₁ S₂)
    (hMemΦD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : S₁.X.toSchPseudofunctor.obj T),
      D₁.objects.prop T s → D₂.objects.prop T ((Φ.left.app T).toFunctor.obj s))
    {U : Scheme.{u}} (p₁ : StackInGroupoids.Hom (schemeStack U) S₁.X)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : a ⟶ b)
    (c : CategoricalPullback
      ((ClosedSubstack.inclusionOver S₁ D₁).left.app a).toFunctor (p₁.app a).toFunctor) :
    let Φ_D := (ClosedSubstack.liftOver D₁ D₂ Φ (fun T w => hMemΦD T w.obj w.property)).left
    let incl₁ := (ClosedSubstack.inclusionOver S₁ D₁).left
    let incl₂ := (ClosedSubstack.inclusionOver S₂ D₂).left
    let p₂ := p₁.vcomp Φ.left
    (incl₂.app b).toFunctor.map ((Φ_D.naturality u).hom.toNatTrans.app c.fst) ≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} incl₂ p₂ u.as).obj
        (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app a).toFunctor.obj c)).iso.hom =
    (Φ.left.app b).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} incl₁ p₁ u.as).obj c).iso.hom ≫
      (p₂.app b).toFunctor.map (𝟙 _) := by
  intro Φ_D incl₁ incl₂ p₂
  have h2fp : ∀ {F₁ G₁ H₁ : SchPseudofunctor.{u}} (f : F₁.StrongTrans G₁)
      (g : H₁.StrongTrans G₁) (x : CategoricalPullback (f.app a).toFunctor (g.app a).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u.as).obj x).iso.hom =
        (f.naturality u).hom.toNatTrans.app x.fst ≫
        (G₁.map u).toFunctor.map x.iso.hom ≫
        (g.naturality u).inv.toNatTrans.app x.snd := by
    intro F₁ G₁ H₁ f g x; rfl
  have hIso_a := twoFibreProductFwd_app_iso_hom D₁ D₂ Φ hMemΦD p₁ a c
  have hL : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} incl₂ p₂ u.as).obj
      (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app a).toFunctor.obj c)).iso.hom =
      (S₂.X.toSchPseudofunctor.map u).toFunctor.map ((Φ.left.app a).toFunctor.map c.iso.hom) ≫
      (p₂.naturality u).inv.toNatTrans.app c.snd := by
    have h0 := h2fp incl₂ p₂ (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app a).toFunctor.obj c)
    have hinc₂ : (incl₂.naturality u).hom.toNatTrans.app
        ((((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app a).toFunctor.obj c).fst) = 𝟙 _ := rfl
    rw [hIso_a] at h0
    exact h0.trans ((congrArg (· ≫ _) hinc₂).trans (Category.id_comp _))
  have hR : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} incl₁ p₁ u.as).obj c).iso.hom =
      (S₁.X.toSchPseudofunctor.map u).toFunctor.map c.iso.hom ≫
      (p₁.naturality u).inv.toNatTrans.app c.snd := by
    have h0 := h2fp incl₁ p₁ c
    have hinc₁ : (incl₁.naturality u).hom.toNatTrans.app c.fst = 𝟙 _ := rfl
    exact h0.trans ((congrArg (· ≫ _) hinc₁).trans (Category.id_comp _))
  have hEqΦ : (incl₂.app b).toFunctor.map ((Φ_D.naturality u).hom.toNatTrans.app c.fst) =
      (Φ.left.naturality u).hom.toNatTrans.app c.fst.obj :=
    liftOver_naturality_hom_app D₁ D₂ Φ (fun T w => hMemΦD T w.obj w.property) u c.fst
  have hinv_p₂ : (p₂.naturality u).inv.toNatTrans.app c.snd =
      (Φ.left.naturality u).inv.toNatTrans.app ((p₁.app a).toFunctor.obj c.snd) ≫
        (Φ.left.app b).toFunctor.map ((p₁.naturality u).inv.toNatTrans.app c.snd) :=
    comp_naturality_inv_app p₁ Φ.left u c.snd
  have hnatΦ : (Φ.left.naturality u).hom.toNatTrans.app c.fst.obj ≫
      (S₂.X.toSchPseudofunctor.map u).toFunctor.map ((Φ.left.app a).toFunctor.map c.iso.hom) =
      (Φ.left.app b).toFunctor.map ((S₁.X.toSchPseudofunctor.map u).toFunctor.map c.iso.hom) ≫
      (Φ.left.naturality u).hom.toNatTrans.app ((p₁.app a).toFunctor.obj c.snd) :=
    ((Cat.Hom.toNatIso (Φ.left.naturality u)).hom.naturality c.iso.hom).symm
  have hLHS : (incl₂.app b).toFunctor.map ((Φ_D.naturality u).hom.toNatTrans.app c.fst) ≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} incl₂ p₂ u.as).obj
        (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app a).toFunctor.obj c)).iso.hom =
      (Φ.left.naturality u).hom.toNatTrans.app c.fst.obj ≫
      (S₂.X.toSchPseudofunctor.map u).toFunctor.map ((Φ.left.app a).toFunctor.map c.iso.hom) ≫
      (Φ.left.naturality u).inv.toNatTrans.app ((p₁.app a).toFunctor.obj c.snd) ≫
      (Φ.left.app b).toFunctor.map ((p₁.naturality u).inv.toNatTrans.app c.snd) :=
    (congrArg (· ≫ _) hEqΦ).trans
      (congrArg (_ ≫ ·) (hL.trans (congrArg (_ ≫ ·) hinv_p₂)))
  have hMid : (Φ.left.naturality u).hom.toNatTrans.app c.fst.obj ≫
      (S₂.X.toSchPseudofunctor.map u).toFunctor.map ((Φ.left.app a).toFunctor.map c.iso.hom) ≫
      (Φ.left.naturality u).inv.toNatTrans.app ((p₁.app a).toFunctor.obj c.snd) ≫
      (Φ.left.app b).toFunctor.map ((p₁.naturality u).inv.toNatTrans.app c.snd) =
      (Φ.left.app b).toFunctor.map ((S₁.X.toSchPseudofunctor.map u).toFunctor.map c.iso.hom) ≫
      (Φ.left.app b).toFunctor.map ((p₁.naturality u).inv.toNatTrans.app c.snd) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hnatΦ).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _)
                ((Cat.Hom.toNatIso (Φ.left.naturality u)).hom_inv_id_app _)).trans
                (Category.id_comp _))))))
  have hRHS : (Φ.left.app b).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} incl₁ p₁ u.as).obj c).iso.hom ≫
      (p₂.app b).toFunctor.map (𝟙 _) =
      (Φ.left.app b).toFunctor.map ((S₁.X.toSchPseudofunctor.map u).toFunctor.map c.iso.hom) ≫
      (Φ.left.app b).toFunctor.map ((p₁.naturality u).inv.toNatTrans.app c.snd) :=
    ((congrArg (_ ≫ ·) ((p₂.app b).toFunctor.map_id _)).trans (Category.comp_id _)).trans
      ((congrArg (Φ.left.app b).toFunctor.map hR).trans
        ((Φ.left.app b).toFunctor.map_comp _ _))
  exact hLHS.trans (hMid.trans hRHS.symm)

private lemma twoFibreProductFwd_isEquivalence {B : Scheme.{u}}
    {S₁ S₂ : StackOver B}
    (D₁ : ClosedSubstack S₁.X) (D₂ : ClosedSubstack S₂.X)
    (Φ : StackOver.Hom S₁ S₂) (Ψ : StackOver.Hom S₂ S₁)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp Φ.left) (Pseudofunctor.StrongTrans.id _)))
    (hMemΦD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : S₁.X.toSchPseudofunctor.obj T),
      D₁.objects.prop T s → D₂.objects.prop T ((Φ.left.app T).toFunctor.obj s))
    (hMemΨD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : S₂.X.toSchPseudofunctor.obj T),
      D₂.objects.prop T s → D₁.objects.prop T ((Ψ.left.app T).toFunctor.obj s))
    {U : Scheme.{u}} (p₁ : StackInGroupoids.Hom (schemeStack U) S₁.X)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app T).toFunctor.IsEquivalence := by
  let Φ_D := (ClosedSubstack.liftOver D₁ D₂ Φ (fun T w => hMemΦD T w.obj w.property)).left
  let Ψ_D := (ClosedSubstack.liftOver D₂ D₁ Ψ (fun T w => hMemΨD T w.obj w.property)).left
  have hΦΨD : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ_D.vcomp Ψ_D) (Pseudofunctor.StrongTrans.id _)) :=
    ⟨restrictClosedSubstackModId Φ.left Ψ.left hΦΨ.some D₁ D₂
      (fun T x => hMemΦD T x.obj x.property)
      (fun T y => hMemΨD T y.obj y.property)⟩
  have hΨΦD : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ_D.vcomp Φ_D) (Pseudofunctor.StrongTrans.id _)) :=
    ⟨restrictClosedSubstackModId Ψ.left Φ.left hΨΦ.some D₂ D₁
      (fun T y => hMemΨD T y.obj y.property)
      (fun T x => hMemΦD T x.obj x.property)⟩
  let incl₁ := (ClosedSubstack.inclusionOver S₁ D₁).left
  let incl₂ := (ClosedSubstack.inclusionOver S₂ D₂).left
  let isoΦΨ (x : S₁.X.toSchPseudofunctor.obj T) :
      (Ψ.left.app T).toFunctor.obj ((Φ.left.app T).toFunctor.obj x) ≅ x :=
    (letI : IsGroupoid (S₁.X.toSchPseudofunctor.obj T) := S₁.X.isGroupoid T.as.unop; @asIso _ _ _ _ ((hΦΨ.some.app T).toNatTrans.app x) (IsGroupoid.all_isIso _))
  let isoΨΦ (y : S₂.X.toSchPseudofunctor.obj T) :
      (Φ.left.app T).toFunctor.obj ((Ψ.left.app T).toFunctor.obj y) ≅ y :=
    (letI : IsGroupoid (S₂.X.toSchPseudofunctor.obj T) := S₂.X.isGroupoid T.as.unop; @asIso _ _ _ _ ((hΨΦ.some.app T).toNatTrans.app y) (IsGroupoid.all_isIso _))
  let isoΦΨD (x : D₁.toStack.toSchPseudofunctor.obj T) :
      (Ψ_D.app T).toFunctor.obj ((Φ_D.app T).toFunctor.obj x) ≅ x :=
    (letI : IsGroupoid (D₁.toStack.toSchPseudofunctor.obj T) := D₁.toStack.isGroupoid T.as.unop; @asIso _ _ _ _ ((hΦΨD.some.app T).toNatTrans.app x) (IsGroupoid.all_isIso _))
  let isoΨΦD (y : D₂.toStack.toSchPseudofunctor.obj T) :
      (Φ_D.app T).toFunctor.obj ((Ψ_D.app T).toFunctor.obj y) ≅ y :=
    (letI : IsGroupoid (D₂.toStack.toSchPseudofunctor.obj T) := D₂.toStack.isGroupoid T.as.unop; @asIso _ _ _ _ ((hΨΦD.some.app T).toNatTrans.app y) (IsGroupoid.all_isIso _))
  have hΦ_eqv : (Φ.left.app T).toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' (Ψ.left.app T).toFunctor
      (NatIso.ofComponents (fun x => (isoΦΨ x).symm)
        (fun {x y} k => by
          have hnat := (hΦΨ.some.app T).toNatTrans.naturality k
          dsimp only [Iso.symm_hom]
          rw [← cancel_mono (isoΦΨ y).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc]
          erw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl))
      (NatIso.ofComponents (fun y => isoΨΦ y)
        (fun {x y} k => (hΨΦ.some.app T).toNatTrans.naturality k))
  have hIso : ∀ (c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} incl₁ p₁).obj T),
      (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app T).toFunctor.obj c).iso.hom =
        (Φ.left.app T).toFunctor.map c.iso.hom :=
    fun c => twoFibreProductFwd_app_iso_hom D₁ D₂ Φ hMemΦD p₁ T c
  have hΦD_eqv : (Φ_D.app T).toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' (Ψ_D.app T).toFunctor
      (NatIso.ofComponents (fun x => (isoΦΨD x).symm)
        (fun {x y} k => by
          have hnat := (hΦΨD.some.app T).toNatTrans.naturality k
          dsimp only [Iso.symm_hom]
          rw [← cancel_mono (isoΦΨD y).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc]
          erw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl))
      (NatIso.ofComponents (fun y => isoΨΦD y)
        (fun {x y} k => (hΨΦD.some.app T).toNatTrans.naturality k))
  refine
    { faithful := ⟨fun {c d} m₁ m₂ hm => by
        apply CategoricalPullback.hom_ext
        · exact (Φ_D.app T).toFunctor.map_injective (congrArg CategoricalPullback.Hom.fst hm)
        · change (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app T).toFunctor.map m₁).snd =
            (((twoFibreProductFwd D₁ D₂ Φ hMemΦD p₁).app T).toFunctor.map m₂).snd
          exact congrArg CategoricalPullback.Hom.snd hm⟩
      full := ⟨fun {c d} m => by
        let k := (Φ_D.app T).toFunctor.preimage m.fst
        have hk : (Φ_D.app T).toFunctor.map k = m.fst := (Φ_D.app T).toFunctor.map_preimage m.fst
        have hw : (incl₁.app T).toFunctor.map k ≫ d.iso.hom =
            c.iso.hom ≫ (p₁.app T).toFunctor.map m.snd := by
          apply (Φ.left.app T).toFunctor.map_injective
          have h1 := m.w
          rw [hIso c, hIso d] at h1
          have hk' : (Φ.left.app T).toFunctor.map ((incl₁.app T).toFunctor.map k) =
              (incl₂.app T).toFunctor.map m.fst := congrArg (incl₂.app T).toFunctor.map hk
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hk']
          exact h1
        refine ⟨⟨k, m.snd, hw⟩, ?_⟩
        apply CategoricalPullback.hom_ext
        · exact hk
        · rfl⟩
      essSurj := ⟨fun d => by
        let x := (Φ_D.app T).toFunctor.objPreimage d.fst
        let hx : (Φ_D.app T).toFunctor.obj x ≅ d.fst :=
          (Φ_D.app T).toFunctor.objObjPreimageIso d.fst
        let eIso : (incl₁.app T).toFunctor.obj x ≅ (p₁.app T).toFunctor.obj d.snd :=
          (Φ.left.app T).toFunctor.preimageIso ((incl₂.app T).toFunctor.mapIso hx ≪≫ d.iso)
        refine ⟨⟨x, d.snd, eIso⟩, ⟨CategoricalPullback.mkIso hx (Iso.refl d.snd) ?_⟩⟩
        have hpre := (Φ.left.app T).toFunctor.map_preimage
          ((incl₂.app T).toFunctor.mapIso hx ≪≫ d.iso).hom
        rw [hIso ⟨x, d.snd, eIso⟩]
        change (incl₂.app T).toFunctor.map hx.hom ≫ d.iso.hom =
          (Φ.left.app T).toFunctor.map eIso.hom ≫ ((p₁.vcomp Φ.left).app T).toFunctor.map (𝟙 d.snd)
        erw [((p₁.vcomp Φ.left).app T).toFunctor.map_id, Category.comp_id]
        exact hpre.symm⟩ }

/-- Under a stack equivalence `Φ : S₁ ≃ S₂` over `W` between two normalizations of `W`,
corresponding `k`-dimensional integral closed substacks have identical coefficients in the
principal divisor of any unit `f ∈ κ(W)ˣ`. -/
@[blueprint "stack_nfd_independent_normalization.equiv_principal_divisor"]
theorem equiv_principal_divisor {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν₁ ν₂ : normalizationDatum X W) (f : (substackFunctionField X W)ˣ)
    (Φ : StackOver.Hom ν₁.source ν₂.source)
    (Ψ : StackOver.Hom ν₂.source ν₁.source)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp Φ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp ν₂.nu.left) ν₁.nu.left))
    (hΨν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp ν₁.nu.left) ν₂.nu.left))
    (D₁ : {D : IntegralClosedSubstack ν₁.source //
      D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k})
    (D₂ : {D : IntegralClosedSubstack ν₂.source //
      D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k})
    (hD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : ν₂.source.X.toSchPseudofunctor.obj T),
      D₂.1.W.objects.prop T s ↔ D₁.1.W.objects.prop T ((Ψ.left.app T).toFunctor.obj s)) :
    principalDivisor K X k W hW ν₁ f D₁ = principalDivisor K X k W hW ν₂ f D₂ := by
  classical
  -- Step 1: Reduce `principalDivisor` equality to `intrinsicValuation_existsUnique` equality
  have hD₁ : D₁.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    simpa [hk] using D₁.2.1
  have hD₂ : D₂.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    simpa [hk] using D₂.2.1
  suffices hvEq : (intrinsicValuation_existsUnique K X W k hW ν₁ D₁.1 hD₁).choose =
      (intrinsicValuation_existsUnique K X W k hW ν₂ D₂.1 hD₂).choose by
    unfold principalDivisor
    simp only [Finsupp.mapRange_apply]
    congr 1
    change TauCeti.AlgebraicGeometry.WeilDivisor.coeff _ D₁ =
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff _ D₂
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor,
      TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor]
    change divisorialOrder K X W k hW ν₁ D₁.1 hD₁ (Additive.ofMul f) =
      divisorialOrder K X W k hW ν₂ D₂.1 hD₂ (Additive.ofMul f)
    unfold divisorialOrder
    rw [hvEq]
  -- Step 2: Set up `Φ_w`, `Ψ_w`, and `coarsePairNativeComparison`
  have hMemΦw : ∀ T s, ν₁.sourceWhole.W.objects.prop T s → ν₂.sourceWhole.W.objects.prop T ((Φ.left.app T).toFunctor.obj s) :=
    fun T s _ => by rw [ν₂.source_is_whole]; trivial
  have hMemΨw : ∀ T s, ν₂.sourceWhole.W.objects.prop T s → ν₁.sourceWhole.W.objects.prop T ((Ψ.left.app T).toFunctor.obj s) :=
    fun T s _ => by rw [ν₁.source_is_whole]; trivial
  let Φ_w := (ClosedSubstack.liftOver ν₁.sourceWhole.W ν₂.sourceWhole.W Φ (fun T w => hMemΦw T w.obj w.property)).left
  let Ψ_w := (ClosedSubstack.liftOver ν₂.sourceWhole.W ν₁.sourceWhole.W Ψ (fun T w => hMemΨw T w.obj w.property)).left
  have hΦΨw : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ_w.vcomp Ψ_w) (Pseudofunctor.StrongTrans.id _)) :=
    ⟨restrictClosedSubstackModId Φ.left Ψ.left hΦΨ.some
      ν₁.sourceWhole.W ν₂.sourceWhole.W
      (fun T x => hMemΦw T x.obj x.property)
      (fun T y => hMemΨw T y.obj y.property)⟩
  have hΨΦw : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ_w.vcomp Φ_w) (Pseudofunctor.StrongTrans.id _)) :=
    ⟨restrictClosedSubstackModId Ψ.left Φ.left hΨΦ.some
      ν₂.sourceWhole.W ν₁.sourceWhole.W
      (fun T y => hMemΨw T y.obj y.property)
      (fun T x => hMemΦw T x.obj x.property)⟩
  have hΦw_incl := restrictToSubstack_comp_incl ν₁.sourceWhole.W ν₂.sourceWhole.W Φ hMemΦw
  let AS₁ := selectedCoarseDenseAffineOpen ν₁.source ν₁.sourceWhole
  let AS₂ := selectedCoarseDenseAffineOpen ν₂.source ν₂.sourceWhole
  let _ : AlgebraicGeometry.IsIntegral AS₁.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν₁.source ν₁.sourceWhole).2.2
  let _ : AlgebraicGeometry.IsIntegral AS₂.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν₂.source ν₂.sourceWhole).2.2
  let hDM₁ := AS₁.2.2.2.2.1
  let hSep₁ := AS₁.2.2.2.2.2.1
  let hFT₁ := AS₁.2.2.2.2.2.2.1
  let hDM₂ := AS₂.2.2.2.2.1
  let hSep₂ := AS₂.2.2.2.2.2.1
  let hFT₂ := AS₂.2.2.2.2.2.2.1
  have hCoarse₂' := coarseModuliSpace_of_equiv
    (ν₁.sourceWhole.W.toStackOver ν₁.source) (ν₂.sourceWhole.W.toStackOver ν₂.source)
    hDM₁ hSep₁ hFT₁ hDM₂ hSep₂ hFT₂ Φ_w Ψ_w hΦΨw hΨΦw AS₂.1.left AS₂.2.1.left AS₂.2.2.2.2.2.2.2.1
  obtain ⟨eM, C, pC₁, pC₂, φ, hModM, hCommM, hpC₁_open, hpC₂_open, hpC₁_dense, hpC₂_dense, hφ_pull⟩ :=
    coarsePairNativeComparison (ν₁.sourceWhole.W.toStackOver ν₁.source) hDM₁ hSep₁ hFT₁
      AS₁.1.left AS₂.1.left AS₁.2.1.left (Φ_w.vcomp AS₂.2.1.left)
      AS₁.2.2.2.2.2.2.2.1 hCoarse₂'
      AS₁.2.2.1 AS₂.2.2.1 AS₁.2.2.2.1 AS₂.2.2.2.1
      AS₁.2.2.2.2.2.2.2.2.2.1 AS₂.2.2.2.2.2.2.2.2.2.1
      AS₁.2.2.2.2.2.2.2.2.2.2 AS₂.2.2.2.2.2.2.2.2.2.2
  -- Step 3: Get a chart `(U, p₁, Z, j, e₁, z)` for `D₁` and push it forward along `Φ` to `D₂`
  obtain ⟨v₁, U, p₁, hEt₁, hSurj₁, Z, j, hClosed, e₁, hCompat₁, z, hGeneric, hv₁_eq⟩ :=
    intrinsicValuation_chart_exists K X W k hW ν₁ D₁.1 hD₁
  let p₂ : StackInGroupoids.Hom (schemeStack U) ν₂.source.X := p₁.vcomp Φ.left
  have hEt₂ : IsRepresentableWith (HoldsViaSome @Etale) p₂ :=
    transfer_rep_prop Φ.left Ψ.left hΦΨ hΨΦ p₁ hEt₁
  have hSurj₂ : IsRepresentableWith (HoldsViaSome @Surjective) p₂ :=
    transfer_rep_prop Φ.left Ψ.left hΦΨ hΨΦ p₁ hSurj₁
  have hMemΦD : ∀ T s, D₁.1.W.objects.prop T s → D₂.1.W.objects.prop T ((Φ.left.app T).toFunctor.obj s) := fun T s hs =>
    (hD T ((Φ.left.app T).toFunctor.obj s)).2
      (@ObjectProperty.prop_of_iso _ _ (D₁.1.W.objects.prop T)
        (D₁.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T) _ _
        ((letI : IsGroupoid (ν₁.source.X.toSchPseudofunctor.obj T) := ν₁.source.X.isGroupoid T.as.unop; @asIso _ _ _ _ ((hΦΨ.some.app T).toNatTrans.app s) (IsGroupoid.all_isIso _))).symm hs)
  have hMemΨD : ∀ T s, D₂.1.W.objects.prop T s → D₁.1.W.objects.prop T ((Ψ.left.app T).toFunctor.obj s) :=
    fun T s hs => (hD T s).1 hs
  let fwd := twoFibreProductFwd D₁.1.W D₂.1.W Φ hMemΦD p₁
  have _ : ∀ T, (fwd.app T).toFunctor.IsEquivalence :=
    twoFibreProductFwd_isEquivalence D₁.1.W D₂.1.W Φ Ψ hΦΨ hΨΦ hMemΦD hMemΨD p₁
  let eFwd := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence fwd
  let e₂ := e₁.trans eFwd
  have hCompat₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : (schemeStack Z).toSchPseudofunctor.obj T),
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (ClosedSubstack.inclusionOver ν₂.source D₂.1.W).left p₂).app T).toFunctor.obj
        ((e₂.hom.app T).toFunctor.obj s)).down.as = s.down.as ≫ j :=
    fun T s => hCompat₁ T s
  -- Step 4: Compare `v₁` and `v₂` on the same chart `(U, Z, j, z)`
  have hv₁_spec := (intrinsicValuation_existsUnique K X W k hW ν₁ D₁.1 hD₁).choose_spec.1
    U p₁ hEt₁ hSurj₁ Z j hClosed e₁ hCompat₁ z hGeneric
  have hv₂_spec := (intrinsicValuation_existsUnique K X W k hW ν₂ D₂.1 hD₂).choose_spec.1
    U p₂ hEt₂ hSurj₂ Z j hClosed e₂ hCompat₂ z hGeneric
  rw [hv₁_spec, hv₂_spec]
  have hField := fieldIso_compat X W ν₁ ν₂ Φ Ψ hΦΨ hΨΦ hΦν hΨν Φ_w Ψ_w hΦw_incl hΦΨw hΨΦw
    eM C pC₁ pC₂ φ hModM hCommM hpC₁_open hpC₂_open hpC₁_dense hpC₂_dense hφ_pull
  have hPull := chartRationalPullback_compat X W ν₁ ν₂ Φ Φ_w hΦw_incl
    eM C pC₁ pC₂ φ hModM hCommM hpC₁_open hpC₂_open hpC₁_dense hpC₂_dense hφ_pull
    U p₁ hEt₁ hSurj₁ hEt₂ hSurj₂ (j z)
  have hRingEq : (chartRationalPullback X W ν₁ U p₁ hEt₁ hSurj₁ (j z)).comp ν₁.fieldIso.toRingHom =
      (chartRationalPullback X W ν₂ U p₂ hEt₂ hSurj₂ (j z)).comp ν₂.fieldIso.toRingHom := by
    ext x
    change chartRationalPullback X W ν₁ U p₁ hEt₁ hSurj₁ (j z) (ν₁.fieldIso x) =
      chartRationalPullback X W ν₂ U p₂ hEt₂ hSurj₂ (j z) (ν₂.fieldIso x)
    rw [← hField x]
    exact (congrFun (congrArg DFunLike.coe hPull) (ν₁.fieldIso x)).symm
  congr 1
  ext x
  exact congrFun (congrArg DFunLike.coe hRingEq) x

end HodgeAtoms.Stack
