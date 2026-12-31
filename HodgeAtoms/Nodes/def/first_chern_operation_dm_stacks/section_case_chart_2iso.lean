module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_lift_two_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_step
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The lift `sigma : h_T ⟶ X ×_Y h_T` of a section `s : Y ⟶ X` with 2-isomorphism
`Gamma : s.vcomp q ≅ id` is 2-Cartesian over `s`. -/
theorem isTwoCartesian_lift_of_section_iso {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (s : StackInGroupoids.Hom Y X)
    (Gamma : (show Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from s.vcomp q) ≅
      Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) Y) :
    IsTwoCartesian (A := schemeStack T) (B := twoFibreProductStack q a) (C := Y) (D := X)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
        (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
        (sectionLiftCell q s Gamma a) :
          StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack q a))
      a
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1} q a :
          StackInGroupoids.Hom (twoFibreProductStack q a) X)
      s := by
  refine isTwoCartesian_of_lift_isEquivalence _ _ _ _
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1} q a (a.vcomp s)
      (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
      (sectionLiftCell q s Gamma a)) fun Top => ?_
  let T' : Scheme.{u} := Top.unop
  let σT : Y.toSchPseudofunctor.obj ⟨op T'⟩ ⥤ X.toSchPseudofunctor.obj ⟨op T'⟩ :=
    (s.app ⟨op T'⟩).toFunctor
  let qT : X.toSchPseudofunctor.obj ⟨op T'⟩ ⥤ Y.toSchPseudofunctor.obj ⟨op T'⟩ :=
    (q.app ⟨op T'⟩).toFunctor
  let aT : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩ ⥤ Y.toSchPseudofunctor.obj ⟨op T'⟩ :=
    (a.app ⟨op T'⟩).toFunctor
  let εT : σT ⋙ qT ≅ 𝟭 (Y.toSchPseudofunctor.obj ⟨op T'⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Gamma ⟨op T'⟩)
  have hT_sub : ∀ (k₁ k₂ : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩),
      Subsingleton (k₁ ⟶ k₂) :=
    fun k₁ k₂ => instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj T) k₁ k₂
  have nat_ε : ∀ {y y' : Y.toSchPseudofunctor.obj ⟨op T'⟩} (μ : y ⟶ y'),
      qT.map (σT.map μ) ≫ (εT.app y').hom = (εT.app y).hom ≫ μ :=
    fun μ => εT.hom.naturality μ
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1}
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1} q a) s
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
      (Pseudofunctor.StrongTrans.id _) (sectionLiftCell q s Gamma a)) a
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1} q a (a.vcomp s)
      (Pseudofunctor.StrongTrans.id _)
      (sectionLiftCell q s Gamma a))).app ⟨op T'⟩).toFunctor
  have hτ : ∀ k : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩,
      (L.obj k).iso.hom = 𝟙 _ := fun k => by
    show (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u, u, u + 1}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1} q a) s
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s Gamma a)) a
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s Gamma a)) ⟨op T'⟩ k).hom = 𝟙 _
    rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
    rfl
  have hK1raw : ∀ k : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩,
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s Gamma a)).app ⟨op T'⟩).toFunctor.obj k).iso.hom =
        (εT.app ((a.app ⟨op T'⟩).toFunctor.obj k)).hom :=
    fun k => sectionLift_iso_hom_eq q s Gamma a (op T') k
  have hK1 : ∀ k : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩,
      (L.obj k).fst.iso.hom = (εT.app (aT.obj k)).hom :=
    fun k => hK1raw k
  have hFaith : L.Faithful :=
    ⟨fun {k₁ k₂} f g _ => (hT_sub k₁ k₂).elim f g⟩
  have hFull : L.Full := by
    refine ⟨fun {k₁ k₂} m => ?_⟩
    obtain ⟨⟨u, v, w₁⟩, u₁, w₂⟩ := m
    have hk : k₁ = k₂ := pt_injective (hom_eq (yoneda.obj T) v)
    subst hk
    have hvv : v = 𝟙 k₁ := (hT_sub k₁ k₁).elim _ _
    subst hvv
    rw [hτ] at w₂
    erw [Category.comp_id] at w₂
    erw [Category.id_comp] at w₂
    have hu : u = σT.map u₁ := w₂
    have hw₁ : qT.map u ≫ (εT.app (aT.obj k₁)).hom = (εT.app (aT.obj k₁)).hom := by
      rw [hK1 k₁] at w₁
      have hmid : (a.app ⟨op T'⟩).toFunctor.map (𝟙 k₁) = 𝟙 (aT.obj k₁) :=
        (a.app ⟨op T'⟩).toFunctor.map_id k₁
      rw [hmid] at w₁
      erw [Category.comp_id] at w₁
      exact w₁
    have hu₁ : u₁ = 𝟙 (L.obj k₁).snd := by
      have h1 : (εT.app (L.obj k₁).snd).hom ≫ u₁ = (εT.app (L.obj k₁).snd).hom := by
        have n := nat_ε (y := (L.obj k₁).snd) (y' := (L.obj k₁).snd) u₁
        rw [← n, ← hu]
        exact hw₁
      calc u₁ = 𝟙 _ ≫ u₁ := (Category.id_comp u₁).symm
        _ = ((εT.app (L.obj k₁).snd).inv ≫ (εT.app (L.obj k₁).snd).hom) ≫ u₁ := by
            rw [Iso.inv_hom_id]
            rfl
        _ = (εT.app (L.obj k₁).snd).inv ≫ (εT.app (L.obj k₁).snd).hom := by
            rw [Category.assoc, h1]
        _ = 𝟙 _ := Iso.inv_hom_id _
    have hu' : u = 𝟙 (σT.obj (aT.obj k₁)) := by
      rw [hu, hu₁]
      exact σT.map_id _
    refine ⟨𝟙 k₁, ?_⟩
    have hfst : (L.map (𝟙 k₁)).fst = ⟨u, 𝟙 k₁, w₁⟩ :=
      CategoricalPullback.hom_ext
        (by
          have h1 : (L.map (𝟙 k₁)).fst.fst = 𝟙 (σT.obj (aT.obj k₁)) := by
            rw [CategoryTheory.Functor.map_id]
            congr 1
          exact h1.trans hu'.symm)
        (by
          change (L.map (𝟙 k₁)).fst.snd = 𝟙 k₁
          rw [CategoryTheory.Functor.map_id]
          rfl)
    exact CategoricalPullback.hom_ext hfst (by
      change (L.map (𝟙 k₁)).snd = u₁
      rw [hu₁, CategoryTheory.Functor.map_id]
      simp)
  have hEss : L.EssSurj :=
    ⟨fun z => by
      obtain ⟨⟨x, k₀, θ⟩, y, ψ⟩ := z
      let y₀ := aT.obj k₀
      let ε₀ := (εT.app y₀).hom
      let V : y₀ ≅ y := θ.symm ≪≫ qT.mapIso ψ ≪≫ εT.app y
      let iₓ : σT.obj y₀ ≅ x := (σT.mapIso V) ≪≫ ψ.symm
      have hVh : V.hom = θ.inv ≫ qT.map ψ.hom ≫ (εT.app y).hom := rfl
      have hψiso : qT.map ψ.hom ≫ qT.map ψ.inv = 𝟙 _ := by
        simp
      have hVM : qT.map (σT.map V.hom) = (ε₀ ≫ V.hom) ≫ (εT.app y).inv := by
        have n := nat_ε V.hom
        calc qT.map (σT.map V.hom)
            = (qT.map (σT.map V.hom) ≫ (εT.app y).hom) ≫ (εT.app y).inv := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = (ε₀ ≫ V.hom) ≫ (εT.app y).inv := by rw [n]
      have hix : iₓ.hom = σT.map V.hom ≫ ψ.inv := rfl
      have wᵢ : qT.map iₓ.hom ≫ θ.hom = ε₀ := by
        erw [hix, Functor.map_comp, hVM, hVh]
        simp only [Category.assoc]
        rw [← Category.assoc (εT.app y).hom (εT.app y).inv (qT.map ψ.inv ≫ θ.hom),
          Iso.hom_inv_id, Category.id_comp]
        rw [← Category.assoc (qT.map ψ.hom) (qT.map ψ.inv) θ.hom, hψiso, Category.id_comp]
        rw [Iso.inv_hom_id θ]
        change ε₀ ≫ 𝟙 y₀ = ε₀
        exact Category.comp_id ε₀
      let iP : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s Gamma a)).app ⟨op T'⟩).toFunctor.obj k₀ ≅
          (⟨x, k₀, θ⟩ : (twoFibreProductStack q a).toSchPseudofunctor.obj ⟨op T'⟩) :=
        CategoricalPullback.mkIso iₓ (Iso.refl k₀) (by
          erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, hK1raw k₀]
          exact wᵢ)
      refine ⟨k₀, ⟨?_⟩⟩
      refine CategoricalPullback.mkIso iP V ?_
      change iₓ.hom ≫ ψ.hom = 𝟙 (σT.obj y₀) ≫ σT.map V.hom
      rw [Category.id_comp, hix, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  exact ⟨hFaith, hFull, hEss⟩

set_option backward.isDefEq.respectTransparency false in
/-- The 2-isomorphism version of `section_case_pullback_etale`, also establishing surjectivity of
`j ≫ uT : W ⟶ T` when `p` is surjective. -/
theorem section_case_pullback_etale_surjective_iso {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (s : StackInGroupoids.Hom Y X)
    (Gamma : (show Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from s.vcomp q) ≅
      Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
    {T U W : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) Y)
    (p : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack q a))
    (hp_e : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hp_s : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (uT : U ⟶ T)
    (huT : uT = yoneda.preimage (homOfStrongTrans
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q a))))
    (R : SpaceRep s (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q a)))
    {j : W ⟶ U} {fst : yoneda.obj W ⟶ R.space} (hfst : IsIso fst)
    (hsq : IsPullback fst (yoneda.map j) R.toBase (𝟙 (yoneda.obj U))) :
    Etale (j ≫ uT) ∧ Surjective (j ≫ uT) := by
  classical
  let pr1 : StackInGroupoids.Hom (twoFibreProductStack q a) X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q a
  let sigma : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack q a) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q a (a.vcomp s)
      (Pseudofunctor.StrongTrans.id _) (sectionLiftCell q s Gamma a)
  have hsqC : IsTwoCartesian sigma a pr1 s :=
    isTwoCartesian_lift_of_section_iso q s Gamma a
  obtain ⟨R₀, hR₀⟩ := hp_e.2.2 T sigma
  obtain ⟨R₀s, hR₀s⟩ := hp_s.2.2 T sigma
  obtain ⟨ψ0, hψ0⟩ := spaceRep_space_iso R₀s R₀
  have hR₀_surj : HoldsViaSome @Surjective R₀.toBase :=
    holdsViaSome_of_iso_over ψ0 hψ0 hR₀s
  obtain ⟨cell, hcell⟩ := HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hsqC
  let Lift : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack pr1 s) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} pr1 s sigma a cell
  let fstPr : StackInGroupoids.Hom (twoFibreProductStack pr1 s) (twoFibreProductStack q a) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pr1 s
  let eCell : (show (schemeStack T).toSchPseudofunctor ⟶
      (twoFibreProductStack q a).toSchPseudofunctor from sigma) ≅ Lift.vcomp fstPr :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} pr1 s sigma a cell).symm
  let r : StackInGroupoids.Hom (schemeStack U) X := p.vcomp pr1
  let MR : StackInGroupoids.Hom (twoFibreProductStack p sigma) (twoFibreProductStack p fstPr) :=
    TauCeti.Stack.twoFiberProduct.mapRight (α := p) (κ := Lift) (e := eCell)
  let PB : StackInGroupoids.Hom (twoFibreProductStack p fstPr) (twoFibreProductStack r s) :=
    TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} (α := pr1) (β := s) (γ := p)
  let SW : StackInGroupoids.Hom (twoFibreProductStack r s) (twoFibreProductStack s r) :=
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (α := r) (β := s)
  let Φ : StackInGroupoids.Hom (twoFibreProductStack p sigma) (twoFibreProductStack s r) :=
    MR.vcomp (PB.vcomp SW)
  have hMRfib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack p sigma) (Y := twoFibreProductStack p fstPr) MR := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff MR).mpr fun T0 => ?_
    have : (Lift.app ⟨op T0⟩).toFunctor.IsEquivalence := hcell (op T0)
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app
      (α := p) (κ := Lift) (e := eCell) ⟨op T0⟩
  have hPBfib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack p fstPr) (Y := twoFibreProductStack r s) PB :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff PB).mpr fun T0 =>
      TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app
        (α := pr1) (β := s) (γ := p) ⟨op T0⟩
  have hSWfib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack r s) (Y := twoFibreProductStack s r) SW :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff SW).mpr fun T0 =>
      TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app (α := r) (β := s) ⟨op T0⟩
  have hΦfib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack p sigma) (Y := twoFibreProductStack s r) Φ :=
    hMRfib.comp (hPBfib.comp hSWfib)
  have hΦsnd : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : CategoricalPullback (p.app ⟨b⟩).toFunctor (sigma.app ⟨b⟩).toFunctor),
      ((Φ.app ⟨b⟩).toFunctor.obj y).snd = y.fst := by
    intro b y
    let z1 := (MR.app ⟨b⟩).toFunctor.obj y
    let z2 := (PB.app ⟨b⟩).toFunctor.obj z1
    let z3 := (SW.app ⟨b⟩).toFunctor.obj z2
    have hΦobj : (Φ.app ⟨b⟩).toFunctor.obj y = z3 := rfl
    rw [hΦobj]
    have hSW : z3.snd = z2.fst := by
      let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} (α := r) (β := s)) ⟨b⟩)
      exact ULift.ext (Discrete.ext (Discrete.eq_of_hom (show z3.snd ⟶ z2.fst from (e.app z2).hom)))
    have hPB : z2.fst = z1.fst := rfl
    have hMR : z1.fst = y.fst := by
      let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} (α := p) (β' := sigma)
          (β := fstPr) (κ := Lift) (e := eCell)) ⟨b⟩)
      exact ULift.ext (Discrete.ext (Discrete.eq_of_hom (show z1.fst ⟶ y.fst from (e.app y).hom)))
    exact hSW.trans (hPB.trans hMR)
  let R'' : SpaceRep s r :=
    { space := R₀.space
      isAlgebraicSpace := R₀.isAlgebraicSpace
      equiv := fun b => R₀.equiv b ⋙ (Φ.app ⟨b⟩).toFunctor
      isEquivalence := fun b => by
        have : (R₀.equiv b).IsEquivalence := R₀.isEquivalence b
        have : (Φ.app ⟨b⟩).toFunctor.IsEquivalence :=
          (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ).mp hΦfib b.unop
        exact Functor.isEquivalence_trans _ _
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R₀.naturality u) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R₀.equiv b) (Cat.Hom.toNatIso (Φ.naturality u.toLoc)) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R''.toBase ≫ yoneda.map uT = R₀.toBase := by
    subst huT
    ext b x
    let F : (schemeStack U).toSchPseudofunctor.StrongTrans
        (schemeStack T).toSchPseudofunctor :=
      p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q a)
    let y : CategoricalPullback (p.app ⟨b⟩).toFunctor (sigma.app ⟨b⟩).toFunctor :=
      (R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨x⟩⟩)
    let k : b.unop ⟶ U := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b y.fst
    have hyfst : (⟨⟨k⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U))) = y.fst :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).left_inv y.fst
    have hydef : R₀.objOf x = y := by rw [SpaceRep.objOf_eq]
    have hR0 : R₀.toBase.app b x =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b y.snd := by
      rw [SpaceRep.toBase_app, hydef]
    have hR'' : R''.toBase.app b x =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
          ((Φ.app ⟨b⟩).toFunctor.obj y).snd := by
      rw [SpaceRep.toBase_app]
      have hxobj : R''.objOf x = (Φ.app ⟨b⟩).toFunctor.obj y := by
        rw [SpaceRep.objOf_eq]; rfl
      rw [hxobj]
    have hk : R''.toBase.app b x = k := by rw [hR'', hΦsnd]
    change (yoneda.map (yoneda.preimage (homOfStrongTrans F))).app b (R''.toBase.app b x) =
      R₀.toBase.app b x
    rw [hk, hR0, yoneda.map_preimage, homOfStrongTrans_app]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
        ((F.app ⟨b⟩).toFunctor.obj (⟨⟨k⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U)))) =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b y.snd
    apply Pseudofunctor.ofPresheaf.eq_of_hom
    have hm := y.iso.hom.snd
    rw [← hyfst] at hm
    exact hm
  have : IsIso fst := hfst
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso R'' R
  have h1 : φ.hom ≫ R.toBase ≫ yoneda.map uT = R₀.toBase := by
    rw [← Category.assoc, hφ, htoBase]
  have hsqw : fst ≫ R.toBase = yoneda.map j := by simpa using hsq.w
  have hcomp_eq : (asIso fst).symm.hom ≫ yoneda.map (j ≫ uT) =
      R.toBase ≫ yoneda.map uT := by
    change CategoryTheory.inv fst ≫ yoneda.map (j ≫ uT) = R.toBase ≫ yoneda.map uT
    calc CategoryTheory.inv fst ≫ yoneda.map (j ≫ uT)
        = CategoryTheory.inv fst ≫ yoneda.map j ≫ yoneda.map uT := by
          rw [yoneda.map_comp]
      _ = CategoryTheory.inv fst ≫ (fst ≫ R.toBase) ≫ yoneda.map uT := by rw [hsqw]
      _ = (CategoryTheory.inv fst ≫ fst) ≫ R.toBase ≫ yoneda.map uT := by
          simp only [Category.assoc]
      _ = R.toBase ≫ yoneda.map uT := by
          rw [CategoryTheory.IsIso.inv_hom_id, Category.id_comp]
  have h3e : HoldsViaSome @Etale (yoneda.map (j ≫ uT)) :=
    holdsViaSome_of_iso_over (P := @Etale) (asIso fst).symm hcomp_eq
      (holdsViaSome_of_iso_over φ (by simpa only [Category.assoc] using h1) hR₀)
  have h3s : HoldsViaSome @Surjective (yoneda.map (j ≫ uT)) :=
    holdsViaSome_of_iso_over (P := @Surjective) (asIso fst).symm hcomp_eq
      (holdsViaSome_of_iso_over φ (by simpa only [Category.assoc] using h1) hR₀_surj)
  refine ⟨(holdsViaSome_etale_iff_schemePullback.1 (j ≫ uT)).mp h3e, ?_⟩
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (yoneda.map (j ≫ uT))).mp h3s
  have heq : yoneda.preimage (π.a ≫ yoneda.map (j ≫ uT)) = yoneda.preimage π.a ≫ (j ≫ uT) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_comp (yoneda.preimage π.a) (j ≫ uT), yoneda.map_preimage]
  rw [heq] at hπ
  have : Surjective (yoneda.preimage π.a ≫ (j ≫ uT)) := hπ
  exact ⟨Function.Surjective.of_comp (g := (yoneda.preimage π.a).base)
    (AlgebraicGeometry.Surjective.surj (f := yoneda.preimage π.a ≫ (j ≫ uT)))⟩

/-- Full stack chart data for the section case (with 2-isomorphism `Gamma : s ≫ q ≅ id` and
without an external `hlft` hypothesis): given a smooth atlas `a` of `Y` and an étale surjective
chart `p : h_U ⟶ X ×_Y a.U`, the map `uT : U ⟶ a.U` is flat, locally of finite type/presentation,
of pure relative dimension one, and the pullback `j : W ↪ U` of `s` along `r : h_U ⟶ X` is a
closed immersion with `j ≫ uT` étale surjective, landing in `uT.smoothLocus`, fitting in a
2-Cartesian square over `s`, and locally cut out by a single regular element. -/
theorem section_case_stack_chart_smooth_locus_iso
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X)
    (Gamma : (show Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from s.left.vcomp q.left) ≅
      Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (a : SmoothAtlas Y.X.toSchPseudofunctor)
    (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack q.left a.map))
    (hp_e : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hp_s : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    let uT : U ⟶ a.U :=
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj a.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left a.map)))
    let r : StackInGroupoids.Hom (schemeStack U) X.X :=
      p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left a.map)
    IsLocallyNoetherian a.U ∧
    Flat uT ∧ PureRelativeDimension 1 uT ∧ LocallyOfFiniteType uT ∧
    ∃ (hLFP : LocallyOfFinitePresentation uT) (W : Scheme.{u}) (j : W ⟶ U),
      AlgebraicGeometry.IsClosedImmersion j ∧
      Etale (j ≫ uT) ∧
      Surjective (j ≫ uT) ∧
      (∀ w : W, j w ∈ @Scheme.Hom.smoothLocus _ _ uT hLFP) ∧
      (∃ b : StackInGroupoids.Hom (schemeStack W) Y.X,
        IsTwoCartesian b (schemeStackMap j) s.left r) ∧
      (∀ w : W, ∃ U0 : U.affineOpens, j w ∈ (U0 : U.Opens) ∧
        ∃ f : Γ(U, U0), RingTheory.Sequence.IsRegular Γ(U, U0) [f] ∧
          Ideal.span {f} = j.ker.ideal U0) := by
  classical
  obtain ⟨h_ci, -, hsAll⟩ := (isStackRegularClosedImmersionOfCodimension_iff 1 s.left).mp hs
  let uT : U ⟶ a.U :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj a.U)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left a.map)))
  let r : StackInGroupoids.Hom (schemeStack U) X.X :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left a.map)
  have hNoeth : IsLocallyNoetherian a.U :=
    isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hY.2.2 a
  have : IsLocallyNoetherian a.U := hNoeth
  -- Discharge `LocallyOfFiniteType uT` via `stackBaseChange_locallyOfFiniteType`.
  have hXlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X := by
    obtain ⟨halg, A, -, hlft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hX.2.2
    exact (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff X).mpr ⟨halg, A, hlft⟩
  let 𝒲over : StackOver a.U :=
    ⟨twoFibreProductStack q.left a.map, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.map⟩
  have hWover : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒲over :=
    stackBaseChange_locallyOfFiniteType q hXlft hY.1.isAlgebraicStack a.map
  obtain ⟨hWalg, A1, hlft1⟩ :=
    (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff 𝒲over).mp hWover
  have hpSm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨h1, h2, h3⟩ := hp_e
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T t
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  let A2 : SmoothAtlas 𝒲over.X.toSchPseudofunctor := ⟨U, p, hpSm, hp_s⟩
  have hlft2 := finite_type_atlas_lft_transfer 𝒲over hWalg A1 A2 hlft1
  have huT_eq : 𝒲over.atlasStr A2 = uT := by
    apply Functor.map_injective yoneda
    show yoneda.map (𝒲over.atlasStr A2) = yoneda.map uT
    rw [show yoneda.map uT = homOfStrongTrans
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.map)) from
        yoneda.map_preimage _]
    ext V k
    let φ := homOfStrongTrans (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.map))
    change k ≫ φ.app (Opposite.op U) (𝟙 U) = φ.app V k
    have hnat := NatTrans.naturality_apply φ k.op (𝟙 U)
    have hid : (yoneda.obj U).map k.op (𝟙 U) = k := Category.comp_id k
    rw [hid] at hnat
    exact hnat.symm
  have hLft : LocallyOfFiniteType uT := huT_eq ▸ hlft2
  have hLFP : LocallyOfFinitePresentation uT :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hLft
  have hFlat : Flat uT := hq a.U a.map U p hp_e hp_s
  have hPure : PureRelativeDimension 1 uT := (hpure a.U a.map).2 U p hp_e hp_s
  obtain ⟨R, hR⟩ := h_ci.2.2 U r
  let W : Scheme.{u} := hR.1.pullback (𝟙 (yoneda.obj U))
  let j : W ⟶ U := hR.1.snd (𝟙 (yoneda.obj U))
  let fst : yoneda.obj W ⟶ R.space := hR.1.fst (𝟙 (yoneda.obj U))
  have hsq : IsPullback fst (yoneda.map j) R.toBase (𝟙 (yoneda.obj U)) :=
    hR.1.isPullback (𝟙 (yoneda.obj U))
  have hj_ci : AlgebraicGeometry.IsClosedImmersion j := hR.2 (𝟙 (yoneda.obj U)) fst j hsq
  have hfst : IsIso fst := hsq.isIso_fst_of_isIso inferInstance
  obtain ⟨hv_et, hv_surj⟩ :=
    section_case_pullback_etale_surjective_iso q.left s.left Gamma a.map p hp_e hp_s
      uT rfl R hfst hsq
  have hg_sm : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left a.map) :=
    twoFiberProductFst_isRepresentableWith_gen q.left a.map X.X.isGroupoid
      (schemeStack a.U).isGroupoid a.isSmooth
  have hg_su : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left a.map) :=
    twoFiberProductFst_isRepresentableWith_gen q.left a.map X.X.isGroupoid
      (schemeStack a.U).isGroupoid a.isSurjective
  have hr_sm : IsRepresentableWith (HoldsViaSome @Smooth) r :=
    compositionRepresentableEtaleSmooth p _ hp_e hg_sm
  have hr_su : IsRepresentableWith (HoldsViaSome @Surjective) r :=
    compositionRepresentableSurjective p _ hp_e hp_s hg_su
  let a' : SmoothAtlas X.X.toSchPseudofunctor := ⟨U, r, hr_sm, hr_su⟩
  have hh₀ : yoneda.preimage ((@asIso _ _ _ _ fst hfst).hom ≫ R.toBase) = j := by
    rw [show (@asIso _ _ _ _ fst hfst).hom = fst from rfl, hsq.w, Category.comp_id]
    exact yoneda.preimage_map j
  have htc := spaceRep_isTwoCartesian s.left r R (@asIso _ _ _ _ fst hfst)
  rw [hh₀] at htc
  let b : StackInGroupoids.Hom (schemeStack W) Y.X :=
    (HodgeAtoms.Stack.ofPresheafHom (@asIso _ _ _ _ fst hfst).hom :
      (schemeStack W).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) ≫
      R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} s.left r
  have hsquare : IsTwoCartesian b (schemeStackMap j) s.left r := htc
  have : AlgebraicGeometry.IsClosedImmersion j := hj_ci
  have : Flat uT := hFlat
  have : LocallyOfFinitePresentation uT := hLFP
  have : PureRelativeDimension 1 uT := hPure
  have : Etale (j ≫ uT) := hv_et
  have hreg : ∀ w : W, ∃ U0 : U.affineOpens, j w ∈ (U0 : U.Opens) ∧
      ∃ f : Γ(U, U0), RingTheory.Sequence.IsRegular Γ(U, U0) [f] ∧
        Ideal.span {f} = j.ker.ideal U0 := by
    obtain ⟨_, hz⟩ := hsAll a' W j b hsquare
    intro w
    obtain ⟨V, rs, hmem, hlen, hregseq, hideal⟩ := hz w
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨V, hmem, f, hregseq, by rw [← Ideal.ofList_singleton]; exact hideal⟩
  have hsmooth : ∀ w : W, j w ∈ uT.smoothLocus :=
    scheme_smoothLocus_of_etale_baseChange_section uT j hreg
  exact ⟨hNoeth, hFlat, hPure, hLft, hLFP, W, j, hj_ci, hv_et, hv_surj, hsmooth, ⟨b, hsquare⟩, hreg⟩

end HodgeAtoms.Stack
