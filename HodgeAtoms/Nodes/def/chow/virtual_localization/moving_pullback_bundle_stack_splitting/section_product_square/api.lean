module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_cell
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».section_elements_precomp
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift.api
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
import all HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
import all HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_laws
import all HodgeAtoms.Nodes.«def».section_elements_precomp

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

variable {k : Type u} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
variable (hM : IsSeparatedDMFiniteType M)
variable {r s : ℕ}
variable {E₁ : StackFiniteLocallyFreeModule M.X} {E₂ : StackFiniteLocallyFreeModule M.X}
variable {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 r E₁}
variable {V₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s E₂}
variable {V₁₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r + s)
  (stackFiniteLocallyFree_biprod E₁ E₂)}

/-- The first projection square of the biproduct total space is 2-Cartesian. -/
theorem sectionProductFirstSquare :
    IsTwoCartesian (sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left
      (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left
      (bundleProj hM.1 V₁).left (bundleProj hM.1 V₂).left := by
  let X := M.X.toSchPseudofunctor
  let D := X.CoGrothendieckᵒᵖ
  let F₁ : D ⥤ Type u :=
    (bundleSectionSheaf M.X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat
  let F₂ : D ⥤ Type u :=
    (bundleSectionSheaf M.X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat
  let F₁₂ : D ⥤ Type u :=
    (bundleSectionSheaf M.X (stackFiniteLocallyFree_biprod E₁ E₂)).obj ⋙
      CategoryTheory.forget AddCommGrpCat
  let P₁ := CategoryTheory.Pseudofunctor.ofPresheaf.{u+1} F₁
  let P₂ := CategoryTheory.Pseudofunctor.ofPresheaf.{u+1} F₂
  let P₁₂ := CategoryTheory.Pseudofunctor.ofPresheaf.{u+1} F₁₂
  let TV12 : V₁₂.total.toSchPseudofunctor.CoGrothendieck ⥤ P₁₂.CoGrothendieck :=
    totalStackComparison P₁₂
  have hTV12 : TV12.IsEquivalence := totalStackComparison_isEquivalence P₁₂
  let proj12 : V₁₂.total.toSchPseudofunctor ⟶ X :=
    (bundleProj hM.1 V₁₂).left
  have hTV12over : TV12 ⋙ Pseudofunctor.CoGrothendieck.forget P₁₂ =
      Pseudofunctor.CoGrothendieck.map proj12 := by
    exact totalStackComparison_over P₁₂
  let objOfD : ∀ (d : D), F₁₂.obj d →
      V₁₂.total.toSchPseudofunctor.CoGrothendieck := fun d u =>
    match d with
    | op z => ⟨z.base, ⟨z.fiber, ULift.up.{u+1, u} (Discrete.mk u)⟩⟩
  let phi : ∀ (d : D), F₁₂.obj d → F₁₂.obj d := fun d u =>
    match d with
    | op z =>
      V₁₂.universal.1 (op (⟨z.base, ⟨z.fiber, ULift.up.{u+1, u} (Discrete.mk u)⟩⟩ :
        V₁₂.total.toSchPseudofunctor.CoGrothendieck))
  have hphi_nat : ∀ {d₁ d₂ : D} (f : d₁ ⟶ d₂) (u : F₁₂.obj d₁),
      phi d₂ (F₁₂.map f u) = F₁₂.map f (phi d₁ u) := by
    intro d₁ d₂ f u
    have : TV12.IsEquivalence := hTV12
    cases d₁ with
    | op z₁ =>
      cases d₂ with
      | op z₂ =>
        rcases z₁ with ⟨S₁, x₁⟩
        rcases z₂ with ⟨S₂, x₂⟩
        let Z₁ : X.CoGrothendieck := ⟨S₁, x₁⟩
        let Z₂ : X.CoGrothendieck := ⟨S₂, x₂⟩
        let z₁' : V₁₂.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨Z₁.base, ⟨Z₁.fiber, ULift.up.{u+1, u} (Discrete.mk u)⟩⟩
        let z₂' : V₁₂.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨Z₂.base, ⟨Z₂.fiber, ULift.up.{u+1, u} (Discrete.mk (F₁₂.map f u))⟩⟩
        have hzp₁ : TV12.obj z₁' =
            (⟨Z₁, ULift.up.{u+1, u} (Discrete.mk u)⟩ : P₁₂.CoGrothendieck) := rfl
        have hzp₂ : TV12.obj z₂' =
            (⟨Z₂, ULift.up.{u+1, u} (Discrete.mk (F₁₂.map f u))⟩ :
              P₁₂.CoGrothendieck) := rfl
        let p₁ : P₁₂.CoGrothendieck := ⟨Z₁, ULift.up.{u+1, u} (Discrete.mk u)⟩
        let p₂ : P₁₂.CoGrothendieck :=
          ⟨Z₂, ULift.up.{u+1, u} (Discrete.mk (F₁₂.map f u))⟩
        let kP : TV12.obj z₂' ⟶ TV12.obj z₁' :=
          ⟨f.unop, by
            change ULift.up.{u+1, u} (Discrete.mk (F₁₂.map f u)) ⟶
              (P₁₂.map (f.unop).op.toLoc).toFunctor.obj
                (ULift.up.{u+1, u} (Discrete.mk u))
            simp only [P₁₂, Quiver.Hom.op_unop]
            exact eqToHom rfl⟩
        obtain ⟨h, hh⟩ := TV12.map_surjective kP
        have hproj : (Pseudofunctor.CoGrothendieck.map proj12).map h = f.unop := by
          have h1 := (Functor.congr_hom hTV12over h).symm
          simp only [Functor.comp_map] at h1
          rw [hh] at h1
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h1
          simpa [kP] using h1
        have hsec := Functor.sections_property V₁₂.universal (Quiver.Hom.op h)
        have hproj_op :
            (Pseudofunctor.CoGrothendieck.map proj12).op.map (Quiver.Hom.op h) = f := by
          change ((Pseudofunctor.CoGrothendieck.map proj12).map h).op = f
          rw [hproj]
          rfl
        have hgoal : phi (op Z₂) (F₁₂.map f u) =
            F₁₂.map ((Pseudofunctor.CoGrothendieck.map proj12).op.map
              (Quiver.Hom.op h)) (phi (op Z₁) u) := by
          change V₁₂.universal.1 (op z₂') =
            F₁₂.map ((Pseudofunctor.CoGrothendieck.map proj12).op.map
              (Quiver.Hom.op h)) (V₁₂.universal.1 (op z₁'))
          exact hsec.symm
        rw [hproj_op] at hgoal
        exact hgoal
  let projFun : V₁₂.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ D :=
    (Pseudofunctor.CoGrothendieck.map proj12).op
  let Fs := sectionElementsPrecomp projFun F₁₂ V₁₂.universal
  have hFs : Fs.IsEquivalence := V₁₂.represents
  let secOfY : ∀ y : V₁₂.total.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      F₁₂.obj (projFun.obj y) := by
    intro y
    cases y with
    | op z =>
      rcases z with ⟨S, v⟩
      rcases v with ⟨x, u⟩
      rcases u with ⟨⟨s⟩⟩
      exact s
  have hphi_sec : ∀ y : V₁₂.total.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      phi (projFun.obj y) (secOfY y) = V₁₂.universal.1 y := by
    intro y
    cases y with
    | op z =>
      rcases z with ⟨S, v⟩
      rcases v with ⟨x, u⟩
      rcases u with ⟨⟨s⟩⟩
      rfl
  have hhom_fiber : ∀ {z : X.CoGrothendieck} {u v : F₁₂.obj (op z)}
      (k : (⟨z, ULift.up.{u+1, u} (Discrete.mk u)⟩ : P₁₂.CoGrothendieck) ⟶
        ⟨z, ULift.up.{u+1, u} (Discrete.mk v)⟩),
      k.base = 𝟙 z → u = v := by
    intro z u v k hk
    cases k with
    | mk base fib =>
      dsimp only at hk
      subst hk
      have h := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom fib
      -- h compares underlying elements
      simpa [P₁₂, CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv,
        CategoryTheory.Pseudofunctor.ofPresheaf_map_obj, F₁₂.map_id] using h
  have hphi_bij : ∀ d : D, Function.Bijective (phi d) := by
    intro d
    constructor
    · intro u₁ u₂ hφ
      cases d with
      | op z =>
        have : Fs.IsEquivalence := hFs
        let y₁ : V₁₂.total.toSchPseudofunctor.CoGrothendieckᵒᵖ :=
          op (objOfD (op z) u₁)
        let y₂ : V₁₂.total.toSchPseudofunctor.CoGrothendieckᵒᵖ :=
          op (objOfD (op z) u₂)
        let eHom : Fs.obj y₁ ⟶ Fs.obj y₂ :=
          Functor.Elements.homMk (𝟙 (op z)) (by
            change F₁₂.map (𝟙 (op z)) (V₁₂.universal.1 y₁) = V₁₂.universal.1 y₂
            have hv₁ : V₁₂.universal.1 y₁ = phi (op z) u₁ := rfl
            have hv₂ : V₁₂.universal.1 y₂ = phi (op z) u₂ := rfl
            rw [hv₁, hv₂, hφ]
            simp)
        obtain ⟨h, hh⟩ := Fs.map_surjective eHom
        have hbase : projFun.map h = 𝟙 (op z) := by
          have hh2 := congrArg Functor.Elements.Hom.hom hh
          dsimp [Fs, sectionElementsPrecomp, Functor.Elements.precomp,
            projFun, eHom] at hh2
          exact hh2
        have hmap : (Pseudofunctor.CoGrothendieck.map proj12).map h.unop = 𝟙 z := by
          have h3 := congrArg Quiver.Hom.unop hbase
          simpa [projFun] using h3
        let kTV : TV12.obj (objOfD (op z) u₂) ⟶ TV12.obj (objOfD (op z) u₁) :=
          TV12.map h.unop
        have hkbase : kTV.base = 𝟙 z := by
          have h4 := (Functor.congr_hom hTV12over h.unop).symm
          simp only [Functor.comp_map] at h4
          rw [hmap] at h4
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h4
          simpa [kTV] using h4.symm
        have hTVobj₂ : TV12.obj (objOfD (op z) u₂) =
            (⟨z, ULift.up.{u+1, u} (Discrete.mk u₂)⟩ : P₁₂.CoGrothendieck) := rfl
        have hTVobj₁ : TV12.obj (objOfD (op z) u₁) =
            (⟨z, ULift.up.{u+1, u} (Discrete.mk u₁)⟩ : P₁₂.CoGrothendieck) := rfl
        let k' : (⟨z, ULift.up.{u+1, u} (Discrete.mk u₂)⟩ : P₁₂.CoGrothendieck) ⟶
            ⟨z, ULift.up.{u+1, u} (Discrete.mk u₁)⟩ := by
          rw [← hTVobj₂, ← hTVobj₁]
          exact kTV
        have hk'base : k'.base = 𝟙 z := by
          simpa [k'] using hkbase
        exact (hhom_fiber k' hk'base).symm
    · intro t
      cases d with
      | op z =>
        have : Fs.IsEquivalence := hFs
        let e0 : F₁₂.Elements := F₁₂.elementsMk (op z) t
        let y : V₁₂.total.toSchPseudofunctor.CoGrothendieckᵒᵖ := Fs.objPreimage e0
        let α : Fs.obj y ≅ e0 := Fs.objObjPreimageIso e0
        let d' : D := projFun.obj y
        let u : F₁₂.obj d' := secOfY y
        let f : d' ⟶ op z := α.hom.hom
        have hmapval : F₁₂.map f (V₁₂.universal.1 y) = t := by
          have h := α.hom.map_val
          have hval : (Fs.obj y).val = V₁₂.universal.1 y := rfl
          rw [hval] at h
          exact h
        refine ⟨F₁₂.map f u, ?_⟩
        have hnat := hphi_nat f u
        have hphi_y : phi d' u = V₁₂.universal.1 y := hphi_sec y
        rw [hnat, hphi_y, hmapval]
  refine isTwoCartesian_of_lift_isEquivalence _ _ _ _
    (eqToIso (sectionProductFirstSquare_cell
      (V₁ := V₁) (V₂ := V₂) (V₁₂ := V₁₂) hM)) ?_
  intro b
  cases b with
  | op T =>
    rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
    let XT := X.obj ⟨op T⟩
    let V12T := V₁₂.total.toSchPseudofunctor.obj ⟨op T⟩
    let V1T := V₁.total.toSchPseudofunctor.obj ⟨op T⟩
    let V2T := V₂.total.toSchPseudofunctor.obj ⟨op T⟩
    let aT : V12T ⥤ V1T :=
      ((sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left.app ⟨op T⟩).toFunctor
    let bT : V12T ⥤ V2T :=
      ((sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left.app ⟨op T⟩).toFunctor
    let proj1T : V1T ⥤ XT :=
      ((bundleProj hM.1 V₁).left.app ⟨op T⟩).toFunctor
    let proj2T : V2T ⥤ XT :=
      ((bundleProj hM.1 V₂).left.app ⟨op T⟩).toFunctor
    let Lfun := TauCeti.Stack.twoFiberProduct.liftApp.{u+1, u}
      ((bundleProj hM.1 V₁).left) ((bundleProj hM.1 V₂).left)
      ((sectionProductFst hM).left) ((sectionProductSnd hM).left)
      (eqToIso (sectionProductFirstSquare_cell
        (V₁ := V₁) (V₂ := V₂) (V₁₂ := V₁₂) hM)) ⟨op T⟩
    change Lfun.IsEquivalence
    have hlift_iso : ∀ k : V12T,
        (TauCeti.Stack.twoFiberProduct.liftIso.{u+1, u}
          ((bundleProj hM.1 V₁).left) ((bundleProj hM.1 V₂).left)
          ((sectionProductFst hM).left) ((sectionProductSnd hM).left)
          (eqToIso (sectionProductFirstSquare_cell
            (V₁ := V₁) (V₂ := V₂) (V₁₂ := V₁₂) hM))
          ⟨op T⟩ k).hom = 𝟙 (proj1T.obj (aT.obj k)) := by
      intro k
      rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
      rw [CategoryTheory.eqToIso.hom]
      rw [Pseudofunctor.StrongTrans.eqToHom_as_app]
      rw [CategoryTheory.Cat.eqToHom_app]
      rw [eqToHom_refl]
      rfl
    obtain ⟨eBip, heBip_fst, heBip_snd, heBip_nat, heBip_inv_nat⟩ :=
      stackFiniteLocallyFree_biprod_sections_equiv (Z := M.X) E₁ E₂
    have hL_iso : ∀ k : V12T,
        (Lfun.obj k).iso.hom = 𝟙 (proj1T.obj (aT.obj k)) := by
      intro k
      exact hlift_iso k
    refine { faithful := ?_, full := ?_, essSurj := ?_ }
    · refine ⟨fun {k k'} f g hfg => ?_⟩
      have hfst : aT.map f = aT.map g :=
        congrArg Limits.CategoricalPullback.Hom.fst hfg
      have hbase : f.base = g.base := congrArg proj1T.map hfst
      refine Pseudofunctor.CoGrothendieck.Hom.ext f g hbase ?_
      exact HodgeAtoms.uliftDiscrete_hom_subsingleton _ _
    · refine ⟨fun {k k'} G => ?_⟩
      let g₁ : aT.obj k ⟶ aT.obj k' := G.fst
      let g₂ : bT.obj k ⟶ bT.obj k' := G.snd
      have hbase : g₁.base = g₂.base := by
        have hw := G.w
        change proj1T.map g₁ ≫ (Lfun.obj k').iso.hom =
          (Lfun.obj k).iso.hom ≫ proj2T.map g₂ at hw
        rw [hL_iso k', hL_iso k] at hw
        rw [Category.comp_id] at hw
        exact hw.trans (Category.id_comp (proj2T.map g₂))
      let h : k.base ⟶ k'.base := g₁.base
      let dk : D := op ((ι X T).obj k.base)
      let dk' : D := op ((ι X T).obj k'.base)
      let uk : F₁₂.obj dk := k.fiber.down.as
      let uk' : F₁₂.obj dk' := k'.fiber.down.as
      let fshift : dk' ⟶ dk := ((ι X T).map h).op
      have hfib1 : (stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app dk (phi dk uk) =
          F₁.map fshift
            ((stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app dk' (phi dk' uk')) := by
        exact Discrete.eq_of_hom g₁.fiber
      have hfib2 : (stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app dk (phi dk uk) =
          F₂.map fshift
            ((stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app dk' (phi dk' uk')) := by
        have hh : (stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app dk (phi dk uk) =
            F₂.map ((ι X T).map g₂.base).op
              ((stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app dk' (phi dk' uk')) :=
          Discrete.eq_of_hom g₂.fiber
        rw [← hbase] at hh
        exact hh
      have heq : eBip dk (phi dk uk) = eBip dk (F₁₂.map fshift (phi dk' uk')) := by
        apply Prod.ext
        · calc (eBip dk (phi dk uk)).1
            = (stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app dk (phi dk uk) :=
                heBip_fst dk (phi dk uk)
            _ = F₁.map fshift
                  ((stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app dk' (phi dk' uk')) :=
                hfib1
            _ = F₁.map fshift ((eBip dk' (phi dk' uk')).1) := by
                rw [heBip_fst dk' (phi dk' uk')]
            _ = (eBip dk (F₁₂.map fshift (phi dk' uk'))).1 := by
                have hnat := congrArg Prod.fst (heBip_nat fshift (phi dk' uk'))
                exact hnat.symm
        · calc (eBip dk (phi dk uk)).2
            = (stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app dk (phi dk uk) :=
                heBip_snd dk (phi dk uk)
            _ = F₂.map fshift
                  ((stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app dk' (phi dk' uk')) :=
                hfib2
            _ = F₂.map fshift ((eBip dk' (phi dk' uk')).2) := by
                rw [heBip_snd dk' (phi dk' uk')]
            _ = (eBip dk (F₁₂.map fshift (phi dk' uk'))).2 := by
                have hnat := congrArg Prod.snd (heBip_nat fshift (phi dk' uk'))
                exact hnat.symm
      have hφeq : phi dk uk = F₁₂.map fshift (phi dk' uk') :=
        (eBip dk).injective heq
      have hsec : uk = F₁₂.map fshift uk' := by
        apply (hphi_bij dk).1
        rw [hphi_nat fshift uk']
        exact hφeq
      let fMor : k ⟶ k' := ⟨h, eqToHom (ULift.ext (Discrete.ext hsec))⟩
      have hmap_eq : Lfun.map fMor = G := by
        apply Limits.CategoricalPullback.hom_ext
        · refine Pseudofunctor.CoGrothendieck.Hom.ext
            (Lfun.map fMor).fst G.fst ?_ ?_
          · rfl
          · exact HodgeAtoms.uliftDiscrete_hom_subsingleton _ _
        · refine Pseudofunctor.CoGrothendieck.Hom.ext
            (Lfun.map fMor).snd G.snd ?_ ?_
          · exact hbase
          · exact HodgeAtoms.uliftDiscrete_hom_subsingleton _ _
      exact ⟨fMor, hmap_eq⟩
    · refine ⟨fun Y => ?_⟩
      let d := op ((ι X T).obj Y.fst.base)
      let a : F₁.obj d := Y.fst.fiber.down.as
      let c : F₂.obj d := F₂.map ((ι X T).map Y.iso.hom).op Y.snd.fiber.down.as
      obtain ⟨u, hu⟩ := (hphi_bij d).2 ((eBip d).symm (a, c))
      let k : V12T := ⟨Y.fst.base, ULift.up.{u+1, u} (Discrete.mk u)⟩
      have hpair : eBip d (phi d u) = (a, c) := by
        rw [hu, Equiv.apply_symm_apply]
      have h₁ : (stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app d (phi d u) = a :=
        (heBip_fst d _).symm.trans (congrArg Prod.fst hpair)
      have h₂ : (stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app d (phi d u) = c :=
        (heBip_snd d _).symm.trans (congrArg Prod.snd hpair)
      have hid : a = F₁.map ((ι X T).map (𝟙 Y.fst.base)).op a := by
        rw [(ι X T).map_id, CategoryTheory.op_id, F₁.map_id]
        rfl
      let m₁ : aT.obj k ⟶ Y.fst :=
        ⟨𝟙 Y.fst.base, eqToHom (ULift.ext (Discrete.ext (h₁.trans hid)))⟩
      let m₂ : bT.obj k ⟶ Y.snd :=
        ⟨Y.iso.hom, eqToHom (ULift.ext (Discrete.ext h₂))⟩
      refine ⟨k, ⟨Limits.CategoricalPullback.mkIso (asIso m₁) (asIso m₂) ?_⟩⟩
      rw [hL_iso k]
      change 𝟙 _ ≫ Y.iso.hom = 𝟙 _ ≫ Y.iso.hom
      rfl

end HodgeAtoms.Stack
