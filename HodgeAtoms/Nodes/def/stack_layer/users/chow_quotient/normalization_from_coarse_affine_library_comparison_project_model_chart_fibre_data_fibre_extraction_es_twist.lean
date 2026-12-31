module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.CategoryTheory.TwoFibreProduct.Fibres
import StacksFrontier.Deformation.ArtinCriteria.RimSchlessingerEquivalenceOver
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An equivalence over `B` between the restriction of the scheme stack of `U` and the scheme stack of `U` over `B` is, on underlying scheme maps, postcomposition with a fixed isomorphism `σ` of the site object of `U`: this is the automorphism of the represented fibred category read through its universal object. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction_es_twist"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_es_twist
    (K : Type u) [Field K]
    (U : Scheme.{u}) (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K))) (hBU : B.Contains U)
    (eS : Stacks.StacksRepresentableCFG.EquivalenceOver
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)
      ((Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p)) :
    ∃ σ : Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU,
      IsIso σ ∧
      ∀ z : StacksBridge.ToBigFppfObj B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩,
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            ((eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).hom) =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))) (((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm)) (z.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) := by
  classical
  -- The universal source object: `zU` over the site object of `U`, with fibre `𝟙 U`.
  let zU : StacksBridge.ToBigFppfObj B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ :=
    { base := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU
      fiber := ULift.up (Discrete.mk (𝟙 U))
      str_eq := by
        show (𝟙 U : U ⟶ U) ≫ bU = bU
        simp }
  have hzUfiber : zU.fiber.down.as = 𝟙 U := rfl
  -- Its image under `eS.hom.functor` lies over the site object; `σ` is its structure map.
  let Y := eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)
  have hY : Y.left = Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU :=
    (Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).trans
      (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)
  let σ : Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU := eqToHom hY.symm ≫ Y.hom
  have hσmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom := by
    show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom hY.symm ≫ Y.hom) = _
    rw [Functor.map_comp, eqToHom_map]
  -- Casting a scheme map along an equality of site objects is precomposition with `eqToHom`.
  have cast_hom_aux : ∀ {S T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (e : S = T)
      (g : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)),
      cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))) e) g =
        eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj e).symm) ≫ g := by
    intro S T e g
    cases e
    simp
  have cast_hom_auxU : ∀ {S T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (e : S = T)
      (g : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U),
      cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) e) g =
        eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj e).symm) ≫ g := by
    intro S T e g
    cases e
    simp
  have mpr_trans_aux : ∀ {α β γ : Type u} (h₁ : α = β) (h₂ : β = γ) (a : α),
      h₂ ▸ (h₁ ▸ a) = (h₁.trans h₂) ▸ a := by
    intro α β γ h₁ h₂ a
    cases h₁
    cases h₂
    rfl
  -- The formula for every source object `z`, by naturality along `z ⟶ zU`.
  have hA : ∀ z : StacksBridge.ToBigFppfObj B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩,
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
          ((eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).hom) =
        cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)))
          (((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm))
          (z.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) := by
    intro z
    let φz : z.base ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU :=
      Over.homMk (ObjectProperty.homMk z.fiber.down.as) (congrArg ObjectProperty.homMk z.str_eq)
    have hφzmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map φz = z.fiber.down.as := rfl
    have hfiberobj : z.fiber =
        ((((Stacks.CategoryTheory.Pseudofunctor.restrict (⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ :
            StackOver (Spec (CommRingCat.of K))).X.toSchPseudofunctor
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS))).map φz.op.toLoc).toFunctor.obj zU.fiber) := by
      show z.fiber = ULift.up (Discrete.mk (z.fiber.down.as ≫ 𝟙 U))
      simp only [Category.comp_id, Discrete.mk_as]
      rfl
    let θz : StacksBridge.ToBigFppfHom z zU := ⟨φz, eqToHom hfiberobj⟩
    let θz' : StacksBridge.toCatFiberedInGroupoidsObj B _ hS z ⟶
        StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU :=
      (StacksBridge.toCatFiberedInGroupoids_hom_eq B _ hS).symm ▸ θz
    have hθz'base : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
        ((StacksBridge.toCatFiberedInGroupoids_hom_eq B _ hS ▸ θz' : z ⟶ zU).base) =
        z.fiber.down.as := by
      have hθz'eq : (StacksBridge.toCatFiberedInGroupoids_hom_eq B _ hS ▸ θz' : z ⟶ zU) =
          θz := (mpr_trans_aux _ _ θz).trans rfl
      rw [hθz'eq]
      exact hφzmap
    have hPθ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
        (((StacksBridge.toCatFiberedInGroupoids B _ hS
            ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p).map θz') =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)) ≫ z.fiber.down.as ≫
          eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm) := by
      rw [StacksBridge.toCatFiberedInGroupoids_val_p_map, Functor.map_comp, Functor.map_comp,
        eqToHom_map, eqToHom_map, hθz'base]
    have hnat := (eqToHom eS.hom.w).naturality θz'
    simp only [Functor.comp_map, eqToHom_app] at hnat
    have hnat' := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map hnat
    simp only [Functor.map_comp, eqToHom_map] at hnat'
    rw [hPθ] at hnat'
    have hleft : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eS.hom.functor.map θz').left =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫ z.fiber.down.as ≫
          eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm.trans
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))).symm) := by
      apply (cancel_mono (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
        (Functor.congr_obj eS.hom.w
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))))).mp
      rw [← Category.assoc (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z))))
          (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) _,
        eqToHom_trans] at hnat'
      have hAD' : eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z))).trans
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) =
          eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) := by
        congr <;> first | rfl | exact Subsingleton.elim _ _ | exact HEq.rfl | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm
      have hB : eqToHom (((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm.trans
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))).symm).trans
          (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (Functor.congr_obj eS.hom.w
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)))) =
          eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm) := by
        congr <;> first | rfl | exact Subsingleton.elim _ _ | exact HEq.rfl | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm
      exact hnat'.trans (by
        calc eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                (Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z))).trans
              (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
              (z.fiber.down.as ≫ eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm))
            = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
                  (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
              (z.fiber.down.as ≫ eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm)) :=
            congrArg (fun k => k ≫ (z.fiber.down.as ≫ eqToHom ((congrArg
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm))) hAD'
          _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
                  (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
              (z.fiber.down.as ≫
                (eqToHom (((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                      (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm.trans
                    (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                      (Functor.congr_obj eS.hom.w
                        (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))).symm)) ≫
                eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                  (Functor.congr_obj eS.hom.w
                    (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))))) :=
            congrArg (fun k => eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
                  (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫ k)
              (congrArg (fun w => z.fiber.down.as ≫ w)
                (hB.symm.trans (eqToHom_trans _ _).symm))
          _ = (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
                  (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
              z.fiber.down.as ≫
              eqToHom (((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                    (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm.trans
                  (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                    (Functor.congr_obj eS.hom.w
                      (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))).symm))) ≫
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))) :=
            (Category.assoc _ _ _).symm.trans
              (congrArg (fun k => k ≫ eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                  (Functor.congr_obj eS.hom.w
                    (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))))
                (Category.assoc _ _ _).symm))
    have hBC : eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm.trans
        (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (Functor.congr_obj eS.hom.w
            (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))).symm) =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) := by
      congr <;> first | rfl | exact Subsingleton.elim _ _ | exact HEq.rfl | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm
    have hAD : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) =
        eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm)).symm) := by
      congr <;> first | rfl | exact Subsingleton.elim _ _ | exact HEq.rfl | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm | exact ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm
    rw [cast_hom_aux, hσmap, ← Over.w (eS.hom.functor.map θz'), Functor.map_comp, hleft]
    calc (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
          z.fiber.down.as ≫
          eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm.trans
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))).symm)) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eS.hom.functor.obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).hom
      = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
          (z.fiber.down.as ≫
            (eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS zU)).symm.trans
              (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
                (Functor.congr_obj eS.hom.w
                  (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))).symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eS.hom.functor.obj
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).hom)) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun k => eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫ k)
            (Category.assoc _ _ _))
      _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
          (z.fiber.down.as ≫
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eS.hom.functor.obj
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).hom)) :=
        congrArg (fun k => eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            ((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z))) ≫
          (z.fiber.down.as ≫ (k ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eS.hom.functor.obj
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).hom))) hBC
      _ = eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
              (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm)).symm) ≫
          (z.fiber.down.as ≫
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom)) :=
        congrArg (fun k => k ≫ (z.fiber.down.as ≫
          (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom))) hAD
    exact ((Functor.congr_obj eS.hom.w
      (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans
      (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm
  -- The inverse-direction object over the site object, and its scheme map `τU`.
  let U₀ : Over (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) := Over.mk (𝟙 (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
  let w₀Obj := eS.inv.functor.obj U₀
  let w₀ : StacksBridge.ToBigFppfObj B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ :=
    (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
      ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj w₀Obj
  have hw₀base : w₀.base = Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU :=
    (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS w₀Obj).symm.trans
      (Functor.congr_obj eS.inv.w U₀)
  let τU : U ⟶ U := eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hw₀base.symm) ≫
    w₀.fiber.down.as
  have hτiso : IsIso (τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) := by
    let Yw := eS.hom.functor.obj w₀Obj
    let c := eS.counitIso.hom.app U₀
    have hciso : IsIso c := NatIso.isIso_app_of_isIso eS.counitIso.hom U₀
    have hcleft : IsIso c.left := by
      haveI := hciso
      refine ⟨(asIso c).inv.left, ?_, ?_⟩
      · have h := congrArg (fun f => f.left) (IsIso.hom_inv_id c)
        simp only [Comma.comp_left, Comma.id_left] at h
        exact h
      · have h := congrArg (fun f => f.left) (IsIso.inv_hom_id c)
        simp only [Comma.comp_left, Comma.id_left] at h
        exact h
    haveI := hcleft
    have hYwhom : IsIso Yw.hom := by
      have h : Yw.hom = c.left := by
        have hw := c.w
        simp at hw
        change c.left ≫ (𝟙 (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) = _ at hw
        simp at hw
        set_option backward.isDefEq.respectTransparency false in
        exact hw.symm
      rw [h]
      exact hcleft
    haveI := hYwhom
    haveI : IsIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Yw.hom) := inferInstance
    have hobj : StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀ = w₀Obj :=
      StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj B _ hS w₀Obj
    haveI : IsIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
        ((eS.hom.functor.obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).hom)) := by
      rw [hobj]
      infer_instance
    have h1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
          ((eS.hom.functor.obj
            (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).hom) =
        eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (((Functor.congr_obj eS.hom.w
            (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).trans
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS w₀)).symm)).symm) ≫
          (w₀.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) := by
      have h := hA w₀
      rw [cast_hom_aux] at h
      exact h
      exact ((Functor.congr_obj eS.hom.w
        (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).trans
        (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS w₀)).symm
    have hfibσ : w₀.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (((Functor.congr_obj eS.hom.w
            (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).trans
            (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS w₀)).symm)) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            ((eS.hom.functor.obj
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).hom) := by
      calc w₀.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ
          = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (((Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).trans
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS w₀)).symm)) ≫
            (eqToHom ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (((Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).trans
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS w₀)).symm)).symm) ≫
              (w₀.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ)) := by
            simp [← Category.assoc]
        _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (((Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).trans
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS w₀)).symm)) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
              ((eS.hom.functor.obj
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).hom) :=
          congrArg (fun k => eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
              (((Functor.congr_obj eS.hom.w
                (StacksBridge.toCatFiberedInGroupoidsObj B _ hS w₀)).trans
                (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS w₀)).symm)) ≫ k) h1.symm
    have heq : τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hw₀base.symm) ≫
          (w₀.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) := by
      show (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hw₀base.symm) ≫
          w₀.fiber.down.as) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ = _
      rw [Category.assoc]
    rw [heq, hfibσ]
    set_option backward.isDefEq.respectTransparency false in
    infer_instance
  have hστ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ ≫ τU = 𝟙 U := by
    let s : Y ⟶ U₀ := Over.homMk Y.hom (Category.comp_id Y.hom)
    let α0 := eS.unitIso.hom.app (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU) ≫
      eS.inv.functor.map s
    let θ₀ := (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
      ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).map α0
    have hfibe : ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
        (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).fiber.down.as =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map θ₀.base ≫ w₀.fiber.down.as := by
      have h2 := Discrete.eq_of_hom θ₀.fiber
      exact h2
    have hsrc : (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
        (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU) = zU :=
      StacksBridge.toCatFiberedInGroupoidsToObj_obj B _ hS zU
    have hcast_src : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
        (congrArg (·.base) hsrc).symm) ≫
        ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).fiber.down.as = 𝟙 U := by
      have hfiber_heq := StacksBridge.toCatFiberedInGroupoidsToObj_obj_fiber_heq B _ hS zU
      have hbase_eq : ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).base = zU.base :=
        congrArg (fun a : StacksBridge.ToBigFppfObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ => a.base) hsrc
      have htype_fiber : ((Stacks.CategoryTheory.Pseudofunctor.restrict (⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ :
            StackOver (Spec (CommRingCat.of K))).X.toSchPseudofunctor
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS))).obj (.mk (Opposite.op
            ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).base)) =
          ((Stacks.CategoryTheory.Pseudofunctor.restrict (⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ :
            StackOver (Spec (CommRingCat.of K))).X.toSchPseudofunctor
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS))).obj (.mk (Opposite.op zU.base)) :=
        congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B _ hS => ((Stacks.CategoryTheory.Pseudofunctor.restrict (⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ : StackOver (Spec (CommRingCat.of K))).X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS)).obj (.mk (Opposite.op S))) hbase_eq
      have htype_disc : Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).base ⟶ U) =
          Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj zU.base ⟶ U) :=
        congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B _ hS => Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) hbase_eq
      have h2 : HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).fiber.down.as
          zU.fiber.down.as := by
        congr 1 <;> first
          | exact hfiber_heq
          | (congr 1 <;> first
              | exact hfiber_heq
              | exact htype_disc
              | exact htype_fiber
              | (congr; exact hbase_eq)
              | congr)
          | exact htype_fiber
          | exact htype_disc
          | (congr; exact hbase_eq)
          | congr
      have hcast_id : HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).fiber.down.as (𝟙 U) :=
        h2.trans (hzUfiber ▸ HEq.rfl)
      have hproof : (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (congrArg (·.base) hsrc)).symm =
          congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (congrArg (·.base) hsrc).symm :=
        Subsingleton.elim _ _
      rw [← hproof, ← cast_hom_auxU (congrArg (fun a : StacksBridge.ToBigFppfObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ => a.base) hsrc)
        ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).fiber.down.as]
      exact cast_eq_iff_heq.mpr hcast_id
    have hθ2 : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom ≫
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hw₀base.symm) ≫
        w₀.fiber.down.as =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
        (congrArg (·.base) hsrc).symm) ≫
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map θ₀.base ≫ w₀.fiber.down.as) := by
      have hu0 := congrArg (fun t => t.app (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))
        eS.unit_over
      simp only [Functor.whiskerRight_app, eqToHom_app] at hu0
      have hnatG := (eqToHom eS.inv.w).naturality s
      have hcompmap : ((eS.inv.functor ⋙ ((StacksBridge.toCatFiberedInGroupoids B _ hS
            ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)).map s) =
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p).map
            (eS.inv.functor.map s) := rfl
      have happU : (eqToHom eS.inv.w).app U₀ =
          eqToHom (Functor.congr_obj eS.inv.w U₀) := eqToHom_app eS.inv.w U₀
      have happY : (eqToHom eS.inv.w).app Y =
          eqToHom (Functor.congr_obj eS.inv.w Y) := eqToHom_app eS.inv.w Y
      rw [hcompmap, happU, happY] at hnatG
      change _ = eqToHom (Functor.congr_obj eS.inv.w Y) ≫ Y.hom at hnatG
      have hpGs : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p).map
            (eS.inv.functor.map s) =
          eqToHom (Functor.congr_obj eS.inv.w Y) ≫ Y.hom ≫
            eqToHom (Functor.congr_obj eS.inv.w U₀).symm := by
        have hqq : eqToHom (Functor.congr_obj eS.inv.w U₀) ≫
            eqToHom (Functor.congr_obj eS.inv.w U₀).symm = 𝟙 _ := by
          rw [← eqToIso.inv, ← eqToIso.hom]
          exact (eqToIso _).hom_inv_id
          exact (Functor.congr_obj eS.inv.w U₀).symm
        calc ((StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p).map
              (eS.inv.functor.map s)
            = ((StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p).map
              (eS.inv.functor.map s) ≫
              (eqToHom (Functor.congr_obj eS.inv.w U₀) ≫
                eqToHom (Functor.congr_obj eS.inv.w U₀).symm) := by
              rw [hqq]; exact (Category.comp_id _).symm
          _ = (((StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p).map
              (eS.inv.functor.map s) ≫
              eqToHom (Functor.congr_obj eS.inv.w U₀)) ≫
              eqToHom (Functor.congr_obj eS.inv.w U₀).symm :=
            (Category.assoc _ _ _).symm
          _ = (eqToHom (Functor.congr_obj eS.inv.w Y) ≫ Y.hom) ≫
              eqToHom (Functor.congr_obj eS.inv.w U₀).symm :=
            congrArg (·≫eqToHom (Functor.congr_obj eS.inv.w U₀).symm) hnatG
          _ = eqToHom (Functor.congr_obj eS.inv.w Y) ≫ Y.hom ≫
              eqToHom (Functor.congr_obj eS.inv.w U₀).symm :=
            Category.assoc _ _ _
      have hθ₀base : θ₀.base =
          eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS
            (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).symm ≫
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p).map α0 ≫
          eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS
            (eS.inv.functor.obj U₀)) :=
        StacksBridge.toCatFiberedInGroupoidsToObj_map_base B _ hS α0
      rw [hθ₀base]
      simp only [Functor.map_comp]
      rw [show α0 = eS.unitIso.hom.app (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU) ≫
        eS.inv.functor.map s from rfl]
      simp only [Functor.map_comp]
      rw [hu0, hpGs]
      have hbase_eq : ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).base = zU.base :=
        congrArg (fun a : StacksBridge.ToBigFppfObj B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ => a.base) hsrc
      have hpre : ((eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (congrArg (·.base) hsrc).symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).symm)) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            (eqToHom (Functor.congr_obj (show (𝟭 ((StacksBridge.toCatFiberedInGroupoids B _ hS
                  ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.obj) ⋙
                  ((StacksBridge.toCatFiberedInGroupoids B _ hS
                    ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)) =
                ((eS.hom.functor ⋙ eS.inv.functor) ⋙
                  ((StacksBridge.toCatFiberedInGroupoids B _ hS
                    ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)) from
                by rw [Functor.id_comp, Functor.assoc, eS.inv.w, eS.hom.w])
              (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)))) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            (eqToHom (Functor.congr_obj eS.inv.w Y)) =
          eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) := by
        simp only [Functor.map_comp, eqToHom_map, eqToHom_trans]
        congr <;> first
          | rfl
          | exact Subsingleton.elim _ _
          | exact HEq.rfl
          | exact hbase_eq
          | exact hbase_eq.symm
          | exact hY
          | exact hY.symm
          | exact hY.trans hbase_eq.symm
          | exact hbase_eq.trans hY.symm
      have hpost : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            (eqToHom (Functor.congr_obj eS.inv.w U₀).symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS
              (eS.inv.functor.obj U₀))) =
          eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hw₀base.symm) := by
        simp only [Functor.map_comp, eqToHom_map, eqToHom_trans]
        congr <;> first
          | rfl
          | exact Subsingleton.elim _ _
          | exact HEq.rfl
          | exact hw₀base
          | exact hw₀base.symm
          | exact (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS
              (eS.inv.functor.obj U₀))
          | exact (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS
              (eS.inv.functor.obj U₀)).symm
          | exact (Functor.congr_obj eS.inv.w U₀)
          | exact (Functor.congr_obj eS.inv.w U₀).symm
      have hpreassoc : (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (congrArg (·.base) hsrc).symm) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).symm) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (Functor.congr_obj (show (𝟭 ((StacksBridge.toCatFiberedInGroupoids B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.obj) ⋙ ((StacksBridge.toCatFiberedInGroupoids B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)) = ((eS.hom.functor ⋙ eS.inv.functor) ⋙ ((StacksBridge.toCatFiberedInGroupoids B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)) from by rw [Functor.id_comp, Functor.assoc, eS.inv.w, eS.hom.w]) (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU))) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (Functor.congr_obj eS.inv.w Y))) = (((eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (congrArg (·.base) hsrc).symm) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).symm)) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (Functor.congr_obj (show (𝟭 ((StacksBridge.toCatFiberedInGroupoids B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.obj) ⋙ ((StacksBridge.toCatFiberedInGroupoids B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)) = ((eS.hom.functor ⋙ eS.inv.functor) ⋙ ((StacksBridge.toCatFiberedInGroupoids B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)) from by rw [Functor.id_comp, Functor.assoc, eS.inv.w, eS.hom.w]) (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)))) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (Functor.congr_obj eS.inv.w Y))) := by simp only [← Category.assoc]
      simp only [Functor.map_comp, ← Category.assoc]
      exact ((((congrArg (fun k => ((eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom)) ≫ k) ≫ w₀.fiber.down.as) hpost).symm).trans (congrArg (·≫w₀.fiber.down.as) (Category.assoc (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (Functor.congr_obj eS.inv.w U₀).symm)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS (eS.inv.functor.obj U₀))))).symm)).trans (((congrArg (fun k => (k ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS (eS.inv.functor.obj U₀))))) ≫ w₀.fiber.down.as) (Category.assoc (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (Functor.congr_obj eS.inv.w U₀).symm)))).trans (congrArg (fun k => ((eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫ k) ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS (eS.inv.functor.obj U₀))))) ≫ w₀.fiber.down.as) (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map_comp Y.hom (eqToHom (Functor.congr_obj eS.inv.w U₀).symm)).symm))).trans (congrArg (fun k => ((k ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (Y.hom ≫ eqToHom (Functor.congr_obj eS.inv.w U₀).symm))) ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map (eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS (eS.inv.functor.obj U₀))))) ≫ w₀.fiber.down.as) hpre).symm))
    calc (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ ≫ τU
        = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom ≫
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hw₀base.symm) ≫
            w₀.fiber.down.as := by
          rw [hσmap]
          show (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hY.symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map Y.hom) ≫
            (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hw₀base.symm) ≫
              w₀.fiber.down.as) = _
          simp only [Category.assoc]
      _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (congrArg (·.base) hsrc).symm) ≫
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map θ₀.base ≫ w₀.fiber.down.as) := hθ2
      _ = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
            (congrArg (·.base) hsrc).symm) ≫
          ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).obj
            (StacksBridge.toCatFiberedInGroupoidsObj B _ hS zU)).fiber.down.as :=
        congrArg (fun k => eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
          (congrArg (·.base) hsrc).symm) ≫ k) hfibe.symm
      _ = 𝟙 U := hcast_src
  have hσiso : IsIso σ := by
    have hee : (τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) ≫
        (τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) =
        τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ := by
      calc (τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) ≫
            (τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ)
          = τU ≫ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ ≫ τU) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ := by
            simp only [Category.assoc]
        _ = τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ := by
            rw [hστ]
            simp
    have hτσ : τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ = 𝟙 U := by
      haveI := hτiso
      exact (cancel_epi (τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ)).mp (by
        rw [show (τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) ≫ 𝟙 U =
          τU ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ from Category.comp_id _]
        exact hee)
    haveI : IsIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) := ⟨⟨τU, hστ, hτσ⟩⟩
    exact isIso_of_reflects_iso σ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS)
  exact ⟨σ, hσiso, hA⟩

end HodgeAtoms.Stack.IntegralSubstack
