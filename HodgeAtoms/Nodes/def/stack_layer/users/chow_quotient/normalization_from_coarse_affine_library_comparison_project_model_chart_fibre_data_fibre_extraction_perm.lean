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

/-- Removing the twist by precomposition with the lift `τ`: precomposing a fibre equivalence whose second component followed by `σ` is the normalization projection with the permutation of `V(T)` induced by postcomposition with `τ` (an equivalence since `τ` is an isomorphism) gives a fibre equivalence, still natural, whose second component is exactly the normalization projection. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction_perm"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_perm
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K))) (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
    (σ : Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (hσ : IsIso σ)
    (τ : Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin ⟶
        Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)
    (hτ : IsIso τ)
    (hτnorm : τ ≫ Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin =
        Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin ≫ σ)
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤ ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    (hFnat : (∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) ≅
          (F T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k))))
    (hFsndσ : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
        ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            (StackOver.twoFibreProduct νproj pHom)).obj
            ((F T).obj (Discrete.mk v)).val).fiber :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj
            ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              (StackOver.twoFibreProduct νproj pHom)).obj
              ((F T).obj (Discrete.mk v)).val).base).left.obj⟩).snd.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) (((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((F T).obj (Discrete.mk v)).property).symm)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map ((eIso.hom.app (op T) v) ≫ Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))) :
    ∃ F' : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤ ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T,
      (∀ T, (F' T).IsEquivalence) ∧
      (∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
        (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            (StackOver.twoFibreProduct νproj pHom)).obj
            ((F' T).obj (Discrete.mk v)).val).fiber :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj
            ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              (StackOver.twoFibreProduct νproj pHom)).obj
              ((F' T).obj (Discrete.mk v)).val).base).left.obj⟩).snd.down.as =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) (((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((F' T).obj (Discrete.mk v)).property).symm)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map ((eIso.hom.app (op T) v) ≫ Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))) ∧
      (∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F' T) ≅
          (F' T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k))) := by
  classical
  haveI : IsIso τ := hτ
  haveI : IsIso σ := hσ
  let perm : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
      Discrete (V.obj (op T)) ⥤ Discrete (V.obj (op T)) := fun T =>
    Discrete.functor (fun w => Discrete.mk
      (eIso.inv.app (op T) ((eIso.hom.app (op T) w) ≫ τ)))
  have hpermEquiv : ∀ T, (perm T).IsEquivalence := by
    intro T
    let e : V.obj (op T) ≃ V.obj (op T) :=
      { toFun := fun w => eIso.inv.app (op T) ((eIso.hom.app (op T) w) ≫ τ)
        invFun := fun w => eIso.inv.app (op T) ((eIso.hom.app (op T) w) ≫ inv τ)
        left_inv := fun a => by simp [Category.assoc, IsIso.inv_hom_id]
        right_inv := fun a => by simp [Category.assoc, IsIso.hom_inv_id] }
    haveI : (perm T).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    haveI : (perm T).Full := ⟨fun {X Y} φ => ⟨eqToHom (by
      cases X with
      | mk a =>
        cases Y with
        | mk b =>
          congr 1
          exact e.injective (Discrete.eq_of_hom φ)), Subsingleton.elim _ _⟩⟩
    haveI : (perm T).EssSurj := ⟨fun Y => ⟨⟨e.symm Y.as⟩, ⟨eqToIso (by
      cases Y with
      | mk a =>
        exact congrArg Discrete.mk (by
          simp [Category.assoc, IsIso.inv_hom_id] :
            eIso.inv.app (op T) ((eIso.hom.app (op T)
              (eIso.inv.app (op T) ((eIso.hom.app (op T) a) ≫ inv τ))) ≫ τ) = a))⟩⟩⟩
    exact { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }
  have hcastcomp : ∀ {S T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (h : S = T)
      (a : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)
      (b : U ⟶ U),
      cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) h) (a ≫ b) =
        cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) h) a ≫ b := by
    intro S T h a b
    cases h
    rfl
  let F' : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
      Discrete (V.obj (op T)) ⥤
        ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T :=
    fun T => perm T ⋙ F T
  refine ⟨F', ?_, ?_, ?_⟩
  · intro T
    haveI := hF T
    haveI := hpermEquiv T
    exact inferInstanceAs ((perm T ⋙ F T).IsEquivalence)
  · intro T v
    set v' : V.obj (op T) :=
      eIso.inv.app (op T) ((eIso.hom.app (op T) v) ≫ τ) with hv'
    have hnorm' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
          ((eIso.hom.app (op T) v') ≫
            Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
          ((eIso.hom.app (op T) v) ≫
            Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ := by
      have h1 : eIso.hom.app (op T) v' = (eIso.hom.app (op T) v) ≫ τ := by
        rw [hv']
        exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app eIso (op T)) _
      rw [h1, Category.assoc, hτnorm]
      simp [Category.assoc]
    have key := hFsndσ T v'
    rw [hnorm'] at key
    rw [hcastcomp] at key
    have key2 := congrArg (fun f => f ≫ inv ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ)) key
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at key2
    have hobj : (F' T).obj (Discrete.mk v) =
        (F T).obj (Discrete.mk (eIso.inv.app (op T) ((eIso.hom.app (op T) v) ≫ τ))) := rfl
    rw [hobj]
    exact key2
    exact ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans
      ((F T).obj (Discrete.mk v')).property).symm
  · intro T T' k
    obtain ⟨ι⟩ := hFnat k
    have hpermnat : (Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ perm T) =
        (perm T' ⋙ Discrete.functor (fun v => Discrete.mk (V.map k.op v))) := by
      apply CategoryTheory.Functor.ext
      · intro w w' f
        exact Subsingleton.elim _ _
      · intro w
        cases w with
        | mk a =>
          show Discrete.mk (eIso.inv.app (op T) ((eIso.hom.app (op T) (V.map k.op a)) ≫ τ)) =
            Discrete.mk (V.map k.op (eIso.inv.app (op T') ((eIso.hom.app (op T') a) ≫ τ)))
          congr 1
          have hn1 : eIso.hom.app (op T) (V.map k.op a) =
              k ≫ (eIso.hom.app (op T') a) := by
            have h := ConcreteCategory.congr_hom (NatTrans.naturality eIso.hom k.op) a
            simpa using h
          have hn2 : V.map k.op (eIso.inv.app (op T') ((eIso.hom.app (op T') a) ≫ τ)) =
              eIso.inv.app (op T) (k ≫ ((eIso.hom.app (op T') a) ≫ τ)) := by
            have h := ConcreteCategory.congr_hom (NatTrans.naturality eIso.inv k.op) (show (T' ⟶ Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin) from (eIso.hom.app (op T') a) ≫ τ)
            simpa using h.symm
          rw [hn1, Category.assoc, ← hn2]
    rw [show F' T = perm T ⋙ F T from rfl, show F' T' = perm T' ⋙ F T' from rfl]
    refine ⟨?_⟩
    have heq : (Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ (perm T ⋙ F T)) =
        perm T' ⋙ (Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) := by
      rw [← CategoryTheory.Functor.assoc, hpermnat, CategoryTheory.Functor.assoc]
    rw [heq]
    exact Functor.isoWhiskerLeft (perm T') ι

end HodgeAtoms.Stack.IntegralSubstack
