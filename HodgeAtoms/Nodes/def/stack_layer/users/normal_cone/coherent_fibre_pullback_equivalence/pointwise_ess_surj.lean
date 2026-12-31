module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The fibre functors of the pullback comparison are essentially surjective. -/
@[blueprint "coherent_fibre_pullback_component_ess_surj"]
theorem coherentFibrePullbackComponentEssSurj
    {F₁ G₁ F₂ G₂ : SchPseudofunctor.{u}}
    (f₁ : F₁.StrongTrans G₁) (f₂ : F₂.StrongTrans G₂)
    {T : Scheme.{u}}
    (t₁ : (schemeStack T).toSchPseudofunctor.StrongTrans G₁)
    (t₂ : (schemeStack T).toSchPseudofunctor.StrongTrans G₂)
    (R₁ : SpaceRep f₁ t₁) (R₂ : SpaceRep f₂ t₂)
    (S : SchemePresheaf.{u}) (p₁ : S ⟶ R₁.space) (p₂ : S ⟶ R₂.space)
    (hPullback : IsPullback p₁ p₂ R₁.toBase R₂.toBase)
    (a : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f₁ t₁)
    (ha : a = CategoryTheory.Pseudofunctor.ofPresheafMap p₁ ≫
      R₁.bicategoricalEquivalence.hom)
    (b : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ t₂)
    (hb : b = CategoryTheory.Pseudofunctor.ofPresheafMap p₂ ≫
      R₂.bicategoricalEquivalence.hom)
    (θ : a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁ ≅
      b ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)
    (c : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂))
    (e₁ : c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂) ≅ a)
    (e₂ : c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂) ≅ b)
    (hCoherence : e₁.hom ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁ ≫ θ.hom =
      (α_ c (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)).hom ≫
      c ◁ (twoFibreProductComm.{u, u + 1}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)).hom ≫
      (α_ c (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)).inv ≫
      e₂.hom ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂) :
    ∀ x : LocallyDiscrete Scheme.{u}ᵒᵖ, Nonempty (c.app x).toFunctor.EssSurj := by
  subst a
  subst b
  intro x
  let d₁ := (CategoryTheory.Pseudofunctor.ofPresheafMap p₁).app x
  let d₂ := (CategoryTheory.Pseudofunctor.ofPresheafMap p₂).app x
  let 𝓔₁ := R₁.bicategoricalEquivalence
  let 𝓔₂ := R₂.bicategoricalEquivalence
  let E₁ := (𝓔₁.hom.app x).toFunctor
  let E₂ := (𝓔₂.hom.app x).toFunctor
  let fst := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)).app x |>.toFunctor
  let snd := (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₁ t₁)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ t₂)).app x |>.toFunctor
  let e₁x := Cat.Hom.toNatIso (Iso.mk (e₁.hom.as.app x) (e₁.inv.as.app x)
    (congrArg (fun z => z.as.app x) e₁.hom_inv_id)
    (congrArg (fun z => z.as.app x) e₁.inv_hom_id))
  let e₂x := Cat.Hom.toNatIso (Iso.mk (e₂.hom.as.app x) (e₂.inv.as.app x)
    (congrArg (fun z => z.as.app x) e₂.hom_inv_id)
    (congrArg (fun z => z.as.app x) e₂.inv_hom_id))
  have hE₁ : E₁.IsEquivalence := by
    have η := Iso.mk (𝓔₁.unit.hom.as.app x) (𝓔₁.unit.inv.as.app x)
      (congrArg (fun z => z.as.app x) 𝓔₁.unit.hom_inv_id)
      (congrArg (fun z => z.as.app x) 𝓔₁.unit.inv_hom_id)
    have ε := Iso.mk (𝓔₁.counit.hom.as.app x) (𝓔₁.counit.inv.as.app x)
      (congrArg (fun z => z.as.app x) 𝓔₁.counit.hom_inv_id)
      (congrArg (fun z => z.as.app x) 𝓔₁.counit.inv_hom_id)
    apply Functor.IsEquivalence.mk' (𝓔₁.inv.app x).toFunctor
    · simpa using Cat.Hom.toNatIso η
    · simpa using Cat.Hom.toNatIso ε
  have hE₂ : E₂.IsEquivalence := by
    have η := Iso.mk (𝓔₂.unit.hom.as.app x) (𝓔₂.unit.inv.as.app x)
      (congrArg (fun z => z.as.app x) 𝓔₂.unit.hom_inv_id)
      (congrArg (fun z => z.as.app x) 𝓔₂.unit.inv_hom_id)
    have ε := Iso.mk (𝓔₂.counit.hom.as.app x) (𝓔₂.counit.inv.as.app x)
      (congrArg (fun z => z.as.app x) 𝓔₂.counit.hom_inv_id)
      (congrArg (fun z => z.as.app x) 𝓔₂.counit.inv_hom_id)
    apply Functor.IsEquivalence.mk' (𝓔₂.inv.app x).toFunctor
    · simpa using Cat.Hom.toNatIso η
    · simpa using Cat.Hom.toNatIso ε
  refine ⟨⟨fun Y => ?_⟩⟩
  letI := hE₁
  letI := hE₂
  obtain ⟨r₁, ⟨ψ₁⟩⟩ := Functor.EssSurj.mem_essImage E₁ (fst.obj Y)
  obtain ⟨r₂, ⟨ψ₂⟩⟩ := Functor.EssSurj.mem_essImage E₂ (snd.obj Y)
  have hT : R₁.toBase.app x.as (pt R₁.space r₁) = R₂.toBase.app x.as (pt R₂.space r₂) := by
    have e1 : pt (yoneda.obj T) ((E₁.obj r₁).snd) = R₁.toBase.app x.as (pt R₁.space r₁) := rfl
    have e2 : pt (yoneda.obj T) ((E₂.obj r₂).snd) = R₂.toBase.app x.as (pt R₂.space r₂) := rfl
    have m1 : pt (yoneda.obj T) ((E₁.obj r₁).snd) = pt (yoneda.obj T) (Y.fst.snd) :=
      hom_eq (yoneda.obj T) ψ₁.hom.snd
    have m2 : pt (yoneda.obj T) (Y.fst.snd) = pt (yoneda.obj T) (Y.snd.snd) :=
      hom_eq (yoneda.obj T) Y.iso.hom
    have m3 : pt (yoneda.obj T) (Y.snd.snd) = pt (yoneda.obj T) ((E₂.obj r₂).snd) :=
      hom_eq (yoneda.obj T) ψ₂.inv.snd
    rw [← e1, m1, m2, m3, e2]
  obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ : S.obj x.as, p₁.app x.as σ = pt R₁.space r₁ ∧
      p₂.app x.as σ = pt R₂.space r₂ := by
    have hcomp : (yonedaEquiv.symm (pt R₁.space r₁) :
        yoneda.obj x.as.unop ⟶ R₁.space) ≫ R₁.toBase =
        (yonedaEquiv.symm (pt R₂.space r₂) :
        yoneda.obj x.as.unop ⟶ R₂.space) ≫ R₂.toBase := by
      rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
      exact congrArg yonedaEquiv.symm hT
    let lift : yoneda.obj x.as.unop ⟶ S := hPullback.lift _ _ hcomp
    refine ⟨yonedaEquiv lift, ?_, ?_⟩
    · have h := hPullback.lift_fst _ _ hcomp
      have h2 := congrArg yonedaEquiv h
      rw [yonedaEquiv_comp] at h2
      change p₁.app x.as (yonedaEquiv lift) = pt R₁.space r₁
      rw [h2]
      exact yonedaEquiv.apply_symm_apply (pt R₁.space r₁)
    · have h := hPullback.lift_snd _ _ hcomp
      have h2 := congrArg yonedaEquiv h
      rw [yonedaEquiv_comp] at h2
      change p₂.app x.as (yonedaEquiv lift) = pt R₂.space r₂
      rw [h2]
      exact yonedaEquiv.apply_symm_apply (pt R₂.space r₂)
  let z : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).obj x :=
    ULift.up (Discrete.mk σ)
  have hd₁ : d₁.toFunctor.obj z = r₁ := by
    apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv x.as).injective
    rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    exact hσ₁
  have hd₂ : d₂.toFunctor.obj z = r₂ := by
    apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv x.as).injective
    rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    exact hσ₂
  have thin : ∀ {M N : ((schemeStack T).toSchPseudofunctor.obj x)} (a b : M ⟶ N), a = b := by
    intro M N a b
    let M' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj x.as)) := M
    let N' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj x.as)) := N
    exact Subsingleton.elim (α := M'.down ⟶ N'.down) a b
  have iso₁ : fst.obj ((c.app x).toFunctor.obj z) ≅ fst.obj Y :=
    (e₁x.app z).trans ((eqToIso (congrArg E₁.obj hd₁)).trans ψ₁)
  have iso₂ : snd.obj ((c.app x).toFunctor.obj z) ≅ snd.obj Y :=
    (e₂x.app z).trans ((eqToIso (congrArg E₂.obj hd₂)).trans ψ₂)
  refine ⟨z, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso iso₁ iso₂ (w := thin _ _)⟩⟩

end HodgeAtoms.Stack
