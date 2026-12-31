module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The fibre functors of the pullback comparison are fully faithful. -/
@[blueprint "coherent_fibre_pullback_component_fully_faithful"]
theorem coherentFibrePullbackComponentFullyFaithful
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
    ∀ x : LocallyDiscrete Scheme.{u}ᵒᵖ, Nonempty (c.app x).toFunctor.FullyFaithful := by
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
  let ff₁ : E₁.FullyFaithful := by
    letI := hE₁
    exact Functor.FullyFaithful.ofFullyFaithful E₁
  let ff₂ : E₂.FullyFaithful := by
    letI := hE₂
    exact Functor.FullyFaithful.ofFullyFaithful E₂
  have hFull : (c.app x).toFunctor.Full := by
    constructor
    intro z w φ
    let m₁ := (e₁x.app z).inv ≫ fst.map φ ≫ (e₁x.app w).hom
    let m₂ := (e₂x.app z).inv ≫ snd.map φ ≫ (e₂x.app w).hom
    change E₁.obj (d₁.toFunctor.obj z) ⟶ E₁.obj (d₁.toFunctor.obj w) at m₁
    change E₂.obj (d₂.toFunctor.obj z) ⟶ E₂.obj (d₂.toFunctor.obj w) at m₂
    let u₁ := ff₁.preimage m₁
    let u₂ := ff₂.preimage m₂
    have hp₁ : p₁.app x.as (pt S z) = p₁.app x.as (pt S w) := by
      have h := Discrete.eq_of_hom u₁
      change p₁.app x.as (pt S z) = p₁.app x.as (pt S w) at h
      exact h
    have hp₂ : p₂.app x.as (pt S z) = p₂.app x.as (pt S w) := by
      have h := Discrete.eq_of_hom u₂
      change p₂.app x.as (pt S z) = p₂.app x.as (pt S w) at h
      exact h
    have hpoint : pt S z = pt S w := by
      apply yonedaEquiv.symm.injective
      apply hPullback.hom_ext
      · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, hp₁]
      · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, hp₂]
    have hzw : z = w := by
      exact congrArg (fun q => ULift.up (Discrete.mk q)) hpoint
    subst w
    have hu₁ : u₁ = 𝟙 _ := by
      let Z' : ULift.{u + 1} (Discrete (R₁.space.obj x.as)) := d₁.toFunctor.obj z
      exact Subsingleton.elim (α := Z'.down ⟶ Z'.down) u₁ (𝟙 _)
    have hu₂ : u₂ = 𝟙 _ := by
      let Z' : ULift.{u + 1} (Discrete (R₂.space.obj x.as)) := d₂.toFunctor.obj z
      exact Subsingleton.elim (α := Z'.down ⟶ Z'.down) u₂ (𝟙 _)
    have hm₁ : m₁ = 𝟙 _ := by
      calc
        m₁ = E₁.map u₁ := (ff₁.map_preimage m₁).symm
        _ = E₁.map (𝟙 _) := by rw [hu₁]
        _ = _ := E₁.map_id _
    have hm₂ : m₂ = 𝟙 _ := by
      calc
        m₂ = E₂.map u₂ := (ff₂.map_preimage m₂).symm
        _ = E₂.map (𝟙 _) := by rw [hu₂]
        _ = _ := E₂.map_id _
    have hfst : fst.map φ = 𝟙 _ := by
      apply (cancel_mono (e₁x.app z).hom).1
      have hconj : fst.map φ ≫ (e₁x.app z).hom = (e₁x.app z).hom ≫ m₁ := by
        change fst.map φ ≫ (e₁x.app z).hom =
          (e₁x.app z).hom ≫ ((e₁x.app z).inv ≫
            (fst.map φ ≫ (e₁x.app z).hom))
        rw [Iso.hom_inv_id_assoc]
        rfl
      rw [hm₁] at hconj
      change fst.map φ ≫ (e₁x.app z).hom = (e₁x.app z).hom ≫
        𝟙 (E₁.obj (d₁.toFunctor.obj z)) at hconj
      exact (hconj.trans (Category.comp_id (e₁x.app z).hom)).trans
        (Category.id_comp (e₁x.app z).hom).symm
    have hsnd : snd.map φ = 𝟙 _ := by
      apply (cancel_mono (e₂x.app z).hom).1
      have hconj : snd.map φ ≫ (e₂x.app z).hom = (e₂x.app z).hom ≫ m₂ := by
        change snd.map φ ≫ (e₂x.app z).hom =
          (e₂x.app z).hom ≫ ((e₂x.app z).inv ≫
            (snd.map φ ≫ (e₂x.app z).hom))
        rw [Iso.hom_inv_id_assoc]
        rfl
      rw [hm₂] at hconj
      change snd.map φ ≫ (e₂x.app z).hom = (e₂x.app z).hom ≫
        𝟙 (E₂.obj (d₂.toFunctor.obj z)) at hconj
      exact (hconj.trans (Category.comp_id (e₂x.app z).hom)).trans
        (Category.id_comp (e₂x.app z).hom).symm
    have hφ : φ = 𝟙 _ := by
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · exact hfst
      · exact hsnd
    refine ⟨𝟙 z, ?_⟩
    simpa [hφ]
  have hFaithful : (c.app x).toFunctor.Faithful := by
    constructor
    intro X Y f g _
    have thin : ∀ {X Y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).obj x} (f g : X ⟶ Y), f = g := by
      intro X Y f g
      let X' : ULift.{u + 1} (Discrete (S.obj x.as)) := X
      let Y' : ULift.{u + 1} (Discrete (S.obj x.as)) := Y
      exact Subsingleton.elim (α := X'.down ⟶ Y'.down) f g
    exact thin f g
  letI := hFull
  letI := hFaithful
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end HodgeAtoms.Stack
