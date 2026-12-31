module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Comparing a stack with a large model of it

A family of functors `K U ⥤ P U` compatible with restriction, where the morphisms of `P` live in a
larger universe than those of `K`, gives a strong transformation from `K` to the pseudofunctor `P`
with shrunk morphism sets. If `K` is a stack, the functors are fully faithful and every object of
`P` is locally in their image, then this transformation is an equivalence; its inverse comes with
isomorphisms back to the given objects of `P`.
-/

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v₂ u₂ v u

namespace HodgeAtoms.Stack

section Lift

variable {D : Type u} [Category.{v} D] {K : LocallyDiscrete D ⥤ᵖ Cat.{w, u₂}}
  (P : LocallyDiscrete D ⥤ᵖ Cat.{v₂, u₂}) [∀ x, LocallySmall.{w} (P.obj x)]
  (Γ : ∀ d, K.obj d ⥤ P.obj d)
  (θ : ∀ {d e} (f : d ⟶ e), (K.map f).toFunctor ⋙ Γ e ≅ Γ d ⋙ (P.map f).toFunctor)

/-- The component of the lifted transformation. -/
private noncomputable abbrev shrinkLiftApp (d : LocallyDiscrete D) : K.obj d ⥤ ShrinkHoms (P.obj d) :=
  Γ d ⋙ ShrinkHoms.functor (P.obj d)

/-- The naturality cell of the lifted transformation. -/
private noncomputable def shrinkLiftCell {d e : LocallyDiscrete D} (f : d ⟶ e) :
    (K.map f).toFunctor ⋙ shrinkLiftApp P Γ e ≅
      shrinkLiftApp P Γ d ⋙ ((Pseudofunctor.shrinkHoms.{w} P).map f).toFunctor :=
  NatIso.ofComponents (fun x => (ShrinkHoms.functor (P.obj e)).mapIso ((θ f).app x)) (by
    intro x y k
    apply (ShrinkHoms.inverse (P.obj e)).map_injective
    refine ((ShrinkHoms.inverse (P.obj e)).map_comp _ _).trans (Eq.trans ?_
      ((ShrinkHoms.inverse (P.obj e)).map_comp _ _).symm)
    refine (congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _)
      (shrinkHoms_inverse_map_functor_map _)).trans (((θ f).hom.naturality k).trans ?_)
    refine (congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _) ?_).symm
    refine (shrinkHoms_inverse_map_functor_map _).trans ?_
    exact congrArg (P.map f).toFunctor.map (shrinkHoms_inverse_map_functor_map _))

variable (hid : ∀ (d) (x : K.obj d), (θ (𝟙 d)).hom.app x ≫
      (P.mapId d).hom.toNatTrans.app ((Γ d).obj x) =
    (Γ d).map ((K.mapId d).hom.toNatTrans.app x))
  (hcomp : ∀ {d e c} (f : d ⟶ e) (g : e ⟶ c) (x : K.obj d), (θ (f ≫ g)).hom.app x ≫
      (P.mapComp f g).hom.toNatTrans.app ((Γ d).obj x) =
    (Γ c).map ((K.mapComp f g).hom.toNatTrans.app x) ≫
      (θ g).hom.app ((K.map f).toFunctor.obj x) ≫ (P.map g).toFunctor.map ((θ f).hom.app x))

include hid hcomp in
/-- The transformation to the shrunk pseudofunctor given by a compatible family of functors. -/
private noncomputable def shrinkLift : K ⟶ Pseudofunctor.shrinkHoms.{w} P where
  app d := (shrinkLiftApp P Γ d).toCatHom
  naturality f := Cat.Hom.isoMk (shrinkLiftCell P Γ θ f)
  naturality_naturality {d e f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [K.map₂_id, (Pseudofunctor.shrinkHoms.{w} P).map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  naturality_id d := by
    apply Cat.Hom₂.ext
    ext x
    have h := congrArg (ShrinkHoms.functor.{w} (P.obj d)).map (hid d x)
    rw [Functor.map_comp] at h
    exact h.trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (Category.id_comp (𝟙 _)).symm))
  naturality_comp {d e c} f g := by
    apply Cat.Hom₂.ext
    ext x
    have h := congrArg (ShrinkHoms.functor.{w} (P.obj c)).map (hcomp f g x)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
    refine h.trans (congrArg (_ ≫ ·) ?_)
    refine ((Category.id_comp _).trans (congrArg (_ ≫ ·)
      ((Category.id_comp _).trans ((Category.comp_id _).trans ?_)))).symm
    exact congrArg (fun k => (ShrinkHoms.functor.{w} (P.obj c)).map ((P.map g).toFunctor.map k))
      (shrinkHoms_inverse_map_functor_map _)

end Lift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let `K` be a stack and `P` a pseudofunctor with locally small fibres which is a prestack after
shrinking. A family of fully faithful functors `K U ⥤ P U`, compatible with restriction, such that
every object of `P` is locally in the image, has an inverse transformation from the shrunk
pseudofunctor to `K`, with isomorphisms over `P` compatible with restriction. -/
@[blueprint "shrunk_stack_comparison_inverse"]
theorem exists_strongTrans_inverse_of_locally_essSurj
    {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₂}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₂, u₂})
    [∀ x, LocallySmall.{w} (P.obj x)]
    (hK : K.IsStack J) (hP : (Pseudofunctor.shrinkHoms.{w} P).IsPrestack J)
    (Γ : ∀ d, K.obj d ⥤ P.obj d)
    (θ : ∀ {d e} (f : d ⟶ e), (K.map f).toFunctor ⋙ Γ e ≅ Γ d ⋙ (P.map f).toFunctor)
    (hid : ∀ (d) (x : K.obj d), (θ (𝟙 d)).hom.app x ≫
        (P.mapId d).hom.toNatTrans.app ((Γ d).obj x) =
      (Γ d).map ((K.mapId d).hom.toNatTrans.app x))
    (hcomp : ∀ {d e c} (f : d ⟶ e) (g : e ⟶ c) (x : K.obj d), (θ (f ≫ g)).hom.app x ≫
        (P.mapComp f g).hom.toNatTrans.app ((Γ d).obj x) =
      (Γ c).map ((K.mapComp f g).hom.toNatTrans.app x) ≫
        (θ g).hom.app ((K.map f).toFunctor.obj x) ≫ (P.map g).toFunctor.map ((θ f).hom.app x))
    (hfull : ∀ d, (Γ d).Full) (hfaithful : ∀ d, (Γ d).Faithful)
    (hlocal : ∀ (U : C) (y : P.obj ⟨op U⟩), ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ x : K.obj ⟨op V⟩, Nonempty ((Γ ⟨op V⟩).obj x ≅ (P.map f.op.toLoc).toFunctor.obj y)) :
    ∃ (β : Pseudofunctor.shrinkHoms.{w} P ⟶ K)
      (ρ : ∀ d, (β.app d).toFunctor ⋙ Γ d ≅ ShrinkHoms.inverse (P.obj d)),
      (∀ d, (β.app d).toFunctor.IsEquivalence) ∧
      ∀ {d e} (f : d ⟶ e) (z : (Pseudofunctor.shrinkHoms.{w} P).obj d),
        (Γ e).map ((β.naturality f).hom.toNatTrans.app z) ≫
            (θ f).hom.app ((β.app d).toFunctor.obj z) ≫
            (P.map f).toFunctor.map ((ρ d).hom.app z) =
          (ρ e).hom.app (((Pseudofunctor.shrinkHoms.{w} P).map f).toFunctor.obj z) := by
  let γ := shrinkLift P Γ θ hid hcomp
  have hff : ∀ d, (γ.app d).toFunctor.Full ∧ (γ.app d).toFunctor.Faithful := fun d => by
    have := hfull d
    have := hfaithful d
    exact ⟨inferInstanceAs (Γ d ⋙ ShrinkHoms.functor.{w} (P.obj d)).Full,
      inferInstanceAs (Γ d ⋙ ShrinkHoms.functor.{w} (P.obj d)).Faithful⟩
  have hloc : γ.IsLocallyEssSurj J := ⟨fun {U} y => by
    obtain ⟨R, hR, h⟩ := hlocal U y
    refine ⟨R, hR, fun V f hf => ?_⟩
    obtain ⟨x, ⟨i⟩⟩ := h f hf
    exact ⟨x, ⟨(ShrinkHoms.functor.{w} (P.obj ⟨op V⟩)).mapIso i⟩⟩⟩
  have hE : ∀ d, (γ.app d).toFunctor.IsEquivalence := fun d =>
    Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj (J := J) γ
      (fun U => @Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ (hff ⟨op U⟩).1 (hff ⟨op U⟩).2)
      d.as.unop
  let E := γ.equivalenceOfIsEquivalence
  let ρ : ∀ d, (E.inv.app d).toFunctor ⋙ Γ d ≅ ShrinkHoms.inverse (P.obj d) := fun d =>
    NatIso.ofComponents (fun z => (ShrinkHoms.inverse (P.obj d)).mapIso
      ((γ.app d).toFunctor.asEquivalence.counitIso.app z)) (by
        intro z z' k
        have h := congrArg (ShrinkHoms.inverse (P.obj d)).map
          ((γ.app d).toFunctor.asEquivalence.counitIso.hom.naturality k)
        refine Eq.trans (congrArg (· ≫ _) (shrinkHoms_inverse_map_functor_map _).symm)
          ((((ShrinkHoms.inverse (P.obj d)).map_comp _ _).symm.trans h).trans
            ((ShrinkHoms.inverse (P.obj d)).map_comp _ _)))
  refine ⟨E.inv, ρ, fun d => ?_, fun {d e} f z => ?_⟩
  · have : (E.inv.app d).toFunctor = (γ.app d).toFunctor.inv := by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      rfl
    rw [this]
    infer_instance
  · have h := congrArg (ShrinkHoms.inverse (P.obj e)).map
      (γ.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp f z)
    refine Eq.trans (congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _).symm
      ((congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _).symm
        (shrinkHoms_inverse_map_functor_map _).symm).trans
          ((ShrinkHoms.inverse (P.obj e)).map_comp _ _).symm)) ?_
    exact ((ShrinkHoms.inverse (P.obj e)).map_comp _ _).symm.trans h

end HodgeAtoms.Stack
