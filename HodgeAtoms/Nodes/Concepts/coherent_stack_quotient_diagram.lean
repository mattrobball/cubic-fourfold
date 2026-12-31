module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false


variable {S : Scheme.{u}} (G : Grp (Over S)) {X Y : FppfSliceStack S}
variable {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
variable {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

/-- Extensionality for prelax functors with equal underlying prefunctors. -/
private theorem prelax_ext {B C : Type*} [Bicategory B] [Bicategory C]
    {Φ Ψ : PrelaxFunctor B C} (h : Φ.toPrefunctor = Ψ.toPrefunctor)
    (h2 : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (Φ.map₂ η) (Ψ.map₂ η)) : Φ = Ψ := by
  rcases Φ with ⟨⟨⟨o1, m1⟩, n1⟩, _, _⟩
  rcases Ψ with ⟨⟨⟨o2, m2⟩, n2⟩, _, _⟩
  cases h
  have : @n1 = @n2 := by
    funext a b f g η; exact eq_of_heq (h2 η)
  subst this
  rfl

/-- Extensionality for pseudofunctors, field by field. -/
private theorem pf_ext {B C : Type*} [Bicategory B] [Bicategory C] {Φ Ψ : Pseudofunctor B C}
    (hP : Φ.toPrelaxFunctor = Ψ.toPrelaxFunctor)
    (hId : ∀ a, HEq (Φ.mapId a) (Ψ.mapId a))
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (Φ.mapComp f g) (Ψ.mapComp f g)) :
    Φ = Ψ := by
  cases Φ
  cases Ψ
  cases hP
  congr
  · funext a
    exact eq_of_heq (hId a)
  · funext a b c f g
    exact eq_of_heq (hComp f g)

/-- Restricting a pseudofunctor pulled back from the base along the identity-label
section recovers the original pseudofunctor. -/
@[blueprint "identity_label_projection"]
theorem identityLabelProjection
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    let P := yonedaGrp.obj G
    let J := P.singleObjSection.toFunctor.toPseudofunctor
    let p := (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor
    J.comp (p.comp F) = F := by
  intro P J p
  have key : ∀ {x y : LocallyDiscrete (Over S)ᵒᵖ} {f : x ⟶ y} (θ : f ⟶ f), F.map₂ θ = 𝟙 _ :=
    fun θ => (congrArg F.map₂ (Subsingleton.elim θ (𝟙 _))).trans (F.map₂_id _)
  refine pf_ext ?_ (fun a => ?_) (fun f g => ?_)
  · refine prelax_ext rfl (fun η => heq_of_eq ?_)
    exact congrArg F.map₂ (Subsingleton.elim _ _)
  · apply heq_of_eq
    apply Iso.ext
    change F.map₂ _ ≫ F.map₂ _ ≫ (F.mapId a).hom = (F.mapId a).hom
    rw [key, key, Category.id_comp, Category.id_comp]
  · apply heq_of_eq
    apply Iso.ext
    change F.map₂ _ ≫ F.map₂ _ ≫ (F.mapComp f g).hom = (F.mapComp f g).hom
    rw [key, key, Category.id_comp, Category.id_comp]




end HodgeAtoms.Stack
