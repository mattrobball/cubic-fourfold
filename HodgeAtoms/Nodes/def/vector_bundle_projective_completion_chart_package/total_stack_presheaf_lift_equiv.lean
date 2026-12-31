module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Elements
public import HodgeAtoms.Nodes.«def».section_elements_precomp
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Order
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import StacksFrontier.CategoryTheory.FiberedCategory.GrothendieckArrowCancellation

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
  (ι ι_map_base cartesianLift forget map_map_base)

namespace HodgeAtoms.Stack

universe u v₀ u₀

attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type u₀} [Category.{v₀} C]

private theorem totalStackPresheafLift_fiber_faithful
    {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}} (p : Y ⟶ X)
    (G F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (u : ((Pseudofunctor.CoGrothendieck.map p).op ⋙ G).sections)
    (hu : (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map p).op G u).Faithful)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (T : C) :
    ((totalStackPresheafLift p F s hs).app ⟨op T⟩).toFunctor.Faithful := by
  let projection := (Pseudofunctor.CoGrothendieck.map p).op
  let compG : Y.CoGrothendieckᵒᵖ ⥤ G.Elements :=
    { obj := fun y => G.elementsMk (projection.obj y) (u.val y)
      map := fun f => Functor.Elements.homMk (projection.map f) (u.property f) }
  have : compG.Faithful := by
    rw [sectionElementsPrecomp_def] at hu
    exact hu
  have : (ι Y T).Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  constructor
  intro v w f g h
  have hp : (p.app ⟨op T⟩).toFunctor.map f = (p.app ⟨op T⟩).toFunctor.map g :=
    (totalStackPresheafLift_app_map p F s hs ⟨op T⟩ f).symm.trans
      ((congrArg (fun a => a.base) h).trans (totalStackPresheafLift_app_map p F s hs ⟨op T⟩ g))
  have htotal : (Pseudofunctor.CoGrothendieck.map p).map ((ι Y T).map f) =
      (Pseudofunctor.CoGrothendieck.map p).map ((ι Y T).map g) :=
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p T f).trans ((congrArg (ι X T).map hp).trans (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p T g).symm)
  -- A morphism of elements is determined by its underlying arrow.
  have hop : ((ι Y T).map f).op = ((ι Y T).map g).op := by
    apply compG.map_injective
    apply Functor.Elements.hom_ext
    exact congrArg Quiver.Hom.op htotal
  exact (ι Y T).map_injective (congrArg Quiver.Hom.unop hop)

private theorem totalStackPresheafLift_fiber_full
    {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}} (p : Y ⟶ X)
    (G F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (u : ((Pseudofunctor.CoGrothendieck.map p).op ⋙ G).sections)
    (hu : (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map p).op G u).Full)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (hinj : ∀ {y' y : Y.CoGrothendieck}
      (f : (Pseudofunctor.CoGrothendieck.map p).obj y' ⟶ (Pseudofunctor.CoGrothendieck.map p).obj y),
      s y' = F.map f.op (s y) → u.1 (op y') = G.map f.op (u.1 (op y)))
    (T : C) :
    ((totalStackPresheafLift p F s hs).app ⟨op T⟩).toFunctor.Full := by
  let projection := (Pseudofunctor.CoGrothendieck.map p).op
  let compG : Y.CoGrothendieckᵒᵖ ⥤ G.Elements :=
    { obj := fun y => G.elementsMk (projection.obj y) (u.val y)
      map := fun f => Functor.Elements.homMk (projection.map f) (u.property f) }
  have : compG.Full := by
    rw [sectionElementsPrecomp_def] at hu
    exact hu
  have : (ι X T).Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  constructor
  intro v w l
  let a : (p.app ⟨op T⟩).toFunctor.obj v ⟶ (p.app ⟨op T⟩).toFunctor.obj w := l.base
  let f := (ι X T).map a
  have ht : s ((ι Y T).obj v) = F.map f.op (s ((ι Y T).obj w)) :=
    Discrete.eq_of_hom l.fiber
  -- Compatibility with s gives an arrow of elements of G, which lifts by fullness.
  let α : compG.obj (op ((ι Y T).obj w)) ⟶ compG.obj (op ((ι Y T).obj v)) :=
    Functor.Elements.homMk f.op
      (hinj (y' := (ι Y T).obj v) (y := (ι Y T).obj w) f ht).symm
  obtain ⟨g, hg⟩ := compG.map_surjective α
  let β : (ι Y T).obj v ⟶ (ι Y T).obj w := g.unop
  have hβ : (Pseudofunctor.CoGrothendieck.map p).map β = f :=
    congrArg (fun t => t.hom.unop) hg
  have hbase : β.base = 𝟙 T :=
    (map_map_base p β).symm.trans ((congrArg (fun t => t.base) hβ).trans (ι_map_base X T a))
  -- The lift lies over the identity. Use the unit isomorphism to read it in Y(T).
  obtain ⟨γ, hγ⟩ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.exists_homOf_of_base β hbase
  let unit := (Cat.Hom.toNatIso (Y.mapId ⟨op T⟩)).app w
  let k : v ⟶ w := γ ≫ unit.hom
  have hk : (ι Y T).map k = β := by
    rw [hγ, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_eq_homOf]
    congr 1
    exact (Category.assoc γ unit.hom unit.inv).trans
      ((congrArg (γ ≫ ·) unit.hom_inv_id).trans (Category.comp_id γ))
  have hka : (p.app ⟨op T⟩).toFunctor.map k = a := by
    apply (ι X T).map_injective
    exact (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p T k).symm.trans
      ((congrArg (Pseudofunctor.CoGrothendieck.map p).map hk).trans hβ)
  refine ⟨k, Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq⟩
  exact (totalStackPresheafLift_app_map p F s hs ⟨op T⟩ k).trans hka

private theorem totalStackPresheafLift_fiber_essSurj
    {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}} (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (hsurj : ∀ (x : X.CoGrothendieck) (t : F.obj (op x)),
      ∃ (y : Y.CoGrothendieck) (φ : (Pseudofunctor.CoGrothendieck.map p).obj y ⟶ x),
        IsIso φ ∧ s y = F.map φ.op t)
    (T : C) :
    ((totalStackPresheafLift p F s hs).app ⟨op T⟩).toFunctor.EssSurj := by
  classical
  constructor
  intro z
  let x := (ι X T).obj z.base
  obtain ⟨y, φ, hφ, hsection⟩ := hsurj x z.fiber.down.as
  have : IsIso φ := hφ
  have : IsIso ((CategoryTheory.Pseudofunctor.CoGrothendieck.forget X).map φ) := (CategoryTheory.Pseudofunctor.CoGrothendieck.forget X).map_isIso φ
  let e := asIso ((CategoryTheory.Pseudofunctor.CoGrothendieck.forget X).map φ)
  -- Pull the witness back to T along the inverse of the base isomorphism.
  let g : T ⟶ y.base := e.inv
  let v : Y.obj ⟨op T⟩ := (Y.map g.op.toLoc).toFunctor.obj y.fiber
  let f : (ι Y T).obj v ⟶ y :=
    cartesianLift (F := Y) y.fiber g
  have : IsIso f.base := inferInstanceAs (IsIso e.inv)
  have : IsIso f.fiber := inferInstanceAs (IsIso (𝟙 v))
  have : IsIso f := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber f inferInstance inferInstance
  let v' := (p.app ⟨op T⟩).toFunctor.obj v
  let ψ : (ι X T).obj v' ⟶ x :=
    (Pseudofunctor.CoGrothendieck.map p).map f ≫ φ
  have : IsIso ψ := inferInstanceAs (IsIso ((Pseudofunctor.CoGrothendieck.map p).map f ≫ φ))
  have hbase : ψ.base = 𝟙 T := by
    have hmap : (CategoryTheory.Pseudofunctor.CoGrothendieck.forget X).map ((Pseudofunctor.CoGrothendieck.map p).map f) = e.inv :=
      map_map_base p f
    change (CategoryTheory.Pseudofunctor.CoGrothendieck.forget X).map ((Pseudofunctor.CoGrothendieck.map p).map f ≫ φ) = 𝟙 T
    erw [(CategoryTheory.Pseudofunctor.CoGrothendieck.forget X).map_comp, hmap]
    exact e.inv_hom_id
  have hvalue : s ((ι Y T).obj v) = F.map ψ.op z.fiber.down.as := by
    rw [hs f, hsection]
    dsimp only [ψ]
    erw [op_comp, F.map_comp, types_comp_apply]
  -- Turn the resulting vertical isomorphism into an isomorphism in X(T).
  obtain ⟨γ, hγ⟩ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.exists_homOf_of_base ψ hbase
  have : IsIso (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.homOf (𝟙 T) γ) :=
    hγ ▸ inferInstanceAs (IsIso ψ)
  have hγIso : IsIso γ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.homOf (𝟙 T) γ)
  let unit := (Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app z.base
  let fiberIso : v' ≅ z.base := (@asIso _ _ _ _ γ hγIso) ≪≫ unit
  have hk : (ι X T).map fiberIso.hom = ψ := by
    rw [hγ, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_eq_homOf]
    congr 1
    change ((@asIso _ _ _ _ γ hγIso) ≪≫ unit).hom ≫ unit.inv = γ
    erw [Iso.trans_hom, asIso_hom, Category.assoc, unit.hom_inv_id, Category.comp_id]
  rw [← hk] at hvalue
  have hcancel : (ι X T).map fiberIso.inv ≫ (ι X T).map fiberIso.hom = 𝟙 _ := by
    rw [← (ι X T).map_comp, fiberIso.inv_hom_id]
    exact (ι X T).map_id z.base
  have hinverse : z.fiber.down.as =
      F.map ((ι X T).map fiberIso.inv).op (s ((ι Y T).obj v)) := by
    rw [hvalue]
    erw [← types_comp_apply, ← F.map_comp, ← op_comp, hcancel, op_id, F.map_id]
    exact (types_id_apply _ _).symm
  refine ⟨v, ⟨{
    hom := ⟨fiberIso.hom, Discrete.eqToHom hvalue⟩
    inv := ⟨fiberIso.inv, Discrete.eqToHom hinverse⟩
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ fiberIso.hom_inv_id Discrete.hom_eq
  · exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ fiberIso.inv_hom_id Discrete.hom_eq

/-- Let `p : Y ⟶ X` be a morphism of category-valued pseudofunctors and `G`, `F` presheaves of
sets on the total category of `X`. Suppose `u` is a natural section of `G` along `p` whose
comparison functor to the category of elements of `G` is an equivalence (so `Y` is the total
stack of `G`), and `s` is a natural section of `F` along `p` such that `s` determines `u`
(an arrow of the total category of `X` compatible with `s` is compatible with `u`) and every
element of `F` is, up to an isomorphism of the total category of `X`, a value of `s`. Then the
lift `Y ⟶ totalStack F` given by `s` is an equivalence on the fibre over every object `T`. -/
@[blueprint "total_stack_presheaf_lift_fiber_is_equivalence"]
theorem totalStackPresheafLift_fiber_isEquivalence
    {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}} (p : Y ⟶ X)
    (G F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (u : ((Pseudofunctor.CoGrothendieck.map p).op ⋙ G).sections)
    (hu : (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map p).op G u).IsEquivalence)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (hinj : ∀ {y' y : Y.CoGrothendieck}
      (f : (Pseudofunctor.CoGrothendieck.map p).obj y' ⟶ (Pseudofunctor.CoGrothendieck.map p).obj y),
      s y' = F.map f.op (s y) → u.1 (op y') = G.map f.op (u.1 (op y)))
    (hsurj : ∀ (x : X.CoGrothendieck) (t : F.obj (op x)),
      ∃ (y : Y.CoGrothendieck) (φ : (Pseudofunctor.CoGrothendieck.map p).obj y ⟶ x),
        IsIso φ ∧ s y = F.map φ.op t)
    (T : C) :
    ((totalStackPresheafLift p F s hs).app ⟨op T⟩).toFunctor.IsEquivalence := by
  have hfaithful := totalStackPresheafLift_fiber_faithful p G F u hu.faithful s hs T
  have hfull := totalStackPresheafLift_fiber_full p G F u hu.full s hs hinj T
  have hessentiallySurjective := totalStackPresheafLift_fiber_essSurj p F s hs hsurj T
  exact
    { faithful := hfaithful
      full := hfull
      essSurj := hessentiallySurjective }

end HodgeAtoms.Stack
