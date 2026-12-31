module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open scoped CategoryTheory.Obj TensorProduct MonObj

namespace HodgeAtoms

universe u

/-- Transport of an action map along isomorphisms preserves the intertwining square for a morphism of module objects. -/
theorem frameTransportActionMap {C : Type*} [Category* C] [MonoidalCategory C]
    {G H W W' A A' : C} [MonObj G] [ModObj G W] [ModObj G W']
    (e : G ≅ H) (i : W ≅ A) (i' : W' ≅ A') (u : W ⟶ W') [IsModHom G u]
    (v : A ⟶ A') (hv : v ≫ i'.inv = i.inv ≫ u) :
    ((e.inv ⊗ₘ i.inv) ≫ γ[G,W] ≫ i.hom) ≫ v =
      (H ◁ v) ≫ (e.inv ⊗ₘ i'.inv) ≫ γ[G,W'] ≫ i'.hom := by
  have h : i.hom ≫ v = u ≫ i'.hom := by
    apply (cancel_mono i'.inv).1
    rw [Category.assoc, hv, i.hom_inv_id_assoc, Category.assoc, i'.hom_inv_id, Category.comp_id]
  have he : γ[G,W] ≫ u = (𝟙 G ⊗ₘ u) ≫ γ[G,W'] := by
    rw [id_tensorHom]
    exact IsModHom.smul_hom (A := G) (f := u)
  rw [Category.assoc, Category.assoc, h, ← Category.assoc γ[G,W], he,
    ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, hv, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- For affine schemes acted on by a common affine group, coordinate action maps are natural for equivariant scheme maps. The coordinate formula uses the left action and requires no commutativity of the group. -/
theorem frameActionOnFunctions {R H : Type u} [CommRing R] [CommRing H] [Algebra R H]
    {C : Type*} [Category* C] [MonoidalCategory C]
    (F : (CommAlgCat.{u} R)ᵒᵖ ⥤ C) [F.Full] [F.Faithful] [F.OplaxMonoidal]
    {G : C} [MonObj G]
    (e : G ≅ F.obj (op (CommAlgCat.of R H)))
    {I : Type*} (W : I → C) [∀ j, ModObj G (W j)]
    (A : I → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (i : ∀ j, W j ≅ F.obj (op (CommAlgCat.of R (A j)))) :
    let B := op (CommAlgCat.of R H)
    let D := fun j => op (CommAlgCat.of R (A j))
    ∃ θ : ∀ j, A j →ₐ[R] H ⊗[R] A j,
      (∀ j, F.map (CommAlgCat.ofHom (θ j)).op = Functor.OplaxMonoidal.δ F B (D j) ≫
        (e.inv ⊗ₘ (i j).inv) ≫ γ[G,W j] ≫ (i j).hom) ∧
      ∀ j k (u : W j ⟶ W k) [IsModHom G u] (f : A k →ₐ[R] A j),
        F.map (CommAlgCat.ofHom f).op ≫ (i k).inv = (i j).inv ≫ u →
        ∀ x, θ j (f x) = Algebra.TensorProduct.map (AlgHom.id R H) f (θ k x) := by
  intro B D
  let m (j : I) := (e.inv ⊗ₘ (i j).inv) ≫ γ[G,W j] ≫ (i j).hom
  let l (j : I) : B ⊗ D j ⟶ D j := F.preimage (Functor.OplaxMonoidal.δ F B (D j) ≫ m j)
  have hl (j : I) : F.map (l j) = Functor.OplaxMonoidal.δ F B (D j) ≫ m j :=
    F.map_preimage _
  refine ⟨fun j => (l j).unop.hom, hl, ?_⟩
  intro j k u hu f hf x
  let a : D j ⟶ D k := (CommAlgCat.ofHom f).op
  have he : l j ≫ a = (B ◁ a) ≫ l k := by
    apply F.map_injective
    rw [Functor.map_comp, Functor.map_comp, hl, hl, Category.assoc,
      ← Functor.OplaxMonoidal.δ_natural_right_assoc]
    exact congrArg (Functor.OplaxMonoidal.δ F B (D j) ≫ ·)
      (frameTransportActionMap e (i j) (i k) u (F.map a) hf)
  exact congrArg (fun g : B ⊗ D j ⟶ D k => g.unop.hom x) he

end HodgeAtoms
