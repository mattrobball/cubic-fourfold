module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Algebra.Ring.Defs

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory A] [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] [F.Faithful]

section Square

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] [F.Faithful] in
/-- A square of functors commuting up to isomorphism, read on morphisms. -/
theorem map_square_map {A₂ : Type u₄} [Category.{v₃} A₂] {B₂ : Type u₅} [Category.{v₄} B₂]
    {F : A ⥤ B} {F₂ : A₂ ⥤ B₂} {R : A ⥤ A₂} {R' : B ⥤ B₂} (θ : R ⋙ F₂ ≅ F ⋙ R')
    {x y : A} (g : x ⟶ y) :
    F₂.map (R.map g) = θ.hom.app x ≫ R'.map (F.map g) ≫ θ.inv.app y :=
  (NatIso.naturality_2 θ g).symm

end Square

section Single

variable {S : A ⥤ A} {T : B ⥤ B} (α : S ⋙ F ≅ F ⋙ T)

omit [F.Faithful] in
/-- The unit comparison of a transported endofunctor. -/
private theorem ε_map_scalar_ε [S.LaxMonoidal] [T.LaxMonoidal] [NatTrans.IsMonoidal α.hom] :
    ε F ≫ F.map (ε S) = (ε T ≫ T.map (ε F)) ≫ α.inv.app (𝟙_ A) := by
  have h := NatTrans.IsMonoidal.unit (τ := α.hom)
  simp only [Functor.LaxMonoidal.comp_ε] at h
  rw [← h]
  simp

omit [F.Faithful] in
/-- The tensor comparison of a transported endofunctor. -/
private theorem μ_map_scalar_μ [S.LaxMonoidal] [T.LaxMonoidal] [NatTrans.IsMonoidal α.hom] (x y : A) :
    μ F (S.obj x) (S.obj y) ≫ F.map (μ S x y) =
      (α.hom.app x ⊗ₘ α.hom.app y) ≫ μ T (F.obj x) (F.obj y) ≫ T.map (μ F x y) ≫
        α.inv.app (x ⊗ y) := by
  have h := NatTrans.IsMonoidal.tensor (τ := α.hom) x y
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
  rw [← reassoc_of% h]
  simp

end Single

variable {Λ : Type u₃} [CommRing Λ] {S : Λ → (A ⥤ A)} {T : Λ → (B ⥤ B)}
  (α : ∀ s, S s ⋙ F ≅ F ⋙ T s)

section Eq

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] [F.Faithful] [CommRing Λ] in
/-- Transport of an equality of scalars through the comparisons. -/
theorem map_scalar_eqToHom {a b : Λ} (h : a = b) (x : A) :
    F.map (eqToHom (congrArg (fun c => (S c).obj x) h)) =
      (α a).hom.app x ≫ eqToHom (congrArg (fun c => (T c).obj (F.obj x)) h) ≫
        (α b).inv.app x := by
  subst h
  simp

end Eq

section Add

variable (addS : ∀ s t, S (s + t) ≅ S s ⊗ S t) (addT : ∀ s t, T (s + t) ≅ T s ⊗ T t)
  (hadd : ∀ s t x, F.map ((addS s t).hom.app x) =
    (α (s + t)).hom.app x ≫ (addT s t).hom.app (F.obj x) ≫
      ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫ μ F ((S s).obj x) ((S t).obj x))
include hadd

omit [F.Faithful] in
/-- Cancelled form of the transported addition comparison. -/
private theorem inv_map_scalarAdd (s t : Λ) (x : A) :
    (α (s + t)).inv.app x ≫ F.map ((addS s t).hom.app x) =
      (addT s t).hom.app (F.obj x) ≫ ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫
        μ F ((S s).obj x) ((S t).obj x) := by
  rw [hadd]
  exact (α (s + t)).inv_hom_id_app_assoc x _

/-- Addition and the unit comparisons. -/
theorem transport_scalarAdd_unit [∀ s, (S s).LaxMonoidal] [∀ s, (T s).LaxMonoidal]
    [∀ s, NatTrans.IsMonoidal (α s).hom]
    (hM : ∀ s t, ε (T (s + t)) ≫ (addT s t).hom.app (𝟙_ B) =
      (λ_ (𝟙_ B)).inv ≫ (ε (T s) ⊗ₘ ε (T t)))
    (s t : Λ) :
    ε (S (s + t)) ≫ (addS s t).hom.app (𝟙_ A) =
      (λ_ (𝟙_ A)).inv ≫ (ε (S s) ⊗ₘ ε (S t)) := by
  apply F.map_injective
  apply (cancel_epi (ε F)).mp
  have hn : (T (s + t)).map (ε F) ≫ (addT s t).hom.app (F.obj (𝟙_ A)) =
      (addT s t).hom.app (𝟙_ B) ≫ ((T s).map (ε F) ⊗ₘ (T t).map (ε F)) := by
    have := (addT s t).hom.naturality (ε F)
    rwa [Monoidal.tensorObj_map] at this
  have hl : ε F ≫ F.map (λ_ (𝟙_ A)).inv =
      (λ_ (𝟙_ B)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ A) (𝟙_ A) := by
    rw [Functor.Monoidal.map_leftUnitor_inv, leftUnitor_inv_naturality_assoc, tensorHom_def']
    simp only [Category.assoc]
  have hr : ε F ≫ F.map ((λ_ (𝟙_ A)).inv ≫ (ε (S s) ⊗ₘ ε (S t))) =
      (λ_ (𝟙_ B)).inv ≫ ((ε F ≫ F.map (ε (S s))) ⊗ₘ (ε F ≫ F.map (ε (S t)))) ≫
        μ F ((S s).obj (𝟙_ A)) ((S t).obj (𝟙_ A)) := by
    rw [F.map_comp, reassoc_of% hl, ← Functor.LaxMonoidal.μ_natural,
      tensorHom_comp_tensorHom_assoc]
  rw [hr, F.map_comp, reassoc_of% (ε_map_scalar_ε F (α (s + t))),
    inv_map_scalarAdd F α addS addT hadd, reassoc_of% hn, reassoc_of% (hM s t),
    ε_map_scalar_ε F (α s), ε_map_scalar_ε F (α t), tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]

/-- Addition and the tensor comparisons. -/
theorem transport_scalarAdd_tensor [BraidedCategory A] [BraidedCategory B]
    (hF : ∀ X Y : A, μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    [∀ s, (S s).LaxMonoidal] [∀ s, (T s).LaxMonoidal] [∀ s, NatTrans.IsMonoidal (α s).hom]
    (hM : ∀ s t (x y : B), μ (T (s + t)) x y ≫ (addT s t).hom.app (x ⊗ y) =
      ((addT s t).hom.app x ⊗ₘ (addT s t).hom.app y) ≫
        tensorμ ((T s).obj x) ((T t).obj x) ((T s).obj y) ((T t).obj y) ≫
        (μ (T s) x y ⊗ₘ μ (T t) x y))
    (s t : Λ) (x y : A) :
    μ (S (s + t)) x y ≫ (addS s t).hom.app (x ⊗ y) =
      ((addS s t).hom.app x ⊗ₘ (addS s t).hom.app y) ≫
        tensorμ ((S s).obj x) ((S t).obj x) ((S s).obj y) ((S t).obj y) ≫
        (μ (S s) x y ⊗ₘ μ (S t) x y) := by
  letI : F.LaxBraided := { (inferInstance : F.LaxMonoidal) with braided := hF }
  apply F.map_injective
  apply (cancel_epi (Functor.Monoidal.μIso F ((S (s + t)).obj x) ((S (s + t)).obj y)).hom).mp
  simp only [Functor.Monoidal.μIso_hom]
  have hn : (T (s + t)).map (μ F x y) ≫ (addT s t).hom.app (F.obj (x ⊗ y)) =
      (addT s t).hom.app (F.obj x ⊗ F.obj y) ≫ ((T s).map (μ F x y) ⊗ₘ (T t).map (μ F x y)) := by
    have := (addT s t).hom.naturality (μ F x y)
    rwa [Monoidal.tensorObj_map] at this
  set ax := (α (s + t)).hom.app x ≫ (addT s t).hom.app (F.obj x) with hax
  set ay := (α (s + t)).hom.app y ≫ (addT s t).hom.app (F.obj y) with hay
  have hx : F.map ((addS s t).hom.app x) =
      ax ≫ ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫ μ F ((S s).obj x) ((S t).obj x) := by
    rw [hadd, hax, Category.assoc]
  have hy : F.map ((addS s t).hom.app y) =
      ay ≫ ((α s).inv.app y ⊗ₘ (α t).inv.app y) ≫ μ F ((S s).obj y) ((S t).obj y) := by
    rw [hadd, hay, Category.assoc]
  have hmu : ∀ u : Λ, ((α u).inv.app x ⊗ₘ (α u).inv.app y) ≫ μ F ((S u).obj x) ((S u).obj y) ≫
      F.map (μ (S u) x y) = μ (T u) (F.obj x) (F.obj y) ≫ (T u).map (μ F x y) ≫
        (α u).inv.app (x ⊗ y) := by
    intro u
    rw [μ_map_scalar_μ F (α u), tensorHom_comp_tensorHom_assoc]
    simp
  have hl : μ F ((S (s + t)).obj x) ((S (s + t)).obj y) ≫
      F.map (μ (S (s + t)) x y ≫ (addS s t).hom.app (x ⊗ y)) =
      (ax ⊗ₘ ay) ≫ tensorμ ((T s).obj (F.obj x)) ((T t).obj (F.obj x))
          ((T s).obj (F.obj y)) ((T t).obj (F.obj y)) ≫
        ((μ (T s) (F.obj x) (F.obj y) ≫ (T s).map (μ F x y) ≫ (α s).inv.app (x ⊗ y)) ⊗ₘ
          (μ (T t) (F.obj x) (F.obj y) ≫ (T t).map (μ F x y) ≫ (α t).inv.app (x ⊗ y))) ≫
        μ F ((S s).obj (x ⊗ y)) ((S t).obj (x ⊗ y)) := by
    rw [F.map_comp, reassoc_of% (μ_map_scalar_μ F (α (s + t)) x y),
      inv_map_scalarAdd F α addS addT hadd, reassoc_of% hn, reassoc_of% (hM s t),
      hax, hay, ← tensorHom_comp_tensorHom]
    simp only [← tensorHom_comp_tensorHom, Category.assoc]
  have hr : μ F ((S (s + t)).obj x) ((S (s + t)).obj y) ≫
      F.map (((addS s t).hom.app x ⊗ₘ (addS s t).hom.app y) ≫
        tensorμ ((S s).obj x) ((S t).obj x) ((S s).obj y) ((S t).obj y) ≫
        (μ (S s) x y ⊗ₘ μ (S t) x y)) =
      (ax ⊗ₘ ay) ≫ tensorμ ((T s).obj (F.obj x)) ((T t).obj (F.obj x))
          ((T s).obj (F.obj y)) ((T t).obj (F.obj y)) ≫
        ((μ (T s) (F.obj x) (F.obj y) ≫ (T s).map (μ F x y) ≫ (α s).inv.app (x ⊗ y)) ⊗ₘ
          (μ (T t) (F.obj x) (F.obj y) ≫ (T t).map (μ F x y) ≫ (α t).inv.app (x ⊗ y))) ≫
        μ F ((S s).obj (x ⊗ y)) ((S t).obj (x ⊗ y)) := by
    rw [F.map_comp, F.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc, hx, hy]
    simp only [Monoidal.tensorObj_obj, ← tensorHom_comp_tensorHom, Category.assoc]
    erw [← reassoc_of% (tensorμ_comp_μ_tensorHom_μ_comp_μ F ((S s).obj x) ((S t).obj x)
        ((S s).obj y) ((S t).obj y)),
      reassoc_of% (tensorμ_natural ((α s).inv.app x) ((α t).inv.app x) ((α s).inv.app y)
        ((α t).inv.app y))]
    rw [← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc]
    erw [hmu, hmu]
    all_goals (simp only [← tensorHom_comp_tensorHom, Category.assoc]; try rfl)
  exact hl.trans hr.symm

/-- Associativity of the transported addition comparison. -/
theorem transport_scalarAdd_assoc
    (hM : ∀ s t r (y : B), (addT (s + t) r).hom.app y ≫
        ((addT s t).hom.app y ▷ (T r).obj y) ≫
        (α_ ((T s).obj y) ((T t).obj y) ((T r).obj y)).hom =
      eqToHom (congrArg (fun a => (T a).obj y) (add_assoc s t r)) ≫
        (addT s (t + r)).hom.app y ≫ ((T s).obj y ◁ (addT t r).hom.app y))
    (s t r : Λ) (x : A) :
    (addS (s + t) r).hom.app x ≫
        ((addS s t).hom.app x ▷ (S r).obj x) ≫
        (α_ ((S s).obj x) ((S t).obj x) ((S r).obj x)).hom =
      eqToHom (congrArg (fun a => (S a).obj x) (add_assoc s t r)) ≫
        (addS s (t + r)).hom.app x ≫ ((S s).obj x ◁ (addS t r).hom.app x) := by
  apply F.map_injective
  have hl : F.map ((addS (s + t) r).hom.app x ≫
        ((addS s t).hom.app x ▷ (S r).obj x) ≫
        (α_ ((S s).obj x) ((S t).obj x) ((S r).obj x)).hom) =
      (α (s + t + r)).hom.app x ≫ (addT (s + t) r).hom.app (F.obj x) ≫
        ((addT s t).hom.app (F.obj x) ▷ (T r).obj (F.obj x)) ≫
        (α_ ((T s).obj (F.obj x)) ((T t).obj (F.obj x)) ((T r).obj (F.obj x))).hom ≫
        ((α s).inv.app x ⊗ₘ ((α t).inv.app x ⊗ₘ (α r).inv.app x)) ≫
        ((F.obj ((S s).obj x)) ◁ μ F ((S t).obj x) ((S r).obj x)) ≫
        μ F ((S s).obj x) ((S t).obj x ⊗ (S r).obj x) := by
    rw [F.map_comp, F.map_comp, hadd]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id, inv_map_scalarAdd F α addS addT hadd]
    have e : ((addT s t).hom.app (F.obj x) ≫ ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫
          μ F ((S s).obj x) ((S t).obj x)) ⊗ₘ (α r).inv.app x =
        ((addT s t).hom.app (F.obj x) ▷ (T r).obj (F.obj x)) ≫
          (((α s).inv.app x ⊗ₘ (α t).inv.app x) ⊗ₘ (α r).inv.app x) ≫
          (μ F ((S s).obj x) ((S t).obj x) ▷ F.obj ((S r).obj x)) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp
    rw [e]
    simp only [Category.assoc]
    erw [Functor.LaxMonoidal.associativity, associator_naturality_assoc]
    all_goals (simp only [tensorHom_id]; try rfl)
  have hr : F.map (eqToHom (congrArg (fun a => (S a).obj x) (add_assoc s t r)) ≫
        (addS s (t + r)).hom.app x ≫ ((S s).obj x ◁ (addS t r).hom.app x)) =
      (α (s + t + r)).hom.app x ≫
        eqToHom (congrArg (fun a => (T a).obj (F.obj x)) (add_assoc s t r)) ≫
        (addT s (t + r)).hom.app (F.obj x) ≫ ((T s).obj (F.obj x) ◁ (addT t r).hom.app (F.obj x)) ≫
        ((α s).inv.app x ⊗ₘ ((α t).inv.app x ⊗ₘ (α r).inv.app x)) ≫
        ((F.obj ((S s).obj x)) ◁ μ F ((S t).obj x) ((S r).obj x)) ≫
        μ F ((S s).obj x) ((S t).obj x ⊗ (S r).obj x) := by
    rw [F.map_comp, F.map_comp, map_scalar_eqToHom F α (add_assoc s t r), hadd]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id, inv_map_scalarAdd F α addS addT hadd]
    have e : (α s).inv.app x ⊗ₘ ((addT t r).hom.app (F.obj x) ≫
          ((α t).inv.app x ⊗ₘ (α r).inv.app x) ≫ μ F ((S t).obj x) ((S r).obj x)) =
        ((T s).obj (F.obj x) ◁ (addT t r).hom.app (F.obj x)) ≫
          ((α s).inv.app x ⊗ₘ ((α t).inv.app x ⊗ₘ (α r).inv.app x)) ≫
          (F.obj ((S s).obj x) ◁ μ F ((S t).obj x) ((S r).obj x)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp
    rw [e]
    simp only [Category.assoc]
    all_goals (simp only [id_tensorHom]; try rfl)
  rw [hl, hr, reassoc_of% (hM s t r (F.obj x))]

/-- Commutativity of the transported addition comparison. -/
theorem transport_scalarAdd_comm [BraidedCategory A] [BraidedCategory B]
    (hF : ∀ X Y : A, μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    (hM : ∀ s t (y : B), (addT s t).hom.app y ≫ (β_ ((T s).obj y) ((T t).obj y)).hom =
      eqToHom (congrArg (fun a => (T a).obj y) (add_comm s t)) ≫ (addT t s).hom.app y)
    (s t : Λ) (x : A) :
    (addS s t).hom.app x ≫ (β_ ((S s).obj x) ((S t).obj x)).hom =
      eqToHom (congrArg (fun a => (S a).obj x) (add_comm s t)) ≫ (addS t s).hom.app x := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, map_scalar_eqToHom F α (add_comm s t), hadd, hadd]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [hF]
  erw [BraidedCategory.braiding_naturality_assoc,
    reassoc_of% (hM s t (F.obj x))]

end Add

section Zero

variable (zeroS : S 0 ≅ 𝟙_ (A ⥤ A)) (zeroT : T 0 ≅ 𝟙_ (B ⥤ B))
  (hzero : ∀ x, F.map (zeroS.hom.app x) =
    (α 0).hom.app x ≫ zeroT.hom.app (F.obj x) ≫ ε F)
include hzero

omit [F.Faithful] in
/-- Cancelled form of the transported zero comparison. -/
private theorem inv_map_scalarZero (x : A) :
    (α 0).inv.app x ≫ F.map (zeroS.hom.app x) = zeroT.hom.app (F.obj x) ≫ ε F := by
  rw [hzero]
  exact (α 0).inv_hom_id_app_assoc x _

/-- Zero and the unit comparisons. -/
theorem transport_scalarZero_unit [∀ s, (S s).LaxMonoidal] [∀ s, (T s).LaxMonoidal]
    [∀ s, NatTrans.IsMonoidal (α s).hom]
    (hM : ε (T 0) ≫ zeroT.hom.app (𝟙_ B) = 𝟙 _) :
    ε (S 0) ≫ zeroS.hom.app (𝟙_ A) = 𝟙 _ := by
  apply F.map_injective
  apply (cancel_epi (ε F)).mp
  have hn : (T 0).map (ε F) ≫ zeroT.hom.app (F.obj (𝟙_ A)) = zeroT.hom.app (𝟙_ B) := by
    have := zeroT.hom.naturality (ε F)
    exact this.trans (Category.comp_id _)
  rw [F.map_comp, reassoc_of% (ε_map_scalar_ε F (α 0)),
    inv_map_scalarZero F α zeroS zeroT hzero, reassoc_of% hn, reassoc_of% hM]
  exact ((congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)).symm

/-- Zero and the tensor comparisons. -/
theorem transport_scalarZero_tensor [∀ s, (S s).LaxMonoidal] [∀ s, (T s).LaxMonoidal]
    [∀ s, NatTrans.IsMonoidal (α s).hom]
    (hM : ∀ x y : B, μ (T 0) x y ≫ zeroT.hom.app (x ⊗ y) =
      (zeroT.hom.app x ⊗ₘ zeroT.hom.app y) ≫ (λ_ (𝟙_ B)).hom)
    (x y : A) :
    μ (S 0) x y ≫ zeroS.hom.app (x ⊗ y) =
      (zeroS.hom.app x ⊗ₘ zeroS.hom.app y) ≫ (λ_ (𝟙_ A)).hom := by
  apply F.map_injective
  apply (cancel_epi (Functor.Monoidal.μIso F ((S 0).obj x) ((S 0).obj y)).hom).mp
  simp only [Functor.Monoidal.μIso_hom]
  have hn : (T 0).map (μ F x y) ≫ zeroT.hom.app (F.obj (x ⊗ y)) =
      zeroT.hom.app (F.obj x ⊗ F.obj y) := by
    have := zeroT.hom.naturality (μ F x y)
    exact this.trans (Category.comp_id _)
  have hu : (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom =
      (λ_ (𝟙_ B)).hom ≫ ε F := by
    rw [tensorHom_def']
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]
  have hr : μ F ((S 0).obj x) ((S 0).obj y) ≫
      F.map ((zeroS.hom.app x ⊗ₘ zeroS.hom.app y) ≫ (λ_ (𝟙_ A)).hom) =
      (F.map (zeroS.hom.app x) ⊗ₘ F.map (zeroS.hom.app y)) ≫ μ F (𝟙_ A) (𝟙_ A) ≫
        F.map (λ_ (𝟙_ A)).hom := by
    rw [F.map_comp]
    exact (Functor.LaxMonoidal.μ_natural_assoc F _ _ _).symm
  rw [hr, F.map_comp, reassoc_of% (μ_map_scalar_μ F (α 0) x y),
    inv_map_scalarZero F α zeroS zeroT hzero, reassoc_of% hn, reassoc_of% (hM _ _), hzero, hzero]
  simp only [← tensorHom_comp_tensorHom, Category.assoc, hu]

end Zero

section AddZero

variable (addS : ∀ s t, S (s + t) ≅ S s ⊗ S t) (addT : ∀ s t, T (s + t) ≅ T s ⊗ T t)
  (hadd : ∀ s t x, F.map ((addS s t).hom.app x) =
    (α (s + t)).hom.app x ≫ (addT s t).hom.app (F.obj x) ≫
      ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫ μ F ((S s).obj x) ((S t).obj x))
  (zeroS : S 0 ≅ 𝟙_ (A ⥤ A)) (zeroT : T 0 ≅ 𝟙_ (B ⥤ B))
  (hzero : ∀ x, F.map (zeroS.hom.app x) =
    (α 0).hom.app x ≫ zeroT.hom.app (F.obj x) ≫ ε F)
include hadd hzero

/-- Zero is a left unit for the transported addition comparison. -/
theorem transport_scalarZero_add
    (hM : ∀ s (y : B), (addT 0 s).hom.app y ≫ (zeroT.hom.app y ▷ (T s).obj y) ≫
        (λ_ ((T s).obj y)).hom =
      eqToHom (congrArg (fun a => (T a).obj y) (zero_add s)))
    (s : Λ) (x : A) :
    (addS 0 s).hom.app x ≫ (zeroS.hom.app x ▷ (S s).obj x) ≫ (λ_ ((S s).obj x)).hom =
      eqToHom (congrArg (fun a => (S a).obj x) (zero_add s)) := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, hadd, map_scalar_eqToHom F α (zero_add s)]
  simp only [Category.assoc]
  have hu : (ε F ⊗ₘ (α s).inv.app x) ≫ μ F (𝟙_ A) ((S s).obj x) ≫ F.map (λ_ ((S s).obj x)).hom =
      (λ_ ((T s).obj (F.obj x))).hom ≫ (α s).inv.app x := by
    rw [tensorHom_def']
    simp only [Category.assoc]
    erw [← Functor.LaxMonoidal.left_unitality]
    exact leftUnitor_naturality _
  have e : (zeroT.hom.app (F.obj x) ≫ ε F) ⊗ₘ (α s).inv.app x =
      (zeroT.hom.app (F.obj x) ▷ (T s).obj (F.obj x)) ≫ (ε F ⊗ₘ (α s).inv.app x) := by
    rw [← tensorHom_id]
    exact (tensorHom_comp_tensorHom (zeroT.hom.app (F.obj x)) (𝟙 ((T s).obj (F.obj x))) (ε F)
      ((α s).inv.app x)).trans (by rw [Category.id_comp]) |>.symm
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  erw [Category.comp_id, inv_map_scalarZero F α zeroS zeroT hzero]
  rw [e, Category.assoc]
  erw [hu,
    reassoc_of% (hM s (F.obj x))]

/-- Zero is a right unit for the transported addition comparison. -/
theorem transport_scalarAdd_zero
    (hM : ∀ s (y : B), (addT s 0).hom.app y ≫ ((T s).obj y ◁ zeroT.hom.app y) ≫
        (ρ_ ((T s).obj y)).hom =
      eqToHom (congrArg (fun a => (T a).obj y) (add_zero s)))
    (s : Λ) (x : A) :
    (addS s 0).hom.app x ≫ ((S s).obj x ◁ zeroS.hom.app x) ≫ (ρ_ ((S s).obj x)).hom =
      eqToHom (congrArg (fun a => (S a).obj x) (add_zero s)) := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, hadd, map_scalar_eqToHom F α (add_zero s)]
  simp only [Category.assoc]
  have hu : ((α s).inv.app x ⊗ₘ ε F) ≫ μ F ((S s).obj x) (𝟙_ A) ≫ F.map (ρ_ ((S s).obj x)).hom =
      (ρ_ ((T s).obj (F.obj x))).hom ≫ (α s).inv.app x := by
    rw [tensorHom_def]
    simp only [Category.assoc]
    have h := Functor.LaxMonoidal.right_unitality F ((S s).obj x)
    exact (congrArg (((α s).inv.app x ▷ 𝟙_ B) ≫ ·) h.symm).trans (rightUnitor_naturality _)
  have e : (α s).inv.app x ⊗ₘ (zeroT.hom.app (F.obj x) ≫ ε F) =
      ((T s).obj (F.obj x) ◁ zeroT.hom.app (F.obj x)) ≫ ((α s).inv.app x ⊗ₘ ε F) := by
    rw [← id_tensorHom]
    exact (tensorHom_comp_tensorHom (𝟙 ((T s).obj (F.obj x))) (zeroT.hom.app (F.obj x))
      ((α s).inv.app x) (ε F)).trans (by rw [Category.id_comp]) |>.symm
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
  erw [Category.comp_id, inv_map_scalarZero F α zeroS zeroT hzero]
  rw [e, Category.assoc]
  erw [hu,
    reassoc_of% (hM s (F.obj x))]

end AddZero

section Mul

variable (mulS : ∀ s t, S (s * t) ≅ S t ⋙ S s) (mulT : ∀ s t, T (s * t) ≅ T t ⋙ T s)
  (hmul : ∀ s t x, F.map ((mulS s t).hom.app x) =
    (α (s * t)).hom.app x ≫ (mulT s t).hom.app (F.obj x) ≫ (T s).map ((α t).inv.app x) ≫
      (α s).inv.app ((S t).obj x))
include hmul

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] [F.Faithful] in
/-- Cancelled form of the transported multiplication comparison. -/
private theorem inv_map_scalarMul (s t : Λ) (x : A) :
    (α (s * t)).inv.app x ≫ F.map ((mulS s t).hom.app x) =
      (mulT s t).hom.app (F.obj x) ≫ (T s).map ((α t).inv.app x) ≫
        (α s).inv.app ((S t).obj x) := by
  rw [hmul]
  exact (α (s * t)).inv_hom_id_app_assoc x _

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] in
/-- Associativity of the transported multiplication comparison. -/
theorem transport_scalarMul_assoc
    (hM : ∀ s t r (y : B), (mulT (s * t) r).hom.app y ≫ (mulT s t).hom.app ((T r).obj y) =
      eqToHom (congrArg (fun a => (T a).obj y) (mul_assoc s t r)) ≫
        (mulT s (t * r)).hom.app y ≫ (T s).map ((mulT t r).hom.app y))
    (s t r : Λ) (x : A) :
    (mulS (s * t) r).hom.app x ≫ (mulS s t).hom.app ((S r).obj x) =
      eqToHom (congrArg (fun a => (S a).obj x) (mul_assoc s t r)) ≫
        (mulS s (t * r)).hom.app x ≫ (S s).map ((mulS t r).hom.app x) := by
  apply F.map_injective
  have hn : (T (s * t)).map ((α r).inv.app x) ≫ (mulT s t).hom.app (F.obj ((S r).obj x)) =
      (mulT s t).hom.app ((T r).obj (F.obj x)) ≫ (T s).map ((T t).map ((α r).inv.app x)) :=
    (mulT s t).hom.naturality ((α r).inv.app x)
  have hl : F.map ((mulS (s * t) r).hom.app x ≫ (mulS s t).hom.app ((S r).obj x)) =
      (α (s * t * r)).hom.app x ≫ (mulT (s * t) r).hom.app (F.obj x) ≫
        (mulT s t).hom.app ((T r).obj (F.obj x)) ≫ (T s).map ((T t).map ((α r).inv.app x)) ≫
        (T s).map ((α t).inv.app ((S r).obj x)) ≫ (α s).inv.app ((S t).obj ((S r).obj x)) := by
    rw [F.map_comp, hmul]
    simp only [Category.assoc]
    rw [inv_map_scalarMul F α mulS mulT hmul, reassoc_of% hn]
  have hr : F.map (eqToHom (congrArg (fun a => (S a).obj x) (mul_assoc s t r)) ≫
        (mulS s (t * r)).hom.app x ≫ (S s).map ((mulS t r).hom.app x)) =
      (α (s * t * r)).hom.app x ≫
        eqToHom (congrArg (fun a => (T a).obj (F.obj x)) (mul_assoc s t r)) ≫
        (mulT s (t * r)).hom.app (F.obj x) ≫ (T s).map ((mulT t r).hom.app (F.obj x)) ≫
        (T s).map ((T t).map ((α r).inv.app x)) ≫
        (T s).map ((α t).inv.app ((S r).obj x)) ≫ (α s).inv.app ((S t).obj ((S r).obj x)) := by
    rw [F.map_comp, F.map_comp, map_scalar_eqToHom F α (mul_assoc s t r), hmul, map_square_map (α s)]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← (T s).map_comp_assoc, inv_map_scalarMul F α mulS mulT hmul]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  rw [hl, hr, reassoc_of% (hM s t r (F.obj x))]

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] in
/-- One is a left unit for the transported multiplication comparison. -/
theorem transport_scalarOne_mul (oneS : S 1 ≅ 𝟭 A) (oneT : T 1 ≅ 𝟭 B)
    (hone : ∀ x, F.map (oneS.hom.app x) = (α 1).hom.app x ≫ oneT.hom.app (F.obj x))
    (hM : ∀ s (y : B), (mulT 1 s).hom.app y ≫ oneT.hom.app ((T s).obj y) =
      eqToHom (congrArg (fun a => (T a).obj y) (one_mul s)))
    (s : Λ) (x : A) :
    (mulS 1 s).hom.app x ≫ oneS.hom.app ((S s).obj x) =
      eqToHom (congrArg (fun a => (S a).obj x) (one_mul s)) := by
  apply F.map_injective
  have hn : (T 1).map ((α s).inv.app x) ≫ oneT.hom.app (F.obj ((S s).obj x)) =
      oneT.hom.app ((T s).obj (F.obj x)) ≫ (α s).inv.app x :=
    oneT.hom.naturality ((α s).inv.app x)
  rw [F.map_comp, hmul, hone, map_scalar_eqToHom F α (one_mul s)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [hn, reassoc_of% (hM s (F.obj x))]

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] in
/-- One is a right unit for the transported multiplication comparison. -/
theorem transport_scalarMul_one (oneS : S 1 ≅ 𝟭 A) (oneT : T 1 ≅ 𝟭 B)
    (hone : ∀ x, F.map (oneS.hom.app x) = (α 1).hom.app x ≫ oneT.hom.app (F.obj x))
    (hM : ∀ s (y : B), (mulT s 1).hom.app y ≫ (T s).map (oneT.hom.app y) =
      eqToHom (congrArg (fun a => (T a).obj y) (mul_one s)))
    (s : Λ) (x : A) :
    (mulS s 1).hom.app x ≫ (S s).map (oneS.hom.app x) =
      eqToHom (congrArg (fun a => (S a).obj x) (mul_one s)) := by
  apply F.map_injective
  have h1 : (α 1).inv.app x ≫ F.map (oneS.hom.app x) = oneT.hom.app (F.obj x) := by
    rw [hone]
    exact (α 1).inv_hom_id_app_assoc x _
  rw [F.map_comp, hmul, map_square_map (α s), map_scalar_eqToHom F α (mul_one s)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← (T s).map_comp_assoc, h1, reassoc_of% (hM s (F.obj x))]
  rfl

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] in
/-- Distributivity of multiplication by a sum on the left factor. -/
theorem transport_scalarAdd_mul [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    (addS : ∀ s t, S (s + t) ≅ S s ⊗ S t) (addT : ∀ s t, T (s + t) ≅ T s ⊗ T t)
    (hadd : ∀ s t x, F.map ((addS s t).hom.app x) =
      (α (s + t)).hom.app x ≫ (addT s t).hom.app (F.obj x) ≫
        ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫ μ F ((S s).obj x) ((S t).obj x))
    (hM : ∀ s t r (y : B), (mulT (s + t) r).hom.app y ≫ (addT s t).hom.app ((T r).obj y) =
      eqToHom (congrArg (fun a => (T a).obj y) (add_mul s t r)) ≫
        (addT (s * r) (t * r)).hom.app y ≫ ((mulT s r).hom.app y ⊗ₘ (mulT t r).hom.app y))
    (s t r : Λ) (x : A) :
    (mulS (s + t) r).hom.app x ≫ (addS s t).hom.app ((S r).obj x) =
      eqToHom (congrArg (fun a => (S a).obj x) (add_mul s t r)) ≫
        (addS (s * r) (t * r)).hom.app x ≫ ((mulS s r).hom.app x ⊗ₘ (mulS t r).hom.app x) := by
  apply F.map_injective
  have hn : (T (s + t)).map ((α r).inv.app x) ≫ (addT s t).hom.app (F.obj ((S r).obj x)) =
      (addT s t).hom.app ((T r).obj (F.obj x)) ≫
        ((T s).map ((α r).inv.app x) ⊗ₘ (T t).map ((α r).inv.app x)) := by
    have := (addT s t).hom.naturality ((α r).inv.app x)
    rwa [Monoidal.tensorObj_map] at this
  have hl : F.map ((mulS (s + t) r).hom.app x ≫ (addS s t).hom.app ((S r).obj x)) =
      (α ((s + t) * r)).hom.app x ≫ (mulT (s + t) r).hom.app (F.obj x) ≫
        (addT s t).hom.app ((T r).obj (F.obj x)) ≫
        (((T s).map ((α r).inv.app x) ≫ (α s).inv.app ((S r).obj x)) ⊗ₘ
          ((T t).map ((α r).inv.app x) ≫ (α t).inv.app ((S r).obj x))) ≫
        μ F ((S s).obj ((S r).obj x)) ((S t).obj ((S r).obj x)) := by
    rw [F.map_comp, hmul]
    simp only [Category.assoc]
    rw [inv_map_scalarAdd F α addS addT hadd, reassoc_of% hn, tensorHom_comp_tensorHom_assoc]
  have hr : F.map (eqToHom (congrArg (fun a => (S a).obj x) (add_mul s t r)) ≫
        (addS (s * r) (t * r)).hom.app x ≫
          ((mulS s r).hom.app x ⊗ₘ (mulS t r).hom.app x)) =
      (α ((s + t) * r)).hom.app x ≫
        eqToHom (congrArg (fun a => (T a).obj (F.obj x)) (add_mul s t r)) ≫
        (addT (s * r) (t * r)).hom.app (F.obj x) ≫
        ((mulT s r).hom.app (F.obj x) ⊗ₘ (mulT t r).hom.app (F.obj x)) ≫
        (((T s).map ((α r).inv.app x) ≫ (α s).inv.app ((S r).obj x)) ⊗ₘ
          ((T t).map ((α r).inv.app x) ≫ (α t).inv.app ((S r).obj x))) ≫
        μ F ((S s).obj ((S r).obj x)) ((S t).obj ((S r).obj x)) := by
    rw [F.map_comp, F.map_comp, map_scalar_eqToHom F α (add_mul s t r), hadd]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
      inv_map_scalarMul F α mulS mulT hmul, inv_map_scalarMul F α mulS mulT hmul,
      tensorHom_comp_tensorHom_assoc]
    rfl
  rw [hl, hr, reassoc_of% (hM s t r (F.obj x))]

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] in
/-- Distributivity of multiplication over a sum on the right factor. -/
theorem transport_scalarMul_add [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    [∀ s, (S s).Monoidal] [∀ s, (T s).Monoidal] [∀ s, NatTrans.IsMonoidal (α s).hom]
    (addS : ∀ s t, S (s + t) ≅ S s ⊗ S t) (addT : ∀ s t, T (s + t) ≅ T s ⊗ T t)
    (hadd : ∀ s t x, F.map ((addS s t).hom.app x) =
      (α (s + t)).hom.app x ≫ (addT s t).hom.app (F.obj x) ≫
        ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫ μ F ((S s).obj x) ((S t).obj x))
    (hM : ∀ s t r (y : B), (mulT s (t + r)).hom.app y ≫ (T s).map ((addT t r).hom.app y) ≫
        δ (T s) ((T t).obj y) ((T r).obj y) =
      eqToHom (congrArg (fun a => (T a).obj y) (mul_add s t r)) ≫
        (addT (s * t) (s * r)).hom.app y ≫ ((mulT s t).hom.app y ⊗ₘ (mulT s r).hom.app y))
    (s t r : Λ) (x : A) :
    (mulS s (t + r)).hom.app x ≫ (S s).map ((addS t r).hom.app x) ≫
        δ (S s) ((S t).obj x) ((S r).obj x) =
      eqToHom (congrArg (fun a => (S a).obj x) (mul_add s t r)) ≫
        (addS (s * t) (s * r)).hom.app x ≫ ((mulS s t).hom.app x ⊗ₘ (mulS s r).hom.app x) := by
  apply (cancel_mono (μ (S s) ((S t).obj x) ((S r).obj x))).mp
  simp only [Category.assoc, Functor.Monoidal.δ_μ]
  erw [Category.comp_id]
  apply F.map_injective
  have hM' : (mulT s (t + r)).hom.app (F.obj x) ≫ (T s).map ((addT t r).hom.app (F.obj x)) =
      eqToHom (congrArg (fun a => (T a).obj (F.obj x)) (mul_add s t r)) ≫
        (addT (s * t) (s * r)).hom.app (F.obj x) ≫
        ((mulT s t).hom.app (F.obj x) ⊗ₘ (mulT s r).hom.app (F.obj x)) ≫
        μ (T s) ((T t).obj (F.obj x)) ((T r).obj (F.obj x)) := by
    have := congrArg (· ≫ μ (T s) ((T t).obj (F.obj x)) ((T r).obj (F.obj x)))
      (hM s t r (F.obj x))
    simp only [Category.assoc, Functor.Monoidal.δ_μ] at this
    erw [Category.comp_id] at this
    exact this
  have hmu : ((mulT s t).hom.app (F.obj x) ⊗ₘ (mulT s r).hom.app (F.obj x)) ≫
      μ (T s) ((T t).obj (F.obj x)) ((T r).obj (F.obj x)) ≫
      (T s).map (((α t).inv.app x ⊗ₘ (α r).inv.app x) ≫ μ F ((S t).obj x) ((S r).obj x)) ≫
      (α s).inv.app ((S t).obj x ⊗ (S r).obj x) =
      (((mulT s t).hom.app (F.obj x) ≫ (T s).map ((α t).inv.app x) ≫ (α s).inv.app ((S t).obj x)) ⊗ₘ
        ((mulT s r).hom.app (F.obj x) ≫ (T s).map ((α r).inv.app x) ≫
          (α s).inv.app ((S r).obj x))) ≫
      μ F ((S s).obj ((S t).obj x)) ((S s).obj ((S r).obj x)) ≫
      F.map (μ (S s) ((S t).obj x) ((S r).obj x)) := by
    rw [μ_map_scalar_μ F (α s), (T s).map_comp]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id, Category.comp_id]
    rfl
  have hl : F.map ((mulS s (t + r)).hom.app x ≫ (S s).map ((addS t r).hom.app x)) =
      (α (s * (t + r))).hom.app x ≫ (mulT s (t + r)).hom.app (F.obj x) ≫
        (T s).map ((addT t r).hom.app (F.obj x)) ≫
        (T s).map (((α t).inv.app x ⊗ₘ (α r).inv.app x) ≫ μ F ((S t).obj x) ((S r).obj x)) ≫
        (α s).inv.app ((S t).obj x ⊗ (S r).obj x) := by
    rw [F.map_comp, hmul, map_square_map (α s)]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← (T s).map_comp_assoc, inv_map_scalarAdd F α addS addT hadd, (T s).map_comp]
    simp only [Category.assoc]
    rfl
  have hr : F.map (eqToHom (congrArg (fun a => (S a).obj x) (mul_add s t r)) ≫
        (addS (s * t) (s * r)).hom.app x ≫
          ((mulS s t).hom.app x ⊗ₘ (mulS s r).hom.app x) ≫
            μ (S s) ((S t).obj x) ((S r).obj x)) =
      (α (s * (t + r))).hom.app x ≫
        eqToHom (congrArg (fun a => (T a).obj (F.obj x)) (mul_add s t r)) ≫
        (addT (s * t) (s * r)).hom.app (F.obj x) ≫
        (((mulT s t).hom.app (F.obj x) ≫ (T s).map ((α t).inv.app x) ≫
            (α s).inv.app ((S t).obj x)) ⊗ₘ
          ((mulT s r).hom.app (F.obj x) ≫ (T s).map ((α r).inv.app x) ≫
            (α s).inv.app ((S r).obj x))) ≫
        μ F ((S s).obj ((S t).obj x)) ((S s).obj ((S r).obj x)) ≫
        F.map (μ (S s) ((S t).obj x) ((S r).obj x)) := by
    rw [F.map_comp, F.map_comp, F.map_comp, map_scalar_eqToHom F α (mul_add s t r), hadd]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      inv_map_scalarMul F α mulS mulT hmul, inv_map_scalarMul F α mulS mulT hmul]
    rfl
  rw [hl, hr, reassoc_of% hM', hmu]

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] in
/-- Multiplication by zero on the right. -/
theorem transport_scalarMul_zero [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    [∀ s, (S s).Monoidal] [∀ s, (T s).Monoidal] [∀ s, NatTrans.IsMonoidal (α s).hom]
    (zeroS : S 0 ≅ 𝟙_ (A ⥤ A)) (zeroT : T 0 ≅ 𝟙_ (B ⥤ B))
    (hzero : ∀ x, F.map (zeroS.hom.app x) =
      (α 0).hom.app x ≫ zeroT.hom.app (F.obj x) ≫ ε F)
    (hM : ∀ s (y : B), (mulT s 0).hom.app y ≫ (T s).map (zeroT.hom.app y) ≫ η (T s) =
      eqToHom (congrArg (fun a => (T a).obj y) (mul_zero s)) ≫ zeroT.hom.app y)
    (s : Λ) (x : A) :
    (mulS s 0).hom.app x ≫ (S s).map (zeroS.hom.app x) ≫ η (S s) =
      eqToHom (congrArg (fun a => (S a).obj x) (mul_zero s)) ≫ zeroS.hom.app x := by
  apply (cancel_mono (ε (S s))).mp
  simp only [Category.assoc, Functor.Monoidal.η_ε]
  erw [Category.comp_id]
  apply F.map_injective
  have hM' : (mulT s 0).hom.app (F.obj x) ≫ (T s).map (zeroT.hom.app (F.obj x)) =
      eqToHom (congrArg (fun a => (T a).obj (F.obj x)) (mul_zero s)) ≫
        zeroT.hom.app (F.obj x) ≫ ε (T s) := by
    have := congrArg (· ≫ ε (T s)) (hM s (F.obj x))
    simp only [Category.assoc, Functor.Monoidal.η_ε] at this
    erw [Category.comp_id] at this
    exact this
  have hl : F.map ((mulS s 0).hom.app x ≫ (S s).map (zeroS.hom.app x)) =
      (α (s * 0)).hom.app x ≫ (mulT s 0).hom.app (F.obj x) ≫
        (T s).map (zeroT.hom.app (F.obj x)) ≫ (T s).map (ε F) ≫ (α s).inv.app (𝟙_ A) := by
    rw [F.map_comp, hmul, map_square_map (α s)]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← (T s).map_comp_assoc, inv_map_scalarZero F α zeroS zeroT hzero]
    erw [(T s).map_comp]
    simp only [Category.assoc]
    rfl
  have hr : F.map (eqToHom (congrArg (fun a => (S a).obj x) (mul_zero s)) ≫
        zeroS.hom.app x ≫ ε (S s)) =
      (α (s * 0)).hom.app x ≫
        eqToHom (congrArg (fun a => (T a).obj (F.obj x)) (mul_zero s)) ≫
        zeroT.hom.app (F.obj x) ≫ ε (T s) ≫ (T s).map (ε F) ≫ (α s).inv.app (𝟙_ A) := by
    rw [F.map_comp, F.map_comp, map_scalar_eqToHom F α (mul_zero s), hzero]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [ε_map_scalar_ε F (α s)]
    simp only [Category.assoc]
  rw [hl, hr, reassoc_of% hM']

omit [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal] in
/-- Multiplication by zero on the left. -/
theorem transport_scalarZero_mul [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    (zeroS : S 0 ≅ 𝟙_ (A ⥤ A)) (zeroT : T 0 ≅ 𝟙_ (B ⥤ B))
    (hzero : ∀ x, F.map (zeroS.hom.app x) =
      (α 0).hom.app x ≫ zeroT.hom.app (F.obj x) ≫ ε F)
    (hM : ∀ s (y : B), (mulT 0 s).hom.app y ≫ zeroT.hom.app ((T s).obj y) =
      eqToHom (congrArg (fun a => (T a).obj y) (zero_mul s)) ≫ zeroT.hom.app y)
    (s : Λ) (x : A) :
    (mulS 0 s).hom.app x ≫ zeroS.hom.app ((S s).obj x) =
      eqToHom (congrArg (fun a => (S a).obj x) (zero_mul s)) ≫ zeroS.hom.app x := by
  apply F.map_injective
  have hn : (T 0).map ((α s).inv.app x) ≫ zeroT.hom.app (F.obj ((S s).obj x)) =
      zeroT.hom.app ((T s).obj (F.obj x)) := by
    have := zeroT.hom.naturality ((α s).inv.app x)
    exact this.trans (Category.comp_id _)
  rw [F.map_comp, F.map_comp, hmul, map_scalar_eqToHom F α (zero_mul s), hzero, hzero]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% hn, reassoc_of% (hM s (F.obj x))]

end Mul

end HodgeAtoms.Stack

end
