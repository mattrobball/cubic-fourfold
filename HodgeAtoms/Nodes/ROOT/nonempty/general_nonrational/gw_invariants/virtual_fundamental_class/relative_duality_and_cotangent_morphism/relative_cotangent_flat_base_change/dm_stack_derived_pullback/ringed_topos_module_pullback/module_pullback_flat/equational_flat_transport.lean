module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.equational_flat_transport_public.internalPowZero

/-!
# Finite powers in cartesian categories and their transport along a monoidal functor

Used to carry the equational criterion for flatness along the inverse image of a geometric
morphism: every operation below is built from finite products, so a finite-limit-preserving
functor carries it to the same operation on the image.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidedCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

section MonoidalUnitExt

variable {𝒞 : Type u₁} [Category.{v₁, u₁} 𝒞] [MonoidalCategory 𝒞]
  {𝒟 : Type u₂} [Category.{v₂, u₂} 𝒟] [SemiCartesianMonoidalCategory 𝒟]

theorem monoidal_map_unit_ext (F : 𝒞 ⥤ 𝒟) [F.Monoidal] {T : 𝒟} (p q : T ⟶ F.obj (𝟙_ 𝒞)) : p = q := by
  rw [← cancel_mono (η F)]; exact toUnit_unique _ _

end MonoidalUnitExt

variable {𝒞 : Type u₁} [Category.{v₁, u₁} 𝒞] [CartesianMonoidalCategory 𝒞]
  {𝒟 : Type u₂} [Category.{v₂, u₂} 𝒟] [CartesianMonoidalCategory 𝒟]






/-- The comparison `F(A^n) ⟶ B^n` induced by a morphism `e : F A ⟶ B`. -/
noncomputable def internalPowComparison (F : 𝒞 ⥤ 𝒟) {A : 𝒞} {B : 𝒟} (e : F.obj A ⟶ B) :
    (n : ℕ) → (F.obj (TauCeti.tensorPow A n) ⟶ TauCeti.tensorPow B n)
  | 0 => toUnit _
  | n + 1 =>
    CartesianMonoidalCategory.prodComparison F A (TauCeti.tensorPow A n) ≫
      (e ⊗ₘ internalPowComparison F e n)

variable (F : 𝒞 ⥤ 𝒟) [F.Monoidal]
open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem monoidal_map_lift_comp {T X Y Z : 𝒞} {X' Y' Z' : 𝒟} (a : T ⟶ X) (b : T ⟶ Y) (g : X ⊗ Y ⟶ Z)
    (e : F.obj Z ⟶ Z') (ea : F.obj X ⟶ X') (eb : F.obj Y ⟶ Y') (g' : X' ⊗ Y' ⟶ Z')
    (hg : μ F X Y ≫ F.map g ≫ e = (ea ⊗ₘ eb) ≫ g') :
    F.map (lift a b ≫ g) ≫ e = lift (F.map a ≫ ea) (F.map b ≫ eb) ≫ g' := by
  rw [F.map_comp, ← Functor.Monoidal.lift_μ, Category.assoc, Category.assoc, hg,
    ← Category.assoc, lift_map]

/-- The component shape shared by every inductive step. -/
theorem monoidal_mu_map_pair {P₁ P₂ X Y Z : 𝒞} {P₁' P₂' X' Y' Z' : 𝒟}
    (a : P₁ ⟶ X) (b : P₂ ⟶ Y) (g : X ⊗ Y ⟶ Z) (e : F.obj Z ⟶ Z')
    (ea : F.obj X ⟶ X') (eb : F.obj Y ⟶ Y') (g' : X' ⊗ Y' ⟶ Z')
    (c₁ : F.obj P₁ ⟶ P₁') (c₂ : F.obj P₂ ⟶ P₂') (a' : P₁' ⟶ X') (b' : P₂' ⟶ Y')
    (hg : μ F X Y ≫ F.map g ≫ e = (ea ⊗ₘ eb) ≫ g')
    (ha : F.map a ≫ ea = c₁ ≫ a') (hb : F.map b ≫ eb = c₂ ≫ b') :
    μ F P₁ P₂ ≫ F.map (lift (fst _ _ ≫ a) (snd _ _ ≫ b) ≫ g) ≫ e =
      (c₁ ⊗ₘ c₂) ≫ lift (fst _ _ ≫ a') (snd _ _ ≫ b') ≫ g' := by
  have h1 : μ F P₁ P₂ ≫ F.map (fst _ _ ≫ a) ≫ ea = (c₁ ⊗ₘ c₂) ≫ fst _ _ ≫ a' := by
    rw [F.map_comp, Category.assoc, ← Category.assoc (μ F P₁ P₂), Functor.Monoidal.μ_fst, ha,
      tensorHom_fst_assoc]
  have h2 : μ F P₁ P₂ ≫ F.map (snd _ _ ≫ b) ≫ eb = (c₁ ⊗ₘ c₂) ≫ snd _ _ ≫ b' := by
    rw [F.map_comp, Category.assoc, ← Category.assoc (μ F P₁ P₂), Functor.Monoidal.μ_snd, hb,
      tensorHom_snd_assoc]
  rw [monoidal_map_lift_comp F _ _ g e ea eb g' hg, ← Category.assoc, comp_lift, h1, h2, ← comp_lift,
    Category.assoc]

theorem comp_lift_comp_congr {S : 𝒟} {T T' X Y Z : 𝒟} (u : S ⟶ T) (v : S ⟶ T') (x : T ⟶ X) (y : T ⟶ Y)
    (x' : T' ⟶ X) (y' : T' ⟶ Y) (g : X ⊗ Y ⟶ Z) (h₁ : u ≫ x = v ≫ x') (h₂ : u ≫ y = v ≫ y') :
    u ≫ lift x y ≫ g = v ≫ lift x' y' ≫ g := by
  rw [← Category.assoc, comp_lift, h₁, h₂, ← comp_lift, Category.assoc]

omit [F.Monoidal] in
theorem internalPowComparison_fst {A : 𝒞} {B : 𝒟} (e : F.obj A ⟶ B) (k : ℕ) :
    internalPowComparison F e (k + 1) ≫ fst B (TauCeti.tensorPow B k) =
      F.map (fst A (TauCeti.tensorPow A k)) ≫ e := by
  simp [internalPowComparison, CartesianMonoidalCategory.prodComparison]

omit [F.Monoidal] in
theorem internalPowComparison_snd {A : 𝒞} {B : 𝒟} (e : F.obj A ⟶ B) (k : ℕ) :
    internalPowComparison F e (k + 1) ≫ snd B (TauCeti.tensorPow B k) =
      F.map (snd A (TauCeti.tensorPow A k)) ≫ internalPowComparison F e k := by
  simp [internalPowComparison, CartesianMonoidalCategory.prodComparison]

omit [F.Monoidal] in
theorem internalPowComparison_succ_ext {S : 𝒟} {T : 𝒞} {T' : 𝒟} {A : 𝒞} {B : 𝒟} (e : F.obj A ⟶ B) (k : ℕ)
    (u : S ⟶ F.obj T) (x : T ⟶ TauCeti.tensorPow A (k + 1)) (v : S ⟶ T')
    (y : T' ⟶ TauCeti.tensorPow B (k + 1))
    (h₁ : u ≫ F.map (x ≫ fst A (TauCeti.tensorPow A k)) ≫ e = v ≫ y ≫ fst B (TauCeti.tensorPow B k))
    (h₂ : u ≫ F.map (x ≫ snd A (TauCeti.tensorPow A k)) ≫ internalPowComparison F e k =
      v ≫ y ≫ snd B (TauCeti.tensorPow B k)) :
    u ≫ F.map x ≫ internalPowComparison F e (k + 1) = v ≫ y := by
  refine CartesianMonoidalCategory.hom_ext (X := B) (Y := TauCeti.tensorPow B k) _ _ ?_ ?_
  · calc (u ≫ F.map x ≫ internalPowComparison F e (k + 1)) ≫ fst B (TauCeti.tensorPow B k)
        = u ≫ F.map x ≫ internalPowComparison F e (k + 1) ≫ fst B (TauCeti.tensorPow B k) :=
          (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (Category.assoc _ _ _))
      _ = u ≫ F.map x ≫ F.map (fst A (TauCeti.tensorPow A k)) ≫ e :=
          congrArg (fun t => u ≫ F.map x ≫ t) (internalPowComparison_fst F e k)
      _ = u ≫ (F.map x ≫ F.map (fst A (TauCeti.tensorPow A k))) ≫ e :=
          congrArg (u ≫ ·) (Category.assoc _ _ _).symm
      _ = u ≫ F.map (x ≫ fst A (TauCeti.tensorPow A k)) ≫ e :=
          congrArg (fun t => u ≫ t ≫ e) (F.map_comp x (fst A (TauCeti.tensorPow A k))).symm
      _ = v ≫ y ≫ fst B (TauCeti.tensorPow B k) := h₁
      _ = (v ≫ y) ≫ fst B (TauCeti.tensorPow B k) := (Category.assoc _ _ _).symm
  · calc (u ≫ F.map x ≫ internalPowComparison F e (k + 1)) ≫ snd B (TauCeti.tensorPow B k)
        = u ≫ F.map x ≫ internalPowComparison F e (k + 1) ≫ snd B (TauCeti.tensorPow B k) :=
          (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (Category.assoc _ _ _))
      _ = u ≫ F.map x ≫ F.map (snd A (TauCeti.tensorPow A k)) ≫ internalPowComparison F e k :=
          congrArg (fun t => u ≫ F.map x ≫ t) (internalPowComparison_snd F e k)
      _ = u ≫ (F.map x ≫ F.map (snd A (TauCeti.tensorPow A k))) ≫ internalPowComparison F e k :=
          congrArg (u ≫ ·) (Category.assoc _ _ _).symm
      _ = u ≫ F.map (x ≫ snd A (TauCeti.tensorPow A k)) ≫ internalPowComparison F e k :=
          congrArg (fun t => u ≫ t ≫ internalPowComparison F e k)
            (F.map_comp x (snd A (TauCeti.tensorPow A k))).symm
      _ = v ≫ y ≫ snd B (TauCeti.tensorPow B k) := h₂
      _ = (v ≫ y) ≫ snd B (TauCeti.tensorPow B k) := (Category.assoc _ _ _).symm

omit [F.Monoidal] in
theorem internalPowComparison_zero {A : 𝒞} {B : 𝒟} (e : F.obj A ⟶ B) (u : 𝟙_ 𝒟 ⟶ F.obj (𝟙_ 𝒞))
    {z : 𝟙_ 𝒞 ⟶ A} {z' : 𝟙_ 𝒟 ⟶ B} (hz : u ≫ F.map z ≫ e = z') (k : ℕ) :
    u ≫ F.map (internalPowZero A z k) ≫ internalPowComparison F e k = internalPowZero B z' k := by
  induction k with
  | zero => exact toUnit_unique _ _
  | succ k ih =>
    refine (internalPowComparison_succ_ext F e k u _ (𝟙 _) _ ?_ ?_).trans (Category.id_comp _)
    · have hA : internalPowZero A z (k + 1) ≫ fst A (TauCeti.tensorPow A k) = z := by
        simp only [internalPowZero, TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_fst]
        rw [← Category.assoc _ (fst (𝟙_ 𝒞) _), ← Category.assoc _ (_ ≫ fst (𝟙_ 𝒞) _)]
        exact (congrArg (· ≫ z) (toUnit_unique _ (𝟙 (𝟙_ 𝒞)))).trans (Category.id_comp z)
      have hB : internalPowZero B z' (k + 1) ≫ fst B (TauCeti.tensorPow B k) = z' := by
        simp only [internalPowZero, TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_fst]
        rw [← Category.assoc _ (fst (𝟙_ 𝒟) _), ← Category.assoc _ (_ ≫ fst (𝟙_ 𝒟) _)]
        exact (congrArg (· ≫ z') (toUnit_unique _ (𝟙 (𝟙_ 𝒟)))).trans (Category.id_comp z')
      rw [hA, hB, Category.id_comp]; exact hz
    · have hA : internalPowZero A z (k + 1) ≫ snd A (TauCeti.tensorPow A k) = internalPowZero A z k := by
        simp only [internalPowZero, TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc]
      have hB : internalPowZero B z' (k + 1) ≫ snd B (TauCeti.tensorPow B k) = internalPowZero B z' k := by
        simp only [internalPowZero, TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc]
      rw [hA, hB, Category.id_comp]; exact ih

theorem internalPowComparison_add {A : 𝒞} {B : 𝒟} (e : F.obj A ⟶ B) {add : A ⊗ A ⟶ A} {add' : B ⊗ B ⟶ B}
    (h : μ F A A ≫ F.map add ≫ e = (e ⊗ₘ e) ≫ add') (k : ℕ) :
    μ F _ _ ≫ F.map (internalPowAdd A add k) ≫ internalPowComparison F e k =
      (internalPowComparison F e k ⊗ₘ internalPowComparison F e k) ≫ internalPowAdd B add' k := by
  induction k with
  | zero => exact toUnit_unique _ _
  | succ k ih =>
    let : BraidedCategory 𝒞 := .ofCartesianMonoidalCategory
    let : BraidedCategory 𝒟 := .ofCartesianMonoidalCategory
    refine internalPowComparison_succ_ext F e k _ _ _ _ ?_ ?_
    · have hA : internalPowAdd A add (k + 1) ≫ fst A (TauCeti.tensorPow A k) =
          lift (fst _ _ ≫ fst A _) (snd _ _ ≫ fst A _) ≫ add := by
        simp only [internalPowAdd, TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc, tensorδ_fst_assoc]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      have hB : internalPowAdd B add' (k + 1) ≫ fst B (TauCeti.tensorPow B k) =
          lift (fst _ _ ≫ fst B _) (snd _ _ ≫ fst B _) ≫ add' := by
        simp only [internalPowAdd, TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc, tensorδ_fst_assoc]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      rw [hA, hB]
      exact monoidal_mu_map_pair F (P₁ := TauCeti.tensorPow A (k + 1)) (P₂ := TauCeti.tensorPow A (k + 1))
        (fst A _) (fst A _) add e e e add' _ _ (fst B _) (fst B _) h
        (internalPowComparison_fst F e k).symm (internalPowComparison_fst F e k).symm
    · have hA : internalPowAdd A add (k + 1) ≫ snd A (TauCeti.tensorPow A k) =
          lift (fst _ _ ≫ snd A _) (snd _ _ ≫ snd A _) ≫ internalPowAdd A add k := by
        simp only [internalPowAdd, TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_snd, whiskerLeft_snd_assoc, tensorδ_snd_assoc]
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      have hB : internalPowAdd B add' (k + 1) ≫ snd B (TauCeti.tensorPow B k) =
          lift (fst _ _ ≫ snd B _) (snd _ _ ≫ snd B _) ≫ internalPowAdd B add' k := by
        simp only [internalPowAdd, TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ,
          Category.assoc, tensorHom_snd, whiskerLeft_snd_assoc, tensorδ_snd_assoc]
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      rw [hA, hB]
      exact monoidal_mu_map_pair F (P₁ := TauCeti.tensorPow A (k + 1)) (P₂ := TauCeti.tensorPow A (k + 1))
        (snd A _) (snd A _) _ _ _ _ _ _ _ (snd B _) (snd B _) ih
        (internalPowComparison_snd F e k).symm (internalPowComparison_snd F e k).symm

theorem internalPowComparison_act {R A : 𝒞} {R' B : 𝒟} (er : F.obj R ⟶ R') (e : F.obj A ⟶ B)
    {act : R ⊗ A ⟶ A} {act' : R' ⊗ B ⟶ B}
    (h : μ F R A ≫ F.map act ≫ e = (er ⊗ₘ e) ≫ act') (k : ℕ) :
    μ F _ _ ≫ F.map (internalPowAct R A act k) ≫ internalPowComparison F e k =
      (er ⊗ₘ internalPowComparison F e k) ≫ internalPowAct R' B act' k := by
  induction k with
  | zero => exact toUnit_unique _ _
  | succ k ih =>
    let : BraidedCategory 𝒞 := .ofCartesianMonoidalCategory
    let : BraidedCategory 𝒟 := .ofCartesianMonoidalCategory
    refine internalPowComparison_succ_ext F e k _ _ _ _ ?_ ?_
    · have hA : internalPowAct R A act (k + 1) ≫ fst A (TauCeti.tensorPow A k) =
          lift (fst _ _ ≫ 𝟙 R) (snd _ _ ≫ fst A _) ≫ act := by
        simp only [internalPowAct, internalMapPowLeft, Category.assoc, lift_fst, comp_lift_assoc,
          braiding_hom_fst_assoc, braiding_hom_snd, lift_braiding_hom_assoc, Category.comp_id]
      have hB : internalPowAct R' B act' (k + 1) ≫ fst B (TauCeti.tensorPow B k) =
          lift (fst _ _ ≫ 𝟙 R') (snd _ _ ≫ fst B _) ≫ act' := by
        simp only [internalPowAct, internalMapPowLeft, Category.assoc, lift_fst, comp_lift_assoc,
          braiding_hom_fst_assoc, braiding_hom_snd, lift_braiding_hom_assoc, Category.comp_id]
      rw [hA, hB]
      exact monoidal_mu_map_pair F (P₂ := TauCeti.tensorPow A (k + 1)) (𝟙 R) (fst A _) act e er e act' er _
        (𝟙 R') (fst B _) h (by simp) (internalPowComparison_fst F e k).symm
    · have hA : internalPowAct R A act (k + 1) ≫ snd A (TauCeti.tensorPow A k) =
          lift (fst _ _ ≫ 𝟙 R) (snd _ _ ≫ snd A _) ≫ internalPowAct R A act k := by
        simp only [internalPowAct, internalMapPowLeft, Category.assoc, lift_snd, comp_lift_assoc,
          braiding_hom_fst_assoc, braiding_hom_snd, lift_braiding_hom_assoc, Category.comp_id]
      have hB : internalPowAct R' B act' (k + 1) ≫ snd B (TauCeti.tensorPow B k) =
          lift (fst _ _ ≫ 𝟙 R') (snd _ _ ≫ snd B _) ≫ internalPowAct R' B act' k := by
        simp only [internalPowAct, internalMapPowLeft, Category.assoc, lift_snd, comp_lift_assoc,
          braiding_hom_fst_assoc, braiding_hom_snd, lift_braiding_hom_assoc, Category.comp_id]
      rw [hA, hB]
      exact monoidal_mu_map_pair F (P₂ := TauCeti.tensorPow A (k + 1)) (𝟙 R) (snd A _) _ _ er _ _ er _
        (𝟙 R') (snd B _) ih (by simp) (internalPowComparison_snd F e k).symm

theorem internalPowComparison_dot {A₁ A₂ A₃ : 𝒞} {B₁ B₂ B₃ : 𝒟} (e₁ : F.obj A₁ ⟶ B₁) (e₂ : F.obj A₂ ⟶ B₂)
    (e₃ : F.obj A₃ ⟶ B₃) {z : 𝟙_ 𝒞 ⟶ A₃} {add : A₃ ⊗ A₃ ⟶ A₃} {mul : A₁ ⊗ A₂ ⟶ A₃}
    {z' : 𝟙_ 𝒟 ⟶ B₃} {add' : B₃ ⊗ B₃ ⟶ B₃} {mul' : B₁ ⊗ B₂ ⟶ B₃}
    (hz : ε F ≫ F.map z ≫ e₃ = z') (hadd : μ F A₃ A₃ ≫ F.map add ≫ e₃ = (e₃ ⊗ₘ e₃) ≫ add')
    (hmul : μ F A₁ A₂ ≫ F.map mul ≫ e₃ = (e₁ ⊗ₘ e₂) ≫ mul') (k : ℕ) :
    μ F _ _ ≫ F.map (internalDot z add mul k) ≫ e₃ =
      (internalPowComparison F e₁ k ⊗ₘ internalPowComparison F e₂ k) ≫
        internalDot z' add' mul' k := by
  induction k with
  | zero =>
    have hu : μ F (TauCeti.tensorPow A₁ 0) (TauCeti.tensorPow A₂ 0) ≫ F.map (toUnit _) =
        (internalPowComparison F e₁ 0 ⊗ₘ internalPowComparison F e₂ 0) ≫ toUnit _ ≫ ε F :=
      monoidal_map_unit_ext F _ _
    change μ F _ _ ≫ F.map (toUnit _ ≫ z) ≫ e₃ = _ ≫ toUnit _ ≫ z'
    rw [F.map_comp, Category.assoc, ← Category.assoc (μ F _ _), hu, ← hz]
    simp only [Category.assoc]
  | succ k ih =>
    have h1 := monoidal_mu_map_pair F (P₁ := TauCeti.tensorPow A₁ (k + 1)) (P₂ := TauCeti.tensorPow A₂ (k + 1))
      (fst A₁ _) (fst A₂ _) mul e₃ e₁ e₂ mul' (internalPowComparison F e₁ (k + 1))
      (internalPowComparison F e₂ (k + 1)) (fst B₁ _) (fst B₂ _) hmul
      (internalPowComparison_fst F e₁ k).symm (internalPowComparison_fst F e₂ k).symm
    have h2 := monoidal_mu_map_pair F (P₁ := TauCeti.tensorPow A₁ (k + 1)) (P₂ := TauCeti.tensorPow A₂ (k + 1))
      (snd A₁ _) (snd A₂ _) (internalDot z add mul k) e₃ _ _ (internalDot z' add' mul' k)
      (internalPowComparison F e₁ (k + 1)) (internalPowComparison F e₂ (k + 1))
      (snd B₁ _) (snd B₂ _) ih (internalPowComparison_snd F e₁ k).symm (internalPowComparison_snd F e₂ k).symm
    have hfinal := monoidal_map_lift_comp F
      (lift (fst _ _ ≫ fst A₁ _) (snd _ _ ≫ fst A₂ _) ≫ mul)
      (lift (fst _ _ ≫ snd A₁ _) (snd _ _ ≫ snd A₂ _) ≫ internalDot z add mul k)
      add e₃ e₃ e₃ add' hadd
    exact (congrArg (μ F _ _ ≫ ·) hfinal).trans
      (comp_lift_comp_congr _ _ _ _ _ _ add' h1 h2)

theorem internalPowComparison_mapLeft {A₁ A₂ A₃ : 𝒞} {B₁ B₂ B₃ : 𝒟} (e₁ : F.obj A₁ ⟶ B₁) (e₂ : F.obj A₂ ⟶ B₂)
    (e₃ : F.obj A₃ ⟶ B₃) {g : A₁ ⊗ A₂ ⟶ A₃} {g' : B₁ ⊗ B₂ ⟶ B₃}
    (hg : μ F A₁ A₂ ≫ F.map g ≫ e₃ = (e₁ ⊗ₘ e₂) ≫ g') (k : ℕ) :
    μ F _ _ ≫ F.map (internalMapPowLeft g k) ≫ internalPowComparison F e₃ k =
      (internalPowComparison F e₁ k ⊗ₘ e₂) ≫ internalMapPowLeft g' k := by
  induction k with
  | zero => exact toUnit_unique _ _
  | succ k ih =>
    refine internalPowComparison_succ_ext F e₃ k _ _ _ _ ?_ ?_
    · have hA : internalMapPowLeft g (k + 1) ≫ fst A₃ (TauCeti.tensorPow A₃ k) =
          lift (fst _ _ ≫ fst A₁ _) (snd _ _ ≫ 𝟙 A₂) ≫ g := by
        rw [Category.comp_id]; exact lift_fst _ _
      have hB : internalMapPowLeft g' (k + 1) ≫ fst B₃ (TauCeti.tensorPow B₃ k) =
          lift (fst _ _ ≫ fst B₁ _) (snd _ _ ≫ 𝟙 B₂) ≫ g' := by
        rw [Category.comp_id]; exact lift_fst _ _
      rw [hA, hB]
      exact monoidal_mu_map_pair F (P₁ := TauCeti.tensorPow A₁ (k + 1)) (fst A₁ _) (𝟙 A₂) g e₃ e₁ e₂ g' _ e₂
        (fst B₁ _) (𝟙 B₂) hg (internalPowComparison_fst F e₁ k).symm (by simp)
    · have hA : internalMapPowLeft g (k + 1) ≫ snd A₃ (TauCeti.tensorPow A₃ k) =
          lift (fst _ _ ≫ snd A₁ _) (snd _ _ ≫ 𝟙 A₂) ≫ internalMapPowLeft g k := by
        rw [Category.comp_id]; exact lift_snd _ _
      have hB : internalMapPowLeft g' (k + 1) ≫ snd B₃ (TauCeti.tensorPow B₃ k) =
          lift (fst _ _ ≫ snd B₁ _) (snd _ _ ≫ 𝟙 B₂) ≫ internalMapPowLeft g' k := by
        rw [Category.comp_id]; exact lift_snd _ _
      rw [hA, hB]
      exact monoidal_mu_map_pair F (P₁ := TauCeti.tensorPow A₁ (k + 1)) (snd A₁ _) (𝟙 A₂) _ _ _ e₂ _ _ e₂
        (snd B₁ _) (𝟙 B₂) ih (internalPowComparison_snd F e₁ k).symm (by simp)

theorem isIso_internalPowComparison {A : 𝒞} {B : 𝒟} (e : F.obj A ⟶ B) [IsIso e] (k : ℕ) :
    IsIso (internalPowComparison F e k) := by
  induction k with
  | zero =>
    have : internalPowComparison F e 0 = η F := toUnit_unique _ _
    rw [this]; exact (Functor.Monoidal.εIso F).symm.isIso_hom
  | succ k ih =>
    have : internalPowComparison F e (k + 1) = δ F A (TauCeti.tensorPow A k) ≫
        (e ⊗ₘ internalPowComparison F e k) := by
      refine CartesianMonoidalCategory.hom_ext (X := B) (Y := TauCeti.tensorPow B k) _ _ ?_ ?_
      · have h : (δ F A (TauCeti.tensorPow A k) ≫ (e ⊗ₘ internalPowComparison F e k)) ≫
            fst B (TauCeti.tensorPow B k) = F.map (fst A (TauCeti.tensorPow A k)) ≫ e := by
          rw [Category.assoc, tensorHom_fst, δ_fst_assoc]
        exact (internalPowComparison_fst F e k).trans h.symm
      · have h : (δ F A (TauCeti.tensorPow A k) ≫ (e ⊗ₘ internalPowComparison F e k)) ≫
            snd B (TauCeti.tensorPow B k) =
            F.map (snd A (TauCeti.tensorPow A k)) ≫ internalPowComparison F e k := by
          rw [Category.assoc, tensorHom_snd, δ_snd_assoc]
        exact (internalPowComparison_snd F e k).trans h.symm
    rw [this]
    exact ((Functor.Monoidal.μIso F A (TauCeti.tensorPow A k)).symm ≪≫
      (asIso e ⊗ᵢ asIso (internalPowComparison F e k))).isIso_hom

omit [CartesianMonoidalCategory 𝒞] [CartesianMonoidalCategory 𝒟] [F.Monoidal] in
theorem epi_equalizer_comparison_of_iso [HasEqualizers 𝒞] [HasEqualizers 𝒟] [PreservesFiniteLimits F]
    {X Y : 𝒞} {X' Y' : 𝒟} (a b : X ⟶ Y) (a' b' : X' ⟶ Y') (p : F.obj X ≅ X') (r : F.obj Y ≅ Y')
    (ha : p.hom ≫ a' = F.map a ≫ r.hom) (hb : p.hom ≫ b' = F.map b ≫ r.hom) :
    ∃ θ : F.obj (equalizer a b) ⟶ equalizer a' b', Epi θ ∧
      θ ≫ equalizer.ι a' b' = F.map (equalizer.ι a b) ≫ p.hom := by
  have hc : (F.map (equalizer.ι a b) ≫ p.hom) ≫ a' = (F.map (equalizer.ι a b) ≫ p.hom) ≫ b' := by
    rw [Category.assoc, Category.assoc, ha, hb, ← F.map_comp_assoc, ← F.map_comp_assoc,
      equalizer.condition]
  have hd : (equalizer.ι a' b' ≫ p.inv) ≫ F.map a = (equalizer.ι a' b' ≫ p.inv) ≫ F.map b := by
    rw [← cancel_mono r.hom]
    simp only [Category.assoc, ← ha, ← hb, Iso.inv_hom_id_assoc]
    exact equalizer.condition a' b'
  let θ := equalizer.lift _ hc
  let s : equalizer a' b' ⟶ F.obj (equalizer a b) :=
    equalizer.lift _ hd ≫ (PreservesEqualizer.iso F a b).inv
  have hs : s ≫ θ = 𝟙 _ := by
    apply equalizer.hom_ext
    have h1 : (PreservesEqualizer.iso F a b).inv ≫ F.map (equalizer.ι a b) =
        equalizer.ι (F.map a) (F.map b) := PreservesEqualizer.iso_inv_ι F a b
    simp only [s, θ, Category.assoc, equalizer.lift_ι, Category.id_comp]
    rw [← Category.assoc (PreservesEqualizer.iso F a b).inv, h1, ← Category.assoc,
      equalizer.lift_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨θ, epi_of_epi_fac hs, equalizer.lift_ι _ _⟩

theorem eqFlatFactor_transport [HasEqualizers 𝒞] [HasEqualizers 𝒟] [PreservesFiniteLimits F]
    {A N : 𝒞} {A' N' : 𝒟} (eA : F.obj A ⟶ A') (eN : F.obj N ⟶ N') [IsIso eA] [IsIso eN]
    {zA : 𝟙_ 𝒞 ⟶ A} {addA mulA : A ⊗ A ⟶ A} {zN : 𝟙_ 𝒞 ⟶ N} {addN : N ⊗ N ⟶ N} {sN : A ⊗ N ⟶ N}
    {zA' : 𝟙_ 𝒟 ⟶ A'} {addA' mulA' : A' ⊗ A' ⟶ A'} {zN' : 𝟙_ 𝒟 ⟶ N'} {addN' : N' ⊗ N' ⟶ N'}
    {sN' : A' ⊗ N' ⟶ N'}
    (hzA : ε F ≫ F.map zA ≫ eA = zA')
    (haddA : μ F A A ≫ F.map addA ≫ eA = (eA ⊗ₘ eA) ≫ addA')
    (hmulA : μ F A A ≫ F.map mulA ≫ eA = (eA ⊗ₘ eA) ≫ mulA')
    (hzN : ε F ≫ F.map zN ≫ eN = zN')
    (haddN : μ F N N ≫ F.map addN ≫ eN = (eN ⊗ₘ eN) ≫ addN')
    (hsN : μ F A N ≫ F.map sN ≫ eN = (eA ⊗ₘ eN) ≫ sN') (n : ℕ) :
    ∃ θ : F.obj (equalizer (internalDot zN addN sN n)
          (toUnit (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow N n) ≫ zN)) ⟶
        equalizer (internalDot zN' addN' sN' n)
          (toUnit (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n) ≫ zN'), Epi θ ∧
      ∀ (m : ℕ)
        (φ : equalizer
            (fst (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) (TauCeti.tensorPow N m) ≫
              internalDot (internalPowZero A zA m) (internalPowAdd A addA m)
                (internalPowAct A A mulA m) n)
            (toUnit ((TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) ⊗ TauCeti.tensorPow N m) ≫
              internalPowZero A zA m) ⟶
          equalizer (internalDot zN addN sN n) (toUnit (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow N n) ≫ zN))
        (φ' : equalizer
            (fst (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A' m) n) (TauCeti.tensorPow N' m) ≫
              internalDot (internalPowZero A' zA' m) (internalPowAdd A' addA' m)
                (internalPowAct A' A' mulA' m) n)
            (toUnit ((TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A' m) n) ⊗ TauCeti.tensorPow N' m) ≫
              internalPowZero A' zA' m) ⟶
          equalizer (internalDot zN' addN' sN' n)
            (toUnit (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n) ≫ zN')),
        φ ≫ equalizer.ι _ _ = equalizer.ι _ _ ≫
          lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
            internalMapPowLeft (internalDot zN addN sN m) n) →
        φ' ≫ equalizer.ι _ _ = equalizer.ι _ _ ≫
          lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
            internalMapPowLeft (internalDot zN' addN' sN' m) n) →
        ∃ θW : F.obj _ ⟶ _, θW ≫ φ' = F.map φ ≫ θ := by
  have hcA := isIso_internalPowComparison F eA n
  have hcN := isIso_internalPowComparison F eN n
  let p : F.obj (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow N n) ≅ TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n :=
    (Functor.Monoidal.μIso F (TauCeti.tensorPow A n) (TauCeti.tensorPow N n)).symm ≪≫
      (asIso (internalPowComparison F eA n) ⊗ᵢ asIso (internalPowComparison F eN n))
  have hp : p.hom = δ F (TauCeti.tensorPow A n) (TauCeti.tensorPow N n) ≫
      (internalPowComparison F eA n ⊗ₘ internalPowComparison F eN n) := rfl
  have hdotN := internalPowComparison_dot F eA eN eN hzN haddN hsN n
  have ha : p.hom ≫ internalDot zN' addN' sN' n = F.map (internalDot zN addN sN n) ≫ eN := by
    rw [hp, Category.assoc, ← hdotN, Functor.Monoidal.δ_μ_assoc]
  have hb : p.hom ≫ toUnit (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n) ≫ zN' =
      F.map (toUnit (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow N n) ≫ zN) ≫ eN := by
    have hu : p.hom ≫ toUnit (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n) ≫ ε F =
        F.map (toUnit (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow N n)) := monoidal_map_unit_ext F _ _
    rw [← hzN, F.map_comp, Category.assoc, ← hu]
    simp only [Category.assoc]
  obtain ⟨θ, hθe, hθι⟩ := epi_equalizer_comparison_of_iso F (internalDot zN addN sN n)
    (toUnit (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow N n) ≫ zN) (internalDot zN' addN' sN' n)
    (toUnit (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n) ≫ zN') p (asIso eN) ha hb
  refine ⟨θ, hθe, fun m φ φ' hφ hφ' => ?_⟩
  let cc := internalPowComparison F (internalPowComparison F eA m) n
  obtain ⟨q, hq⟩ : ∃ q : F.obj ((TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) ⊗
        TauCeti.tensorPow N m) ⟶ (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A' m) n) ⊗
        TauCeti.tensorPow N' m,
      q = δ F (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) (TauCeti.tensorPow N m) ≫
        ((δ F (TauCeti.tensorPow A n) (TauCeti.tensorPow (TauCeti.tensorPow A m) n) ≫
          (internalPowComparison F eA n ⊗ₘ cc)) ⊗ₘ internalPowComparison F eN m) := ⟨_, rfl⟩
  have hq_fst : q ≫ fst _ _ = F.map (fst _ _) ≫
      δ F (TauCeti.tensorPow A n) (TauCeti.tensorPow (TauCeti.tensorPow A m) n) ≫
        (internalPowComparison F eA n ⊗ₘ cc) := by
    rw [hq]; simp only [Category.assoc, tensorHom_fst, δ_fst_assoc]
  have hq_snd : q ≫ snd _ _ = F.map (snd _ _) ≫ internalPowComparison F eN m := by
    rw [hq]; simp only [Category.assoc, tensorHom_snd, δ_snd_assoc]
  have hrow := internalPowComparison_dot F eA (internalPowComparison F eA m) (internalPowComparison F eA m)
    (internalPowComparison_zero F eA (ε F) hzA m) (internalPowComparison_add F eA haddA m) (internalPowComparison_act F eA eA hmulA m) n
  have hrow' : (δ F (TauCeti.tensorPow A n) (TauCeti.tensorPow (TauCeti.tensorPow A m) n) ≫
      (internalPowComparison F eA n ⊗ₘ cc)) ≫
        internalDot (internalPowZero A' zA' m) (internalPowAdd A' addA' m)
          (internalPowAct A' A' mulA' m) n =
      F.map (internalDot (internalPowZero A zA m) (internalPowAdd A addA m)
        (internalPowAct A A mulA m) n) ≫ internalPowComparison F eA m := by
    rw [Category.assoc, ← hrow, Functor.Monoidal.δ_μ_assoc]
  have hq1 : q ≫ fst _ _ ≫ internalDot (internalPowZero A' zA' m) (internalPowAdd A' addA' m)
        (internalPowAct A' A' mulA' m) n =
      F.map (fst (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) (TauCeti.tensorPow N m) ≫
        internalDot (internalPowZero A zA m) (internalPowAdd A addA m)
          (internalPowAct A A mulA m) n) ≫ internalPowComparison F eA m := by
    rw [← Category.assoc, hq_fst, Category.assoc, hrow', F.map_comp, Category.assoc]
  have hq2 : q ≫ toUnit ((TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A' m) n) ⊗
        TauCeti.tensorPow N' m) ≫ internalPowZero A' zA' m =
      F.map (toUnit ((TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) ⊗ TauCeti.tensorPow N m) ≫
        internalPowZero A zA m) ≫ internalPowComparison F eA m := by
    have hu : q ≫ toUnit ((TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A' m) n) ⊗
        TauCeti.tensorPow N' m) ≫ ε F = F.map (toUnit _) := monoidal_map_unit_ext F _ _
    rw [← internalPowComparison_zero F eA (ε F) hzA m, F.map_comp, Category.assoc, ← hu]
    simp only [Category.assoc]
  let ιW := equalizer.ι
    (fst (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) (TauCeti.tensorPow N m) ≫
      internalDot (internalPowZero A zA m) (internalPowAdd A addA m)
        (internalPowAct A A mulA m) n)
    (toUnit ((TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) ⊗ TauCeti.tensorPow N m) ≫
      internalPowZero A zA m)
  have hcond : (F.map ιW ≫ q) ≫
        fst _ _ ≫ internalDot (internalPowZero A' zA' m) (internalPowAdd A' addA' m)
          (internalPowAct A' A' mulA' m) n =
      (F.map ιW ≫ q) ≫ toUnit _ ≫ internalPowZero A' zA' m := by
    rw [Category.assoc, Category.assoc, hq1, hq2, ← F.map_comp_assoc, ← F.map_comp_assoc,
      equalizer.condition]
  refine ⟨equalizer.lift _ hcond, ?_⟩
  have hmap := internalPowComparison_mapLeft F (internalPowComparison F eA m) (internalPowComparison F eN m) eN
    (internalPowComparison_dot F eA eN eN hzN haddN hsN m) n
  have hψ : q ≫ lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
        internalMapPowLeft (internalDot zN' addN' sN' m) n) =
      F.map (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
        internalMapPowLeft (internalDot zN addN sN m) n)) ≫ p.hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [hp, Category.assoc, lift_fst, Category.assoc, Category.assoc, tensorHom_fst,
        δ_fst_assoc, ← F.map_comp_assoc, lift_fst, ← Category.assoc q, hq_fst, F.map_comp,
        Category.assoc, Category.assoc, Category.assoc, tensorHom_fst, δ_fst_assoc]
    · rw [hp, Category.assoc, lift_snd, Category.assoc, Category.assoc, tensorHom_snd,
        δ_snd_assoc, ← F.map_comp_assoc, lift_snd,
        monoidal_map_lift_comp F _ _ _ _ cc (internalPowComparison F eN m) _ hmap, ← Category.assoc q,
        comp_lift, hq_snd, ← Category.assoc q, hq_fst]
      have hx : (F.map (fst (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n)
            (TauCeti.tensorPow N m)) ≫ δ F (TauCeti.tensorPow A n) (TauCeti.tensorPow (TauCeti.tensorPow A m) n) ≫
            (internalPowComparison F eA n ⊗ₘ cc)) ≫
            snd (TauCeti.tensorPow A' n) (TauCeti.tensorPow (TauCeti.tensorPow A' m) n) =
          F.map (fst (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow (TauCeti.tensorPow A m) n) (TauCeti.tensorPow N m) ≫
            snd (TauCeti.tensorPow A n) (TauCeti.tensorPow (TauCeti.tensorPow A m) n)) ≫ cc := by
        rw [F.map_comp]; simp only [Category.assoc, tensorHom_snd, δ_snd_assoc]
      rw [hx]
  have hR : F.map φ ≫ θ ≫ equalizer.ι (internalDot zN' addN' sN' n)
        (toUnit (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n) ≫ zN') =
      F.map ιW ≫ F.map (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
        internalMapPowLeft (internalDot zN addN sN m) n)) ≫ p.hom := by
    rw [hθι, ← F.map_comp_assoc, hφ, F.map_comp, Category.assoc]
  rw [← cancel_mono (equalizer.ι (internalDot zN' addN' sN' n)
    (toUnit (TauCeti.tensorPow A' n ⊗ TauCeti.tensorPow N' n) ≫ zN'))]
  rw [Category.assoc, hφ', ← Category.assoc, equalizer.lift_ι, Category.assoc, hψ,
    Category.assoc, hR]

end CategoryTheory.Sheaf
