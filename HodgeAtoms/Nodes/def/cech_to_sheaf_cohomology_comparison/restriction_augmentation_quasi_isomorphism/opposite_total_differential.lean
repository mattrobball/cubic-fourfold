module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HodgeAtoms

attribute [local instance] siteCechTotalComplexShape

local notation "upNat" => ComplexShape.up ℕ
local notation "downNat" => ComplexShape.down ℕ

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The degreewise comparison from a total complex of opposite summands to the opposite of
the original total complex commutes with the total differentials. -/
@[blueprint "opposite_total_differential"]
theorem oppositeTotalDifferential
    (K : HomologicalComplex₂ C upNat upNat) [K.HasTotal upNat] :
    let Kopp : HomologicalComplex₂ Cᵒᵖ downNat downNat :=
      ((HomologicalComplex.opFunctor C upNat).mapHomologicalComplex downNat).obj K.op
    ∀ (e : ∀ n, (Kopp.total downNat).X n ≅ op ((K.total upNat).X n)),
      (∀ n p q (hpq : p + q = n),
        Kopp.ιTotal downNat p q n hpq ≫ (e n).hom ≫ (K.ιTotal upNat p q n hpq).op = 𝟙 _) →
      (∀ n p q r s (hpq : p + q = n) (hrs : r + s = n), (p, q) ≠ (r, s) →
        Kopp.ιTotal downNat p q n hpq ≫ (e n).hom ≫ (K.ιTotal upNat r s n hrs).op = 0) →
      ∀ i j, (downNat).Rel i j →
        (e i).hom ≫ ((K.total upNat).d j i).op = (Kopp.total downNat).d i j ≫ (e j).hom := by
  intro Kopp e hdiag hoff i j hij
  obtain rfl : j + 1 = i := hij
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  apply Quiver.Hom.unop_inj
  apply HomologicalComplex₂.total.hom_ext
  intro r s hrs
  apply Quiver.Hom.op_inj
  have hrs₁ : (r + 1) + s = j + 1 := by
    change r + s = j at hrs
    omega
  have hrs₂ : r + (s + 1) = j + 1 := by
    change r + s = j at hrs
    omega
  have h₁ :
      Kopp.ιTotal downNat p q (j + 1) hpq ≫ (e (j + 1)).hom ≫
        (K.ιTotal upNat r s j hrs ≫ K.D₁ upNat j (j + 1)).op =
      Kopp.d₁ downNat p q j ≫ (e j).hom ≫ (K.ιTotal upNat r s j hrs).op := by
    rw [K.ι_D₁, K.d₁_eq upNat (show (upNat).Rel r (r + 1) from rfl) s _ hrs₁]
    simp only [show ComplexShape.ε₁ upNat upNat upNat (r, s) = 1 from rfl, one_smul, op_comp]
    rw [← Category.assoc (e (j + 1)).hom,
      ← Category.assoc (Kopp.ιTotal downNat p q (j + 1) hpq)]
    cases p with
    | zero =>
      rw [hoff _ _ _ _ _ _ _ (by simp), zero_comp,
        Kopp.d₁_eq_zero downNat _ _ _ (by simp [ComplexShape.down]), zero_comp]
    | succ p =>
      have hp : p + q = j := by
        change (p + 1) + q = j + 1 at hpq
        omega
      rw [Kopp.d₁_eq downNat (show (downNat).Rel (p + 1) p from rfl) q j hp]
      simp only [show ComplexShape.ε₁ downNat downNat downNat (p + 1, q) = 1 from rfl, one_smul]
      rw [Category.assoc ((Kopp.d (p + 1) p).f q)]
      by_cases he : (p, q) = (r, s)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [hdiag, hdiag, Category.id_comp, Category.comp_id]; rfl
      · have he' : (p + 1, q) ≠ (r + 1, s) := fun hh => he (by simpa using hh)
        rw [hoff _ _ _ _ _ _ _ he', hoff _ _ _ _ _ _ _ he, zero_comp, comp_zero]
  have units_op {B D : C} (k : ℤˣ) (g : B ⟶ D) : (k • g).op = k • g.op := rfl
  have h₂ :
      Kopp.ιTotal downNat p q (j + 1) hpq ≫ (e (j + 1)).hom ≫
        (K.ιTotal upNat r s j hrs ≫ K.D₂ upNat j (j + 1)).op =
      Kopp.d₂ downNat p q j ≫ (e j).hom ≫ (K.ιTotal upNat r s j hrs).op := by
    rw [K.ι_D₂, K.d₂_eq upNat r (show (upNat).Rel s (s + 1) from rfl) _ hrs₂]
    simp only [show ComplexShape.ε₂ upNat upNat upNat (r, s) = (-1 : ℤˣ) ^ r from rfl,
      units_op, op_comp, Linear.comp_units_smul]
    rw [← Category.assoc (e (j + 1)).hom,
      ← Category.assoc (Kopp.ιTotal downNat p q (j + 1) hpq)]
    cases q with
    | zero =>
      rw [hoff _ _ _ _ _ _ _ (by simp), zero_comp, smul_zero,
        Kopp.d₂_eq_zero downNat _ _ _ (by simp [ComplexShape.down]), zero_comp]
    | succ q =>
      have hq : p + q = j := by
        change p + (q + 1) = j + 1 at hpq
        omega
      rw [Kopp.d₂_eq downNat p (show (downNat).Rel (q + 1) q from rfl) j hq]
      simp only [show ComplexShape.ε₂ downNat downNat downNat (p, q + 1) = (-1 : ℤˣ) ^ p from rfl,
        Linear.units_smul_comp]
      rw [Category.assoc ((Kopp.X p).d (q + 1) q)]
      by_cases he : (p, q) = (r, s)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [hdiag, hdiag, Category.id_comp, Category.comp_id]; rfl
      · have he' : (p, q + 1) ≠ (r, s + 1) := fun hh => he (by simpa using hh)
        rw [hoff _ _ _ _ _ _ _ he', hoff _ _ _ _ _ _ _ he, zero_comp, comp_zero,
          smul_zero, smul_zero]
  simpa only [HomologicalComplex₂.total_d, Preadditive.comp_add, Preadditive.add_comp,
    op_add, op_comp, Quiver.Hom.op_unop, Category.assoc, HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.ι_D₂_assoc] using congrArg₂ (· + ·) h₁ h₂

end HodgeAtoms
