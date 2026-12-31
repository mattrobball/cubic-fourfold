module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomial_transport

public section
open CategoryTheory Limits
namespace HodgeAtoms

/-- Transport adjoint monomials, preserving their normalization. -/
theorem coinductionCharacterReindex
    {C D E I : Type*} [Category* C] [Category* D] [Category* E]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {P' : C ⥤ E} {R' : E ⥤ C} (b : P' ⊣ R')
    (F : D ⥤ E) (ff : F.FullyFaithful) (e : P ⋙ F ≅ P') (Y : C)
    (t : I → (P.obj Y ⟶ P.obj Y)) (c : I → (𝟭 E ≅ 𝟭 E)) (i₀ : I)
    (he : ∀ i, F.map (t i) = (c i).hom.app (F.obj (P.obj Y)))
    (ht : t i₀ = 𝟙 _)
    (hc : Nonempty (IsColimit (Cofan.mk (R.obj (P.obj Y)) fun i => a.homEquiv _ _ (t i)))) :
    Nonempty (IsColimit (Cofan.mk (R'.obj (P'.obj Y)) fun i => b.homEquiv _ _ ((c i).hom.app (P'.obj Y)))) ∧
      (c i₀).hom.app (P'.obj Y) = 𝟙 _ := by
  have hs (i) : e.inv.app Y ≫ F.map (t i) ≫ e.hom.app Y = (c i).hom.app (P'.obj Y) := by
    have hn : (c i).hom.app (F.obj (P.obj Y)) ≫ e.hom.app Y =
        e.hom.app Y ≫ (c i).hom.app (P'.obj Y) := ((c i).hom.naturality (e.hom.app Y)).symm
    rw [he, hn, Iso.inv_hom_id_app_assoc]
  constructor
  · have hh := coinductionMonomialTransport a b F ff e Y t hc.some
    simp only [hs] at hh
    exact hh
  · rw [← hs, ht, F.map_id]
    change e.inv.app Y ≫ 𝟙 ((P ⋙ F).obj Y) ≫ e.hom.app Y = 𝟙 (P'.obj Y)
    rw [Category.id_comp, Iso.inv_hom_id_app]

/-- A normalized family whose adjoints give a coproduct on the indicated objects. -/
def IsNormalizedCharacterCofan
    {C D : Type*} [Category* C] [Category* D]
    {I : Type} [One I]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    (t : I → ∀ N : D, N ⟶ N) (hq : C → Prop) : Prop :=
  ∀ Y : C, hq Y → t 1 (P.obj Y) = 𝟙 (P.obj Y) ∧
      Nonempty (IsColimit (Cofan.mk (R.obj (P.obj Y)) fun i : ULift.{1} I =>
        a.homEquiv Y (P.obj Y) (t i.down (P.obj Y))))

/-- Construct the normalized family from pointwise coproducts. -/
theorem IsNormalizedCharacterCofan.of_colimit
    {C D : Type*} [Category* C] [Category* D]
    {I : Type} [One I]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    (t : I → ∀ N : D, N ⟶ N) (hq : C → Prop)
    (h : ∀ Y : C, hq Y → t 1 (P.obj Y) = 𝟙 (P.obj Y) ∧
      Nonempty (IsColimit (Cofan.mk (R.obj (P.obj Y)) fun i : ULift.{1} I =>
        a.homEquiv Y (P.obj Y) (t i.down (P.obj Y))))) :
    IsNormalizedCharacterCofan a t hq := by exact h

/-- Transport a normalized family acting on every object, indexed in a larger universe. -/
theorem coinductionNormalizedTransfer
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {I : Type} [One I]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {A : C ⥤ E} {S : E ⥤ C} (b : A ⊣ S)
    (t : I → ∀ N : D, N ⟶ N)
    (hq : C → Prop)
    (hn : IsNormalizedCharacterCofan a t hq) :
    ∀ K : D ⥤ E, K.FullyFaithful → (P ⋙ K ≅ A) →
    ∀ c : I → (𝟭 E ≅ 𝟭 E),
      (∀ (i : I) (N : D), K.map (t i N) = (c i).hom.app (K.obj N)) →
    ∀ Y : C, hq Y →
      Nonempty (IsColimit (Cofan.mk (S.obj (A.obj Y)) fun i : ULift.{1} I =>
        b.homEquiv Y (A.obj Y) ((c i.down).hom.app (A.obj Y)))) ∧
      (c 1).hom.app (A.obj Y) = 𝟙 _ := by
  intro K ff e c hc Y hY
  exact coinductionCharacterReindex a b K ff e Y
    (fun i : ULift.{1} I => t i.down (P.obj Y)) (fun i => c i.down) (ULift.up 1)
    (fun i => hc i.down (P.obj Y)) (hn Y hY).1 (hn Y hY).2

end HodgeAtoms
