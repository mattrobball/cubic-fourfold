module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.HomCongr

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory Limits

universe v w u z

/-- Curry a bijective kernel evaluation, keeping its value on each class. -/
theorem traceKernel_curry_equiv
    {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryProducts C]
    [MonoidalCategory C] {T : Type z} [Category.{w} T] [Preadditive T]
    (L : T ⥤ C) [L.Additive] {E B : T} {D V W : C} [ExactPairing V D]
    (k : D ⟶ L.obj E) (c : V ⊗ L.obj B ≅ W)
    (h : Function.Bijective (fun x : E ⟶ B => k ≫ L.map x)) :
    ∃ e : (E ⟶ B) ≃+ (𝟙_ C ⟶ W), ∀ x,
      e x = tensorLeftHomEquiv (𝟙_ C) V D (L.obj B)
        ((ρ_ D).hom ≫ k ≫ L.map x) ≫ c.hom := by
  let : (tensorLeft V).IsRightAdjoint := (tensorLeftAdjunction V D).isRightAdjoint
  let a := tensorLeftHomEquiv (𝟙_ C) V D (L.obj B)
  let b := (Equiv.ofBijective _ h).trans
    (((ρ_ D).symm.homCongr (Iso.refl (L.obj B))).trans
      (a.trans ((Iso.refl (𝟙_ C)).homCongr c)))
  have hb (x : E ⟶ B) :
      b x = a ((ρ_ D).hom ≫ k ≫ L.map x) ≫ c.hom := by
    change 𝟙 _ ≫ a ((ρ_ D).hom ≫ (k ≫ L.map x) ≫ 𝟙 _) ≫ c.hom = _
    rw [Category.comp_id, Category.id_comp]
  have ha (f : D ⟶ L.obj B) :
      a ((ρ_ D).hom ≫ f) = η_ V D ≫ (tensorLeft V).map f := by
    apply a.symm.injective
    rw [Equiv.symm_apply_apply]
    exact (tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft f).symm
  refine ⟨{ toEquiv := b, map_add' := ?_ }, hb⟩
  intro x y
  change b (x + y) = b x + b y
  rw [hb, hb, hb, ha, ha, ha, L.map_add, Preadditive.comp_add,
    Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

end HodgeAtoms.Stack
