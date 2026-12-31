module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Grothendieck

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v w

/-- If two morphisms of a contravariant Grothendieck construction are
heterogeneously equal and their source and target objects are equal, then their
fibre morphisms are heterogeneously equal. -/
theorem heq_fiber_of_heq_eq {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {a₁ a₂ b₁ b₂ : F.CoGrothendieck} {m₁ : a₁ ⟶ b₁} {m₂ : a₂ ⟶ b₂}
    (h : HEq m₁ m₂) (ha : a₁ = a₂) (hb : b₁ = b₂) : HEq m₁.fiber m₂.fiber := by
  subst ha
  subst hb
  have e : m₁ = m₂ := eq_of_heq h
  subst e
  exact HEq.rfl

/-- Heterogeneous equality of morphisms is preserved under postcomposition
when the sources are equal. -/
theorem heq_comp_right_of_domain_eq {C : Type*} [Category* C] {a₁ a₂ b c : C}
    {f₁ : a₁ ⟶ b} {f₂ : a₂ ⟶ b} {k : b ⟶ c}
    (h : HEq f₁ f₂) (ha : a₁ = a₂) : HEq (f₁ ≫ k) (f₂ ≫ k) := by
  subst ha
  have e : f₁ = f₂ := eq_of_heq h
  subst e
  exact HEq.rfl

/-- Casting an element along a type equality is heterogeneously equal to the
element. -/
theorem heq_cast {α β : Sort u} (h : α = β) (a : α) : HEq (cast h a) a := by
  subst h
  exact HEq.rfl

/-- Precomposition with an identity transport is heterogeneously equal to the
original morphism. -/
theorem heq_eqToHom_comp {C : Type*} [Category* C] {a a' b : C} (h : a = a')
    (m : a' ⟶ b) : HEq (eqToHom h ≫ m) m := by
  cases h
  simp

/-- Conjugating a morphism by identity transports is heterogeneously equal to
the original morphism. -/
theorem heq_eqToHom_conj {C : Type*} [Category* C] {a a' b b' : C} (ha : a = a')
    (hb : b' = b) (m : a' ⟶ b') : HEq (eqToHom ha ≫ m ≫ eqToHom hb) m := by
  cases ha
  cases hb
  simp

/-- Identities at equal objects are heterogeneously equal. -/
theorem heq_id {C : Type*} [Category* C] {a b : C} (h : a = b) :
    HEq (𝟙 a) (𝟙 b) := by
  subst h
  exact HEq.rfl

/-- An identity transport is heterogeneously equal to the identity. -/
theorem heq_eqToHom_id {C : Type*} [Category* C] {a b : C} (h : a = b) :
    HEq (eqToHom h) (𝟙 b) := by
  subst h
  exact HEq.rfl

/-- Postcomposing with an identity transport is heterogeneously equal to
the original morphism. -/
theorem heq_comp_eqToHom_right {C : Type*} [Category* C] {a b b' : C}
    (h : b = b') (m : a ⟶ b) : HEq (m ≫ eqToHom h) m := by
  subst h
  simp

/-- The base of an object transported along an equality of pseudofunctors is
the original base. -/
theorem cast_obj_base {C : Type*} [Category* C]
    {F₁ F₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} (h : F₁ = F₂)
    (a : F₁.CoGrothendieck) :
    (cast (congrArg Pseudofunctor.CoGrothendieck h) a).base = a.base := by
  subst h
  rfl

/-- The fibre of an object transported along an equality of pseudofunctors is
heterogeneously equal to the original fibre. -/
theorem cast_obj_fiber_heq {C : Type*} [Category* C]
    {F₁ F₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} (h : F₁ = F₂)
    (a : F₁.CoGrothendieck) :
    HEq (cast (congrArg Pseudofunctor.CoGrothendieck h) a).fiber a.fiber := by
  subst h
  exact HEq.rfl

/-- An object of a contravariant Grothendieck construction with fibre cast
along a base equality equals the original object. -/
theorem coGroth_obj_cast_fiber_eq {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} {b₁ b₂ : C} (h : b₁ = b₂)
    (ξ : F.obj ⟨op b₁⟩) :
    (⟨b₂, cast (congrArg (fun b => ↥(F.obj ⟨op b⟩)) h) ξ⟩ : F.CoGrothendieck) =
      ⟨b₁, ξ⟩ := by
  subst h
  rfl

/-- Heterogeneously equal morphisms of a contravariant Grothendieck
construction with equal sources and targets have heterogeneously equal
bases. -/
theorem heq_base_of_heq_eq {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {a₁ a₂ b₁ b₂ : F.CoGrothendieck} {m₁ : a₁ ⟶ b₁} {m₂ : a₂ ⟶ b₂}
    (h : HEq m₁ m₂) (ha : a₁ = a₂) (hb : b₁ = b₂) : HEq m₁.base m₂.base := by
  subst ha
  subst hb
  obtain rfl := eq_of_heq h
  exact HEq.rfl

/-- Objects of a contravariant Grothendieck construction with equal bases and
heterogeneously equal fibres are equal. -/
theorem coGroth_ext_of_heq {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {a b : F.CoGrothendieck} (hbase : a.base = b.base)
    (hfiber : HEq a.fiber b.fiber) : a = b := by
  cases a with
  | mk ba ξa =>
    cases b with
    | mk bb ξb =>
      dsimp only [] at hbase hfiber
      subst hbase
      have hξ : ξa = ξb := eq_of_heq hfiber
      subst hξ
      rfl

/-- The fibre inclusion of a contravariant Grothendieck construction is
faithful. -/
instance coGrothIotaFaithful {C : Type*} [Category* C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}) (U : C) :
    (Pseudofunctor.CoGrothendieck.ι F U).Faithful where
  map_injective := by
    intro X Y φ ψ h
    have hf := Pseudofunctor.CoGrothendieck.Hom.congr h
    simp only [Pseudofunctor.CoGrothendieck.ι_map_fiber] at hf
    change φ ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app Y = (ψ ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app Y) ≫ 𝟙 _ at hf
    simp only [Category.comp_id] at hf
    exact (cancel_mono ((F.mapId ⟨op U⟩).inv.toNatTrans.app _)).mp hf

set_option linter.defProp false in
/-- The equality of hom-types induced by equalities of source and target objects. -/
def castHomEq {C : Type*} [Category* C] : {a a' b b' : C} → a = a' → b = b' →
    (a ⟶ b) = (a' ⟶ b')
  | _, _, _, _, rfl, rfl => rfl

/-- Casting a morphism along equalities of source and target is conjugation by
identity transports. -/
theorem castHomEq_val {C : Type*} [Category* C] {a a' b b' : C} (ha : a = a') (hb : b = b')
    (m : a ⟶ b) :
    cast (castHomEq ha hb) m = eqToHom ha.symm ≫ m ≫ eqToHom hb := by
  cases ha
  cases hb
  simp

/-- Casting a composite along equalities of objects equals the composite of the
casts. -/
theorem castHomEq_comp {C : Type*} [Category* C] {a a' b b' c c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') (m : a ⟶ b) (k : b ⟶ c) :
    cast (castHomEq ha hc) (m ≫ k) =
      cast (castHomEq ha hb) m ≫ cast (castHomEq hb hc) k := by
  cases ha
  cases hb
  cases hc
  rfl

/-- Casting along equalities of source and target preserves invertibility. -/
theorem castHomEq_isIso {C : Type*} [Category* C] {a a' b b' : C} (ha : a = a') (hb : b = b')
    (m : a ⟶ b) [IsIso m] : IsIso (cast (castHomEq ha hb) m) := by
  cases ha
  cases hb
  exact ‹IsIso m›

/-- Casting the identity along an equality of objects is the identity. -/
theorem castHomEq_id {C : Type*} [Category* C] {a a' : C} (ha : a = a') :
    cast (castHomEq ha ha) (𝟙 a) = 𝟙 a' := by
  cases ha
  rfl

end HodgeAtoms.Stack
