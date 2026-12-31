module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data

public noncomputable section

universe u v w ux vx ud vd uc vc uD vD

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Abstract existence of a strong transformation between pseudofunctors equal to diagrams
of a localized Picard assignment, heterogeneous-equal to the assigned localized map. -/
theorem exists_localizedMaps_heq {X : Type*} [Category* X] {D : Type*} [Category* D]
    {B : Type*} [Category* B]
    {H : X → PicardStackDiagram B} {h : ∀ K, (H K).Transition} {q : X → D}
    {A : PicardStackDiagram.LocalizedMaps H h q →
      (∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)) → Prop}
    {P P' : LocallyDiscrete B ⥤ᵖ Cat} {x y : X}
    (hex : ∃ (m : PicardStackDiagram.LocalizedMaps H h q)
      (c : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)), A (@m) (@c))
    (hP : P = (H x).diagram) (hP' : P' = (H y).diagram) (f : q x ⟶ q y) :
    ∃ α : P ⟶ P', ∃ (m : PicardStackDiagram.LocalizedMaps H h q)
      (c : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
      A (@m) (@c) ∧ HEq α (m f).toStrongTrans := by
  obtain ⟨m, c, hm⟩ := hex
  subst hP hP'
  exact ⟨_, m, c, hm, HEq.rfl⟩

/-- Homological complex types for any two `HasZeroMorphisms` instances on the same category
and equal complex shapes coincide. -/
theorem homologicalComplex_eq_of_zero {A : Type*} [Category* A]
    (z₁ z₂ : HasZeroMorphisms A) {ι : Type*} {c₁ c₂ : ComplexShape ι} (hc : c₁ = c₂) :
    @HomologicalComplex ι A _ z₁ c₁ = @HomologicalComplex ι A _ z₂ c₂ := by
  obtain rfl : z₁ = z₂ := Subsingleton.elim _ _
  subst hc
  rfl

/-- Category instances on homological complexes for any two `HasZeroMorphisms` instances on
the same category and equal complex shapes are heterogeneous-equal. -/
theorem homologicalComplex_category_heq_of_zero {A : Type*} [Category* A]
    (z₁ z₂ : HasZeroMorphisms A) {ι : Type*} {c₁ c₂ : ComplexShape ι} (hc : c₁ = c₂) :
    HEq (@HomologicalComplex.instCategory ι A _ z₁ c₁)
      (@HomologicalComplex.instCategory ι A _ z₂ c₂) := by
  obtain rfl : z₁ = z₂ := Subsingleton.elim _ _
  subst hc
  exact HEq.rfl

/-- Transported good-truncation arrow functors for any choices of `HasZeroMorphisms`,
`HasKernels`, and `HasCokernels` instances are heterogeneous-equal. -/
theorem transportedGoodTruncation_heq {A : Type*} [Category* A]
    (z₁ z₂ z₁' z₂' : HasZeroMorphisms A)
    (hk₁ : @HasKernels A _ z₁') (hk₂ : @HasKernels A _ z₂')
    (hc₁ : @HasCokernels A _ z₁') (hc₂ : @HasCokernels A _ z₂') :
    HEq (transportComplexZero z₁ z₁' ⋙ @HodgeAtoms.goodTruncationArrow A _ z₁' hk₁ hc₁)
      (transportComplexZero z₂ z₂' ⋙ @HodgeAtoms.goodTruncationArrow A _ z₂' hk₂ hc₂) := by
  obtain rfl : z₁ = z₂ := Subsingleton.elim _ _
  obtain rfl : z₁' = z₂' := Subsingleton.elim _ _
  obtain rfl : hk₁ = hk₂ := Subsingleton.elim _ _
  obtain rfl : hc₁ = hc₂ := Subsingleton.elim _ _
  exact HEq.rfl

/-- Pointwise equality of object values of heterogeneous-equal functors with the same target
on heterogeneous-equal objects. -/
theorem functor_obj_eq_of_heq {C₁ C₂ : Type uc} {D : Type uD}
    [iC₁ : Category.{vc} C₁] [iC₂ : Category.{vc} C₂] [Category.{vD} D]
    {F₁ : C₁ ⥤ D} {F₂ : C₂ ⥤ D} {K₁ : C₁} {K₂ : C₂}
    (hC : C₁ = C₂) (hiC : HEq iC₁ iC₂) (hF : HEq F₁ F₂) (hK : HEq K₁ K₂) :
    F₁.obj K₁ = F₂.obj K₂ := by
  subst hC
  obtain rfl : iC₁ = iC₂ := eq_of_heq hiC
  obtain rfl : F₁ = F₂ := eq_of_heq hF
  obtain rfl : K₁ = K₂ := eq_of_heq hK
  rfl

/-- Equality of `PicardStackDiagram.ofArrow` on equal arrows under any choices of
slice-sheafification instances. -/
theorem ofArrow_eq {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    (p₁ p₂ : ∀ U : C, HasWeakSheafify (J.over U) (Type w))
    (q₁ q₂ : ∀ U : C, (J.over U).WEqualsLocallyBijective (Type w))
    {d₁ d₂ : Arrow (Sheaf J AddCommGrpCat.{w})} (hd : d₁ = d₂) :
    @PicardStackDiagram.ofArrow C _ J p₁ q₁ d₁ =
    @PicardStackDiagram.ofArrow C _ J p₂ q₂ d₂ := by
  subst hd
  obtain rfl : p₁ = p₂ := Subsingleton.elim _ _
  obtain rfl : q₁ = q₂ := Subsingleton.elim _ _
  rfl

/-- Pointwise heterogeneous equality of `quotientPicardRestriction` on equal arrows
under any choices of slice-sheafification instances. -/
theorem quotientPicardRestriction_heq {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    (p₁ p₂ : ∀ U : C, HasWeakSheafify (J.over U) (Type w))
    (q₁ q₂ : ∀ U : C, (J.over U).WEqualsLocallyBijective (Type w))
    {d₁ d₂ : Arrow (Sheaf J AddCommGrpCat.{w})} (hd : d₁ = d₂) :
    HEq (@quotientPicardRestriction C _ J p₁ q₁ d₁)
      (@quotientPicardRestriction C _ J p₂ q₂ d₂) := by
  subst hd
  obtain rfl : p₁ = p₂ := Subsingleton.elim _ _
  obtain rfl : q₁ = q₂ := Subsingleton.elim _ _
  exact HEq.rfl

/-- Transport existence of a derived Picard assignment across heterogeneous-equal complex
categories, truncation functors, localization functors, and pointwise-equal diagrams and
transitions. -/
theorem isDerivedPicardAssignment_exists_of_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {X₁ X₂ : Type ux} {D₁ D₂ : Type ud}
    [iX₁ : Category.{vx} X₁] [iX₂ : Category.{vx} X₂]
    [iD₁ : Category.{vd} D₁] [iD₂ : Category.{vd} D₂]
    {p₁ p₂ : ∀ U : C, HasWeakSheafify (J.over U) (Type w)}
    {q₁ q₂ : ∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)}
    {T₁ : X₁ ⥤ Arrow (Sheaf J AddCommGrpCat.{w})}
    {T₂ : X₂ ⥤ Arrow (Sheaf J AddCommGrpCat.{w})}
    {Q₁ : X₁ ⥤ D₁} {Q₂ : X₂ ⥤ D₂}
    {H₁ : X₁ → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ}
    {H₂ : X₂ → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ}
    {h₁ : ∀ K, (H₁ K).Transition} {h₂ : ∀ K, (H₂ K).Transition}
    (hex : ∃ (m : PicardStackDiagram.LocalizedMaps H₁ h₁ Q₁.obj)
      (c : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L) (h₁ K) (h₁ L)),
      @IsDerivedPicardAssignment C _ J p₁ q₁ X₁ D₁ iX₁ iD₁ T₁ Q₁ H₁ h₁ (@m) (@c))
    (hX : X₁ = X₂) (hiX : HEq iX₁ iX₂) (hD : D₁ = D₂) (hiD : HEq iD₁ iD₂)
    (hT : HEq T₁ T₂) (hQ : HEq Q₁ Q₂)
    (hH : ∀ (K₁ : X₁) (K₂ : X₂), HEq K₁ K₂ → H₁ K₁ = H₂ K₂)
    (hh : ∀ (K₁ : X₁) (K₂ : X₂), HEq K₁ K₂ → HEq (h₁ K₁) (h₂ K₂)) :
    ∃ (m : PicardStackDiagram.LocalizedMaps H₂ h₂ Q₂.obj)
      (c : ∀ {K L}, (K ⟶ L) → (H₂ K).Hom (H₂ L) (h₂ K) (h₂ L)),
      @IsDerivedPicardAssignment C _ J p₂ q₂ X₂ D₂ iX₂ iD₂ T₂ Q₂ H₂ h₂ (@m) (@c) := by
  subst hX hD
  obtain rfl : iX₁ = iX₂ := eq_of_heq hiX
  obtain rfl : iD₁ = iD₂ := eq_of_heq hiD
  obtain rfl : p₁ = p₂ := Subsingleton.elim _ _
  obtain rfl : q₁ = q₂ := Subsingleton.elim _ _
  obtain rfl : T₁ = T₂ := eq_of_heq hT
  obtain rfl : Q₁ = Q₂ := eq_of_heq hQ
  obtain rfl : H₁ = H₂ := funext fun K => hH K K HEq.rfl
  obtain rfl : h₁ = h₂ := funext fun K => eq_of_heq (hh K K HEq.rfl)
  exact hex

/-- Equivalence of derived Picard map realization predicates across heterogeneous-equal
complex categories, truncation functors, localization functors, pointwise-equal diagrams
and transitions, and heterogeneous-equal morphisms. -/
theorem isDerivedPicardAssignment_iff_of_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {X₁ X₂ : Type ux} {D₁ D₂ : Type ud}
    [iX₁ : Category.{vx} X₁] [iX₂ : Category.{vx} X₂]
    [iD₁ : Category.{vd} D₁] [iD₂ : Category.{vd} D₂]
    {p₁ p₂ : ∀ U : C, HasWeakSheafify (J.over U) (Type w)}
    {q₁ q₂ : ∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)}
    {T₁ : X₁ ⥤ Arrow (Sheaf J AddCommGrpCat.{w})}
    {T₂ : X₂ ⥤ Arrow (Sheaf J AddCommGrpCat.{w})}
    {Q₁ : X₁ ⥤ D₁} {Q₂ : X₂ ⥤ D₂}
    {H₁ : X₁ → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ}
    {H₂ : X₂ → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ}
    {h₁ : ∀ K, (H₁ K).Transition} {h₂ : ∀ K, (H₂ K).Transition}
    {x₁ y₁ : X₁} {x₂ y₂ : X₂}
    {f₁ : Q₁.obj x₁ ⟶ Q₁.obj y₁} {f₂ : Q₂.obj x₂ ⟶ Q₂.obj y₂}
    {αType : Type (max u v (w + 1))} (α : αType)
    (hX : X₁ = X₂) (hiX : HEq iX₁ iX₂) (hD : D₁ = D₂) (hiD : HEq iD₁ iD₂)
    (hT : HEq T₁ T₂) (hQ : HEq Q₁ Q₂)
    (hH : ∀ (K₁ : X₁) (K₂ : X₂), HEq K₁ K₂ → H₁ K₁ = H₂ K₂)
    (hh : ∀ (K₁ : X₁) (K₂ : X₂), HEq K₁ K₂ → HEq (h₁ K₁) (h₂ K₂))
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (hf : HEq f₁ f₂) :
    (∃ (m : PicardStackDiagram.LocalizedMaps H₁ h₁ Q₁.obj)
      (c : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L) (h₁ K) (h₁ L)),
      @IsDerivedPicardAssignment C _ J p₁ q₁ X₁ D₁ iX₁ iD₁ T₁ Q₁ H₁ h₁ (@m) (@c) ∧
        HEq α (m f₁).toStrongTrans) ↔
    (∃ (m : PicardStackDiagram.LocalizedMaps H₂ h₂ Q₂.obj)
      (c : ∀ {K L}, (K ⟶ L) → (H₂ K).Hom (H₂ L) (h₂ K) (h₂ L)),
      @IsDerivedPicardAssignment C _ J p₂ q₂ X₂ D₂ iX₂ iD₂ T₂ Q₂ H₂ h₂ (@m) (@c) ∧
        HEq α (m f₂).toStrongTrans) := by
  subst hX hD
  obtain rfl : iX₁ = iX₂ := eq_of_heq hiX
  obtain rfl : iD₁ = iD₂ := eq_of_heq hiD
  obtain rfl : p₁ = p₂ := Subsingleton.elim _ _
  obtain rfl : q₁ = q₂ := Subsingleton.elim _ _
  obtain rfl : T₁ = T₂ := eq_of_heq hT
  obtain rfl : Q₁ = Q₂ := eq_of_heq hQ
  obtain rfl : H₁ = H₂ := funext fun K => hH K K HEq.rfl
  obtain rfl : h₁ = h₂ := funext fun K => eq_of_heq (hh K K HEq.rfl)
  obtain rfl : x₁ = x₂ := eq_of_heq hx
  obtain rfl : y₁ = y₂ := eq_of_heq hy
  obtain rfl : f₁ = f₂ := eq_of_heq hf
  exact Iff.rfl

end HodgeAtoms.Stack
