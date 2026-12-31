module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells

/-!
# The equivariance cell of a map of labelled total categories

Let `α : B ⟶ B'` be a strong transformation, let `i` be a map of slice extensions, and let `e`
compare `i` with the restriction of `α`. Two families of labelled arrows `tY`, `tX` with the same
labels give the cell that makes `i` equivariant: its component is `e`, followed by the image under
`α` of the arrow `tY`, followed by the inverse of `e`, followed by the inverse of `tX`.
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}} (α : B ⟶ B')

theorem labelledArrowMap_id (x : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck) :
    labelledArrowMap α (𝟙 ((labelledTotalInclusion B P.singleObjSection.toFunctor).obj x)) = 𝟙 _ :=
  (congrArg (labelledArrowMap α) (CategoryTheory.Functor.map_id _ x).symm).trans
    ((labelledArrowMap_map α (𝟙 x)).trans ((congrArg _ (CategoryTheory.Functor.map_id _ x)).trans
      (CategoryTheory.Functor.map_id _ _)))

/-- The action of `α` on isomorphisms of functors to the labelled total category. -/
theorem exists_labelledIsoMap {W : Type*} [Category* W]
    {K K' : W ⥤ (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
    (t : K ⋙ labelledTotalInclusion B P.singleObjSection.toFunctor ≅
      K' ⋙ labelledTotalInclusion B P.singleObjSection.toFunctor) :
    ∃ θ : (K ⋙ Pseudofunctor.CoGrothendieck.map
          (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)) ⋙
          labelledTotalInclusion B' P.singleObjSection.toFunctor ≅
        (K' ⋙ Pseudofunctor.CoGrothendieck.map
          (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)) ⋙
          labelledTotalInclusion B' P.singleObjSection.toFunctor,
      ∀ x, θ.hom.app x = labelledArrowMap α (x := K.obj x) (y := K'.obj x) (t.hom.app x) := by
  refine ⟨NatIso.ofComponents (fun x =>
    { hom := labelledArrowMap α (x := K.obj x) (y := K'.obj x) (t.hom.app x)
      inv := labelledArrowMap α (x := K'.obj x) (y := K.obj x) (t.inv.app x)
      hom_inv_id := ?_
      inv_hom_id := ?_ }) (fun {x y} f => ?_), fun x => rfl⟩
  · exact (labelledArrowMap_comp α _ _).symm.trans
      ((congrArg (labelledArrowMap α (x := K.obj x) (y := K.obj x)) (t.hom_inv_id_app x)).trans
        (labelledArrowMap_id α (K.obj x)))
  · exact (labelledArrowMap_comp α _ _).symm.trans
      ((congrArg (labelledArrowMap α (x := K'.obj x) (y := K'.obj x)) (t.inv_hom_id_app x)).trans
        (labelledArrowMap_id α (K'.obj x)))
  · have h := congrArg (labelledArrowMap α (x := K.obj x) (y := K'.obj y)) (t.hom.naturality f)
    refine Eq.trans ?_ (h.trans ?_)
    · refine Eq.trans ?_ (labelledArrowMap_comp α _ _).symm
      exact congrArg (fun k => k ≫ _) (labelledArrowMap_map α (K.map f)).symm
    · refine (labelledArrowMap_comp α _ _).trans ?_
      exact congrArg (fun k => _ ≫ k) (labelledArrowMap_map α (K'.map f))

/-- The action of `α` keeps labels. -/
theorem HasVerticalLabel.labelledArrowMap
    {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck} {V : C}
    {b : Over S} {g : P.obj (op b)}
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    (hφ : HasVerticalLabel V g φ) :
    HasVerticalLabel V g (Stack.labelledArrowMap α φ) := by
  obtain ⟨h₁, β, hβ, h⟩ := (hasVerticalLabel_iff V g φ).mp hφ
  exact (hasVerticalLabel_iff V g _).mpr
    ⟨(labelledArrowBase_labelledArrowMap α φ).symm ▸ h₁, β, hβ,
      (labelledArrowLabel_labelledArrowMap α φ).trans h⟩

/-- The label may be replaced by an equal one. -/
private theorem hasVerticalLabel_congr
    {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck} {V : C}
    {b : Over S} {g g' : P.obj (op b)}
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    (hφ : HasVerticalLabel V g φ) (h : g = g') : HasVerticalLabel V g' φ :=
  h ▸ hφ

/-- An arrow of a total category over an identity lies over the identity of the test object. -/
theorem vertical_base_of_forget {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {x y : Z.CoGrothendieck} (f : x ⟶ y) {a : Over S} {V : C} (ha : a.left = V)
    (h : (Pseudofunctor.CoGrothendieck.forget Z).IsHomLift (𝟙 a) f) :
    (Over.forget S).IsHomLift (𝟙 V) f.base := by
  have h₁ : x.base = a := IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget Z) (𝟙 a) f
  have h₂ : y.base = a := IsHomLift.codomain_eq (Pseudofunctor.CoGrothendieck.forget Z) (𝟙 a) f
  have h₃ : f.base = eqToHom h₁ ≫ 𝟙 a ≫ eqToHom h₂.symm :=
    IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget Z) (𝟙 a) f
  refine IsHomLift.of_fac' (Over.forget S) (𝟙 V) f.base ((congrArg Comma.left h₁).trans ha)
    ((congrArg Comma.left h₂).trans ha) ?_
  rw [h₃]
  simp [Over.eqToHom_left]

variable {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B) ⟶
    sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  (vertical : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))

include vertical in
theorem comparison_base_vertical (V : C)
    (y : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩) :
    (Over.forget S).IsHomLift (𝟙 V) (e.hom.app ⟨V, y⟩).base :=
  vertical_base_of_forget _ y.2 (vertical ⟨V, y⟩)

include vertical in
theorem comparison_inv_base_vertical (V : C)
    (y : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩) :
    (Over.forget S).IsHomLift (𝟙 V) (e.inv.app ⟨V, y⟩).base := by
  have h : (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj ⟨V, y⟩).base) (e.app ⟨V, y⟩).hom :=
    vertical ⟨V, y⟩
  exact vertical_base_of_forget _ y.2
    (@IsHomLift.lift_id_inv _ _ _ _ (Pseudofunctor.CoGrothendieck.forget _)
      ((sliceExtensionTotalComparison _).obj ⟨V, y⟩).base _ _ (e.app ⟨V, y⟩) h)

variable {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
  {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
  (tY : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) prY)
  (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
    totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)

/-- The composite that the component of the equivariance cell, followed by `tX`, has to be. -/
noncomputable abbrev equivarianceComposite (V : C) (z : W.obj ⟨op V⟩) :
    (totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) (actY ≫ i)).obj ⟨V, z⟩ ⟶
      (totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) (j ≫ prX)).obj ⟨V, z⟩ :=
  (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
      (e.hom.app ⟨V, (actY.app ⟨op V⟩).toFunctor.obj z⟩) ≫
    labelledArrowMap α (x := pointTotal actY V z) (y := pointTotal prY V z) (tY.hom.app ⟨V, z⟩) ≫
    (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
      (e.inv.app ⟨V, (prY.app ⟨op V⟩).toFunctor.obj z⟩) ≫
    cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) H V z

/-- The identity that the component at a point of an equivariance cell satisfies in the labelled
total category. -/
abbrev EquivarianceCellIdentityAt (cell : actY ≫ i ≅ j ≫ actX) (V : C) (z : W.obj ⟨op V⟩) : Prop :=
  cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) cell V z ≫
      tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩ =
    equivarianceComposite α e H tY V z

include vertical in
/-- The equivariance cell, if the labels of `tY` at a point and of `tX` at its image agree. -/
theorem exists_equivariance_cell
    (ptY : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (pointTotal prY V z).base))
    (htY : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
      (y := pointTotal prY V z) V (ptY V z) (tY.hom.app ⟨V, z⟩))
    (ptX : ∀ (V : C) (z : W'.obj ⟨op V⟩), P.obj (op (pointTotal prX V z).base))
    (htX : ∀ (V : C) (z : W'.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actX V z)
      (y := pointTotal prX V z) V (ptX V z) (tX.hom.app ⟨V, z⟩))
    (hpt : ∀ (V : C) (z : W.obj ⟨op V⟩) (b : Over S) (β : b ⟶ (pointTotal prY V z).base)
      (β' : b ⟶ (pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z)).base),
      (Over.forget S).IsHomLift (𝟙 V) β → (Over.forget S).IsHomLift (𝟙 V) β' →
      P.map β.op (ptY V z) = P.map β'.op (ptX V ((j.app ⟨op V⟩).toFunctor.obj z))) :
    ∃ cell : actY ≫ i ≅ j ≫ actX, ∀ (V : C) (z : W.obj ⟨op V⟩),
      EquivarianceCellIdentityAt α e H tY tX cell V z := by
  obtain ⟨θ₁, h₁⟩ := exists_natIso_totalAfter_comp
    (labelledTotalInclusion B' P.singleObjSection.toFunctor) actY i
  obtain ⟨θ₂, h₂⟩ := exists_natIso_totalAfter_comp
    (labelledTotalInclusion B' P.singleObjSection.toFunctor) prY i
  obtain ⟨θ₃, h₃⟩ := exists_labelledIsoMap α (K := Pseudofunctor.CoGrothendieck.map actY ⋙
    sliceExtensionTotalComparison _) (K' := Pseudofunctor.CoGrothendieck.map prY ⋙
      sliceExtensionTotalComparison _) tY
  obtain ⟨θ₄, h₄⟩ := exists_natIso_cellTotal
    (labelledTotalInclusion B' P.singleObjSection.toFunctor) H
  obtain ⟨θ₅, h₅⟩ := exists_natIso_precomp
    (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX j
  let e' := Functor.isoWhiskerRight e (labelledTotalInclusion B' P.singleObjSection.toFunctor)
  let θ' : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) (actY ≫ i) ≅
      totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) (j ≫ prX) :=
    θ₁ ≪≫ Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map actY) e' ≪≫ θ₃ ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map prY) e'.symm ≪≫ θ₂.symm ≪≫ θ₄
  have hθ₂ : ∀ y, θ₂.inv.app y = 𝟙 _ := fun y => by
    have h := θ₂.hom_inv_id_app y
    rw [h₂] at h
    exact (Category.id_comp _).symm.trans h
  have hθ' : ∀ (V : C) (z : W.obj ⟨op V⟩),
      θ'.hom.app ⟨V, z⟩ = equivarianceComposite α e H tY V z := by
    intro V z
    refine (congrArg₂ (fun k l => k ≫ l) (h₁ ⟨V, z⟩) (congrArg (fun k => _ ≫ k)
      (congrArg₂ (fun k l => k ≫ l) (h₃ ⟨V, z⟩) (congrArg (fun k => _ ≫ k)
        (congrArg₂ (fun k l => k ≫ l) (hθ₂ ⟨V, z⟩) (h₄ V z)))))).trans ?_
    refine (Category.id_comp _).trans ?_
    exact congrArg (fun k => _ ≫ _ ≫ _ ≫ k) (Category.id_comp _)
  obtain ⟨τ, hτ⟩ := exists_cell_of_label_one (θ' ≪≫ θ₅.symm) (fun V z => by
    let b := (pointTotal prY V z).base
    have hb : b.left = V := pointTotal_base_left prY V z
    have hY := htY V z
    have hX := htX V ((j.app ⟨op V⟩).toFunctor.obj z)
    obtain ⟨δ, hδ⟩ := cell_base_vertical H V z
    have hv' := comparison_inv_base_vertical α e vertical V ((prY.app ⟨op V⟩).toFunctor.obj z)
    have hv := comparison_base_vertical α e vertical V ((actY.app ⟨op V⟩).toFunctor.obj z)
    obtain ⟨δ', hδ', -, -⟩ := over_vertical_exists_inv _ (over_vertical_comp _ _ hv' hδ)
    have k₁ := hY.pull (𝟙 b) (over_vertical_id hb)
    have k₂ := (k₁.labelledArrowMap α)
    have k₃ := k₂.map_comp (e.hom.app ⟨V, (actY.app ⟨op V⟩).toFunctor.obj z⟩) hv
    have k₄ := k₃.comp_map (e.inv.app ⟨V, (prY.app ⟨op V⟩).toFunctor.obj z⟩) hv'
    have k₅ := k₄.comp_map ((H.hom.as.app ⟨op V⟩).toNatTrans.app z).1
      (totalProj_vertical_base _ ((H.hom.as.app ⟨op V⟩).toNatTrans.app z).2)
    have k₆ := hX.pull _ (over_vertical_comp _ _ hv' hδ)
    have hg := hpt V z b (𝟙 b) _ (over_vertical_id hb) (over_vertical_comp _ _ hv' hδ)
    have k₆' := hasVerticalLabel_congr k₆ hg.symm
    have k₇ : HasVerticalLabel (x := pointTotal (j ≫ actX) V z) (y := pointTotal (j ≫ prX) V z)
        V (b := b) (P.map (𝟙 b).op (ptY V z)) (θ₅.hom.app ⟨V, z⟩) := (h₅ V z).symm ▸ k₆'
    have k₈ := HasVerticalLabel.inv (θ₅.hom_inv_id_app ⟨V, z⟩) (θ₅.inv_hom_id_app ⟨V, z⟩) k₇
    have k₉ : HasVerticalLabel (x := pointTotal (actY ≫ i) V z) (y := pointTotal (j ≫ prX) V z)
        V (b := b) (P.map (𝟙 b).op (ptY V z)) (θ'.hom.app ⟨V, z⟩) := by
      rw [hθ' V z]
      simpa only [equivarianceComposite, Category.assoc] using k₅
    refine ⟨b, ?_⟩
    have k := k₉.comp k₈
    rw [mul_inv_cancel] at k
    exact k)
  refine ⟨τ, fun V z => ?_⟩
  unfold EquivarianceCellIdentityAt
  rw [hτ V z, ← hθ' V z, ← h₅ V z]
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun k => _ ≫ k) (θ₅.inv_hom_id_app ⟨V, z⟩)).trans (Category.comp_id _)

end HodgeAtoms.Stack
