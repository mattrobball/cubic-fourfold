module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.prescribed_components
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.arrows
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.pasting
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.label.api

/-!
# Comparing the fixing cells of two actions with the same labels

Two maps of action products, compared by maps `p` on the source and `q` on the target which keep the
group labels, have action maps which are compared along `q`, and this comparison carries the fixing
cell of the first to that of the second.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)
variable {S : Scheme.{u}}

/-- Let `p` and `q` be maps of action products which commute with the projections to the source and
the target. The cell `c` carries the equality of projections over `H₁` to that over `H₂`. -/
abbrev ProjectionCellsAgree {W₁ W₂ U₁ U₂ Y X : SchPseudofunctor.{u}} {i : Y ⟶ X} {g₁ : W₁ ⟶ Y}
    {g₂ : W₂ ⟶ Y} {f₁ : U₁ ⟶ X} {f₂ : U₂ ⟶ X} {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂} {p : W₁ ⟶ W₂}
    {q : U₁ ⟶ U₂} (H₁ : g₁ ≫ i = j₁ ≫ f₁) (H₂ : g₂ ≫ i = j₂ ≫ f₂) (hp : g₁ = p ≫ g₂)
    (hq : f₁ = q ≫ f₂) (c : p ≫ j₂ ≅ j₁ ≫ q) : Prop :=
  eqToIso H₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j₁ (eqToIso hq) =
    (eqToIso (congrArg (fun k => k ≫ i) hp) ≪≫
        restrictCell (𝔇 := SchPseudofunctor.{u}) p j₂ (eqToIso H₂)) ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c f₂ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) j₁ q f₂

/-- The cell `w` carries the fixing cell of the first square to that of the second one along `p`,
followed by `c`. -/
abbrev FixingCellsAgree {W₁ W₂ U₁ U₂ Y X : SchPseudofunctor.{u}} {i : Y ⟶ X} {b₁ g₁ : W₁ ⟶ Y}
    {b₂ g₂ : W₂ ⟶ Y} {a₁ : U₁ ⟶ X} {a₂ : U₂ ⟶ X} {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂} {p : W₁ ⟶ W₂}
    {q : U₁ ⟶ U₂} (hp : g₁ = p ≫ g₂) (c₁ : g₁ ≅ b₁) (c₂ : g₂ ≅ b₂) (cell₁ : b₁ ≫ i ≅ j₁ ≫ a₁)
    (cell₂ : b₂ ≫ i ≅ j₂ ≫ a₂) (c : p ≫ j₂ ≅ j₁ ≫ q) (w : a₁ ≅ q ≫ a₂) : Prop :=
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c₁ i ≪≫ cell₁) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j₁ w =
    (eqToIso (congrArg (fun k => k ≫ i) hp) ≪≫
        restrictCell (𝔇 := SchPseudofunctor.{u}) p j₂
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c₂ i ≪≫ cell₂)) ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c a₂ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) j₁ q a₂

/-- The comparison `t` of an action map with a projection is at the point `z` the arrow with label `l`,
from the translate of the image of `z` to this image. -/
abbrev IsLabelArrowAt {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {W : SchPseudofunctor.{u}} {act pr : W ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    (t : totalAfter (labelledTotalInclusion B (J T)) act ≅ totalAfter (labelledTotalInclusion B (J T)) pr)
    (V : Scheme.{u}) (z : W.obj ⟨op V⟩) (l : (yonedaGrp.obj T).obj (op (pointTotal pr V z).base)) :
    Prop :=
  ∃ h : pointTotal act V z = ⟨(pointTotal pr V z).base,
      (B.map (singleObjSectionLabel (op (pointTotal pr V z).base) l).toLoc).toFunctor.obj
        (pointTotal pr V z).fiber⟩,
    t.hom.app ⟨V, z⟩ = (labelledTotalInclusion B (J T)).map (eqToHom h) ≫
      labelArrow B l (pointTotal pr V z).fiber

/-- The arrow with label `l` has the label `l`. -/
theorem IsLabelArrowAt.hasVerticalLabel {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {W : SchPseudofunctor.{u}} {act pr : W ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {t : totalAfter (labelledTotalInclusion B (J T)) act ≅ totalAfter (labelledTotalInclusion B (J T)) pr}
    {V : Scheme.{u}} {z : W.obj ⟨op V⟩} {l : (yonedaGrp.obj T).obj (op (pointTotal pr V z).base)}
    (ht : IsLabelArrowAt t V z l) :
    HasVerticalLabel (x := pointTotal act V z) (y := pointTotal pr V z) V l (t.hom.app ⟨V, z⟩) := by
  obtain ⟨h, h'⟩ := ht
  exact h'.symm ▸ hasVerticalLabel_eqToHom_labelArrow (pointTotal_base_left _ V z) _ _ h

/-- The cell `c` from `g` to `b` is given at every point by the unit comparison of the pseudofunctor. -/
abbrev IsUnitCell {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {W : SchPseudofunctor.{u}} {g b : W ⟶ sliceExtension ((J T).toPseudofunctor.comp B)} (c : g ≅ b) : Prop :=
  ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
      HEq ((sliceExtensionTotalComparison _).map ((CoGrothendieck.ι
          (sliceExtension ((J T).toPseudofunctor.comp B)) V).map
            ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι ((J T).toPseudofunctor.comp B) (pointTotal g V z).base).map
          ((((J T).toPseudofunctor.comp B).mapId
            ⟨op (pointTotal g V z).base⟩).inv.toNatTrans.app (pointTotal g V z).fiber))

/-- The labels `l₁` and `l₂` of the points of two action products agree along `q`: they do so after
pullback along arrows over the identity of the test scheme. -/
abbrev LabelsAgree {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {U₁ U₂ : SchPseudofunctor.{u}} {f₁ : U₁ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {f₂ : U₂ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)} (q : U₁ ⟶ U₂)
    (l₁ : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal f₁ V z).base))
    (l₂ : ∀ (V : Scheme.{u}) (z : U₂.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal f₂ V z).base)) : Prop :=
  ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩) (b : Over S)
      (β : b ⟶ (pointTotal f₁ V z).base)
      (β' : b ⟶ (pointTotal f₂ V ((q.app ⟨op V⟩).toFunctor.obj z)).base),
      (Over.forget S).IsHomLift (𝟙 V) β → (Over.forget S).IsHomLift (𝟙 V) β' →
      (yonedaGrp.obj T).map β.op (l₁ V z) =
        (yonedaGrp.obj T).map β'.op (l₂ V ((q.app ⟨op V⟩).toFunctor.obj z))

/-- The label of a point of the source and that of its image under `j` are equal when they are labels
over the same object. -/
abbrev SquareLabelsAgree {T : Grp (Over S)}
    {BY : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {W U : SchPseudofunctor.{u}} {g : W ⟶ sliceExtension ((J T).toPseudofunctor.comp BY)}
    {f : U ⟶ sliceExtension ((J T).toPseudofunctor.comp B)} (j : W ⟶ U)
    (k : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal g V z).base))
    (l : ∀ (V : Scheme.{u}) (z : U.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal f V z).base)) : Prop :=
  ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
    (pointTotal f V ((j.app ⟨op V⟩).toFunctor.obj z)).base = (pointTotal g V z).base →
      HEq (l V ((j.app ⟨op V⟩).toFunctor.obj z)) (k V z)

/-- A map `act` from `W` to a stack given by a pseudofunctor `B` with labels in `T`, with a projection
`pr`, a label for every point and a comparison of `act` with `pr` which is at every point the arrow with
this label. -/
structure LabelledActionMap {T : Grp (Over S)}
    (B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}) (W : SchPseudofunctor.{u}) where
  /-- The action map. -/
  act : W ⟶ sliceExtension ((J T).toPseudofunctor.comp B)
  /-- The projection. -/
  pr : W ⟶ sliceExtension ((J T).toPseudofunctor.comp B)
  /-- The comparison of the action map with the projection. -/
  translation : totalAfter (labelledTotalInclusion B (J T)) act ≅
    totalAfter (labelledTotalInclusion B (J T)) pr
  /-- The labels of the points. -/
  label : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal pr V z).base)
  /-- The comparison is at every point the arrow with the label of the point. -/
  isLabelArrow : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), IsLabelArrowAt translation V z (label V z)

/-- The comparison of a labelled action map with the projection has the label of the point. -/
theorem LabelledActionMap.hasVerticalLabel {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {W : SchPseudofunctor.{u}} (M : LabelledActionMap B W) (V : Scheme.{u}) (z : W.obj ⟨op V⟩) :
    HasVerticalLabel (x := pointTotal M.act V z) (y := pointTotal M.pr V z) V (M.label V z)
      (M.translation.hom.app ⟨V, z⟩) :=
  (M.isLabelArrow V z).hasVerticalLabel

/-- Labelled action maps whose labels agree along `q` are compared along `q`. -/
theorem LabelledActionMap.exists_cell {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {U₁ U₂ : SchPseudofunctor.{u}} (M₁ : LabelledActionMap B U₁) (M₂ : LabelledActionMap B U₂)
    {q : U₁ ⟶ U₂} (hq : M₁.pr = q ≫ M₂.pr) (hl : LabelsAgree q M₁.label M₂.label) :
    ∃ w : M₁.act ≅ q ≫ M₂.act, ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B (J T)) w V z ≫
          M₂.translation.hom.app ⟨V, (q.app ⟨op V⟩).toFunctor.obj z⟩ =
        M₁.translation.hom.app ⟨V, z⟩ ≫
          cellTotal (labelledTotalInclusion B (J T)) (eqToIso hq) V z :=
  exists_cell_of_equal_labels M₁.translation M₂.translation q hq M₁.label M₁.hasVerticalLabel
    M₂.label M₂.hasVerticalLabel hl

/-- After forgetting the label, a unit cell followed by the comparison of a labelled action map with the
projection is the identity. -/
theorem LabelledActionMap.forget_fixingArrow {T : Grp (Over S)}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {W : SchPseudofunctor.{u}}
    (N : LabelledActionMap (Trv[T,K]) W) (c : N.pr ≅ N.act) (hc : IsUnitCell c) (V : Scheme.{u})
    (z : W.obj ⟨op V⟩) :
    (labelledTotalForget (Grothendieck.forget
      (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map
        (fixingArrow N.translation c V z) = 𝟙 _ :=
  labelledTotalForget_fixingArrow_of_label N.translation c V z (N.label V z) (N.isLabelArrow V z)
    (hc V z)

/-- The automorphisms of the points given by the cells `c₁` and `c₂` from the projections to the action
maps, followed by the comparisons of the labelled action maps, agree along `p`. -/
abbrev LabelledActionMap.FixingArrowsAgree {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {W₁ W₂ : SchPseudofunctor.{u}} (N₁ : LabelledActionMap B W₁) (N₂ : LabelledActionMap B W₂)
    {p : W₁ ⟶ W₂} (hp : N₁.pr = p ≫ N₂.pr) (c₁ : N₁.pr ≅ N₁.act) (c₂ : N₂.pr ≅ N₂.act) : Prop :=
  ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩),
    fixingArrow N₁.translation c₁ V z ≫
        cellTotal (labelledTotalInclusion B (J T)) (eqToIso hp) V z =
      cellTotal (labelledTotalInclusion B (J T)) (eqToIso hp) V z ≫
        fixingArrow N₂.translation c₂ V ((p.app ⟨op V⟩).toFunctor.obj z)

/-- For a trivial action there is a functor which determines the arrows with a given label and takes the
automorphisms of the points given by unit cells to identities. -/
private theorem LabelledActionMap.exists_forget {T : Grp (Over S)}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hB : B = Trv[T,K]) : ∃ (E : Type (u + 1)) (_ : Category.{u} E) (Φ : LabelledTotal B ⥤ E),
      (∀ {x y : ((J T).toPseudofunctor.comp B).CoGrothendieck}
        (φ ψ : (labelledTotalInclusion B (J T)).obj x ⟶ (labelledTotalInclusion B (J T)).obj y),
        labelledArrowLabel φ = labelledArrowLabel ψ → Φ.map φ = Φ.map ψ → φ = ψ) ∧
      ∀ {W : SchPseudofunctor.{u}} (N : LabelledActionMap B W) (c : N.pr ≅ N.act), IsUnitCell c →
        ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), Φ.map (fixingArrow N.translation c V z) = 𝟙 _ := by
  subst hB
  exact ⟨_, _, labelledTotalForget (Grothendieck.forget
      (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K,
    fun φ ψ => labelled_hom_ext φ ψ, fun N c hc V z => N.forget_fixingArrow c hc V z⟩

/-- For a trivial action, the automorphisms of the points given by unit cells and by labelled action
maps whose labels agree along `p` agree along `p`. -/
theorem LabelledActionMap.fixingArrowsAgree_of_isUnitCell {T : Grp (Over S)}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hB : B = Trv[T,K]) {W₁ W₂ : SchPseudofunctor.{u}}
    (N₁ : LabelledActionMap B W₁) (N₂ : LabelledActionMap B W₂) {p : W₁ ⟶ W₂}
    (hp : N₁.pr = p ≫ N₂.pr) (hk : LabelsAgree p N₁.label N₂.label)
    (c₁ : N₁.pr ≅ N₁.act) (hc₁ : IsUnitCell c₁) (c₂ : N₂.pr ≅ N₂.act) (hc₂ : IsUnitCell c₂) :
    N₁.FixingArrowsAgree N₂ hp c₁ c₂ := by
  obtain ⟨E, _, Φ, hΦ, h⟩ := exists_forget hB
  exact fixingArrow_eq_of_equal_labels Φ hΦ N₁.translation N₂.translation c₁ c₂ p hp (h N₁ c₁ hc₁)
    (h N₂ c₂ hc₂) N₁.label N₁.hasVerticalLabel N₂.label N₂.hasVerticalLabel hk

/-- A cell with the components prescribed for the labels of labelled action maps satisfies the identity
of an equivariance cell. -/
theorem LabelledActionMap.identity_of_components {T : Grp (Over S)}
    {BY : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (α : BY ⟶ B)
    {i : sliceExtension ((J T).toPseudofunctor.comp BY) ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY)).obj z).base)
        (e.hom.app z))
    {W U : SchPseudofunctor.{u}} (N : LabelledActionMap BY W) (M : LabelledActionMap B U)
    {j : W ⟶ U} (H : N.pr ≫ i = j ≫ M.pr) (hj : SquareLabelsAgree j N.label M.label)
    (cell : N.act ≫ i ≅ j ≫ M.act)
    (h : ∀ V z, CellComponentsAt α e N.act N.pr cell V z (N.label V z)) (V : Scheme.{u})
    (z : W.obj ⟨op V⟩) :
    EquivarianceCellIdentityAt α e (eqToIso H) N.translation M.translation cell V z :=
  (cellComponentsAt_iff α e vertical H N.translation M.translation cell V z (N.label V z)
    (N.isLabelArrow V z) (M.label V _) (M.isLabelArrow V _) (hj V z)).mp (h V z)

/-- Let `p` and `q` compare two squares over `i` of labelled action maps, let `q` keep the labels of the
target and let the automorphisms of the points of the source agree along `p`. Then the action maps of
the target are compared along `q` by a cell which carries the fixing cell of the first square to that of
the second one. -/
theorem exists_comparisonCell_of_labels {T : Grp (Over S)}
    {BY : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (α : BY ⟶ B)
    {i : sliceExtension ((J T).toPseudofunctor.comp BY) ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY)).obj z).base)
        (e.hom.app z))
    {W₁ W₂ U₁ U₂ : SchPseudofunctor.{u}} (N₁ : LabelledActionMap BY W₁)
    (N₂ : LabelledActionMap BY W₂) (M₁ : LabelledActionMap B U₁) (M₂ : LabelledActionMap B U₂)
    {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂} (H₁ : N₁.pr ≫ i = j₁ ≫ M₁.pr) (H₂ : N₂.pr ≫ i = j₂ ≫ M₂.pr)
    (hj₁ : SquareLabelsAgree j₁ N₁.label M₁.label) (hj₂ : SquareLabelsAgree j₂ N₂.label M₂.label)
    {p : W₁ ⟶ W₂} {q : U₁ ⟶ U₂} (hp : N₁.pr = p ≫ N₂.pr) (hq : M₁.pr = q ≫ M₂.pr)
    (hl : LabelsAgree q M₁.label M₂.label) (c₁ : N₁.pr ≅ N₁.act) (c₂ : N₂.pr ≅ N₂.act)
    (hφ : N₁.FixingArrowsAgree N₂ hp c₁ c₂) (cell₁ : N₁.act ≫ i ≅ j₁ ≫ M₁.act)
    (h₁ : ∀ V z, CellComponentsAt α e N₁.act N₁.pr cell₁ V z (N₁.label V z))
    (cell₂ : N₂.act ≫ i ≅ j₂ ≫ M₂.act)
    (h₂ : ∀ V z, CellComponentsAt α e N₂.act N₂.pr cell₂ V z (N₂.label V z))
    (c : p ≫ j₂ ≅ j₁ ≫ q) (hc : ProjectionCellsAgree H₁ H₂ hp hq c) :
    ∃ w : M₁.act ≅ q ≫ M₂.act, FixingCellsAgree hp c₁ c₂ cell₁ cell₂ c w :=
  (M₁.exists_cell M₂ hq hl).imp fun w hw =>
    fixingCell_eq_restrictCell α e H₁ H₂ N₁.translation N₂.translation M₁.translation M₂.translation
      c₁ c₂ cell₁ cell₂ (N₁.identity_of_components α e vertical M₁ H₁ hj₁ cell₁ h₁)
      (N₂.identity_of_components α e vertical M₂ H₂ hj₂ cell₂ h₂) p hp hφ q hq w hw c hc

/-- There is a comparison of the action map `act` with the projection `pr` which is at every point the
arrow with the given label. -/
abbrev IsLabelledBy {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {W : SchPseudofunctor.{u}} (act pr : W ⟶ sliceExtension ((J T).toPseudofunctor.comp B))
    (l : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal pr V z).base)) : Prop :=
  ∃ t : totalAfter (labelledTotalInclusion B (J T)) act ≅
      totalAfter (labelledTotalInclusion B (J T)) pr,
    ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), IsLabelArrowAt t V z (l V z)

/-- Let `T` act trivially on the source of `α`. Let `p` and `q` compare two squares over `i` of action
maps with labels, and keep the labels. Then the action maps of the target are compared along `q` by a
cell which carries the fixing cell of the first square to that of the second one. -/
theorem exists_comparisonCell_of_isLabelledBy {T : Grp (Over S)}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {BY : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hB : BY = Trv[T,K]) (α : BY ⟶ B)
    {i : sliceExtension ((J T).toPseudofunctor.comp BY) ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY)).obj z).base)
        (e.hom.app z))
    {W₁ W₂ U₁ U₂ : SchPseudofunctor.{u}}
    {b₁ g₁ : W₁ ⟶ sliceExtension ((J T).toPseudofunctor.comp BY)}
    {b₂ g₂ : W₂ ⟶ sliceExtension ((J T).toPseudofunctor.comp BY)}
    {a₁ f₁ : U₁ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {a₂ f₂ : U₂ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    (k₁ : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal g₁ V z).base))
    (k₂ : ∀ (V : Scheme.{u}) (z : W₂.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal g₂ V z).base))
    (l₁ : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal f₁ V z).base))
    (l₂ : ∀ (V : Scheme.{u}) (z : U₂.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal f₂ V z).base))
    (hb₁ : IsLabelledBy b₁ g₁ k₁) (hb₂ : IsLabelledBy b₂ g₂ k₂) (ha₁ : IsLabelledBy a₁ f₁ l₁)
    (ha₂ : IsLabelledBy a₂ f₂ l₂) {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂} (H₁ : g₁ ≫ i = j₁ ≫ f₁)
    (H₂ : g₂ ≫ i = j₂ ≫ f₂) (hj₁ : SquareLabelsAgree j₁ k₁ l₁) (hj₂ : SquareLabelsAgree j₂ k₂ l₂)
    {p : W₁ ⟶ W₂} {q : U₁ ⟶ U₂} (hp : g₁ = p ≫ g₂) (hq : f₁ = q ≫ f₂) (hk : LabelsAgree p k₁ k₂)
    (hl : LabelsAgree q l₁ l₂) (c₁ : g₁ ≅ b₁) (hc₁ : IsUnitCell c₁) (c₂ : g₂ ≅ b₂)
    (hc₂ : IsUnitCell c₂) (cell₁ : b₁ ≫ i ≅ j₁ ≫ a₁)
    (h₁ : ∀ V z, CellComponentsAt α e b₁ g₁ cell₁ V z (k₁ V z)) (cell₂ : b₂ ≫ i ≅ j₂ ≫ a₂)
    (h₂ : ∀ V z, CellComponentsAt α e b₂ g₂ cell₂ V z (k₂ V z)) (c : p ≫ j₂ ≅ j₁ ≫ q)
    (hc : ProjectionCellsAgree H₁ H₂ hp hq c) :
    ∃ w : a₁ ≅ q ≫ a₂, FixingCellsAgree hp c₁ c₂ cell₁ cell₂ c w := by
  obtain ⟨s₁, hs₁⟩ := hb₁
  obtain ⟨s₂, hs₂⟩ := hb₂
  obtain ⟨t₁, ht₁⟩ := ha₁
  obtain ⟨t₂, ht₂⟩ := ha₂
  let N₁ : LabelledActionMap BY W₁ := ⟨b₁, g₁, s₁, k₁, hs₁⟩
  let N₂ : LabelledActionMap BY W₂ := ⟨b₂, g₂, s₂, k₂, hs₂⟩
  exact exists_comparisonCell_of_labels α e vertical N₁ N₂ ⟨a₁, f₁, t₁, l₁, ht₁⟩
    ⟨a₂, f₂, t₂, l₂, ht₂⟩ H₁ H₂ hj₁ hj₂ hp hq hl c₁ c₂
    (N₁.fixingArrowsAgree_of_isUnitCell hB N₂ hp hk c₁ hc₁ c₂ hc₂) cell₁ h₁ cell₂ h₂ c hc

end HodgeAtoms
