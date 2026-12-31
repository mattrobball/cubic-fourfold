module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.translate_laws
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells

/-!
# The laws of a strict action at the points of a map of action groupoids

Let `act` and `pr` be maps from `W` to the slice extension of a stack with a strict group action,
such that `act` is the strict translate of `pr` by a group point `gp`. The labelled arrows from the
strict translates satisfy the unit and the multiplication law along maps into `W` whose group
points satisfy them.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "J" G:max => (yonedaGrp.obj G).singleObjSection.toFunctor
local notation "F[" G "," B "]" => (J G).toPseudofunctor.comp B

variable {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
        MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (s : StrictSliceGroupAction G F[G,B])
    (τ : ∀ (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
      (labelledTotalInclusion B (J G)).obj (s.totalObj x g) ⟶
        (labelledTotalInclusion B (J G)).obj x)

/-- Along a map whose group points are trivial, the cell of the unit law is the translation. -/
theorem strictTranslate_unitCell
    {W Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {act pr : W ⟶ sliceExtension F[G,B]}
    (t : totalAfter (labelledTotalInclusion B (J G)) act ≅ totalAfter (labelledTotalInclusion B (J G)) pr)
    (gp : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (yonedaGrp.obj G).obj (op (pointTotal pr V z).base))
    (hact : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
      pointTotal act V z = s.totalObj (pointTotal pr V z) (gp V z))
    (ht : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
      IsStrictTranslate s τ (pointTotal pr V z) (gp V z) (a := pointTotal act V z)
        (t.hom.app ⟨V, z⟩))
    (h1 : ∀ (x : (F[G,B]).CoGrothendieck) (h : s.totalObj x 1 = x),
      τ x 1 = (labelledTotalInclusion B (J G)).map (eqToHom h))
    {uX : Q ⟶ W} {q : Q ⟶ sliceExtension F[G,B]} (hp : uX ≫ pr = q) (ha : uX ≫ act = q)
    (hg : ∀ (V : Scheme.{u}) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β : b ⟶ (pointTotal pr V ((uX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β →
      (yonedaGrp.obj G).map β.op (gp V ((uX.app ⟨op V⟩).toFunctor.obj x)) = 1)
    (V : Scheme.{u}) (x : Q.obj ⟨op V⟩) :
    cellTotal (labelledTotalInclusion B (J G)) (eqToIso ha) V x =
      t.hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal (labelledTotalInclusion B (J G)) (eqToIso hp) V x := by
  have hg' : gp V ((uX.app ⟨op V⟩).toFunctor.obj x) = 1 := by
    have h := hg V x _ (𝟙 _) (over_vertical_id (pointTotal_base_left pr V _))
    rw [op_id, CategoryTheory.Functor.map_id] at h
    exact h
  refine (cellTotal_eqToIso_apply (labelledTotalInclusion B (J G)) ha V x).trans ?_
  refine Eq.trans ?_ (congrArg (fun k => _ ≫ k) (cellTotal_eqToIso_apply (labelledTotalInclusion B (J G)) hp V x)).symm
  exact strictTranslate_one s τ h1 _ (ht V _) hg' (hact V _) _ _

/-- Along three maps whose group points multiply, the cell of the multiplication law is compatible
with the translations. -/
theorem strictTranslate_mulCell
    {W Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {act pr : W ⟶ sliceExtension F[G,B]}
    (t : totalAfter (labelledTotalInclusion B (J G)) act ≅ totalAfter (labelledTotalInclusion B (J G)) pr)
    (gp : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (yonedaGrp.obj G).obj (op (pointTotal pr V z).base))
    (hact : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
      pointTotal act V z = s.totalObj (pointTotal pr V z) (gp V z))
    (ht : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
      IsStrictTranslate s τ (pointTotal pr V z) (gp V z) (a := pointTotal act V z)
        (t.hom.app ⟨V, z⟩))
    (hm : ∀ (x : (F[G,B]).CoGrothendieck) (g k : (yonedaGrp.obj G).obj (op x.base))
      (h : s.totalObj (s.totalObj x k) g = s.totalObj x (g * k)),
      τ (s.totalObj x k) g ≫ τ x k = (labelledTotalInclusion B (J G)).map (eqToHom h) ≫ τ x (g * k))
    {mX bX rX : Q ⟶ W} (h₁ : mX ≫ act = bX ≫ act) (h₂ : bX ≫ pr = rX ≫ act)
    (h₃ : mX ≫ pr = rX ≫ pr)
    (hg : ∀ (V : Scheme.{u}) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal pr V ((bX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal pr V ((rX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal pr V ((mX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj G).map β₃.op (gp V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj G).map β₁.op (gp V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj G).map β₂.op (gp V ((rX.app ⟨op V⟩).toFunctor.obj x)))
    (V : Scheme.{u}) (x : Q.obj ⟨op V⟩) :
    cellTotal (labelledTotalInclusion B (J G)) (eqToIso h₁) V x ≫ t.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
        cellTotal (labelledTotalInclusion B (J G)) (eqToIso h₂) V x ≫ t.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ =
      t.hom.app ⟨V, (mX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal (labelledTotalInclusion B (J G)) (eqToIso h₃) V x := by
  have hid : ∀ (a : Over S) (z : (yonedaGrp.obj G).obj (op a)),
      (yonedaGrp.obj G).map (𝟙 a).op z = z := fun a z => by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  have hl : ∀ {a b : Over S} (h : a = b), a.left = V → (Over.forget S).IsHomLift (𝟙 V) (eqToHom h) := by
    intro a b h ha
    subst h
    exact over_vertical_id ha
  refine (congrArg₂ (fun k l => k ≫ _ ≫ l ≫ _) (cellTotal_eqToIso_apply (labelledTotalInclusion B (J G)) h₁ V x)
    (cellTotal_eqToIso_apply (labelledTotalInclusion B (J G)) h₂ V x)).trans ?_
  refine Eq.trans ?_ (congrArg (fun k => _ ≫ k) (cellTotal_eqToIso_apply (labelledTotalInclusion B (J G)) h₃ V x)).symm
  refine strictTranslate_mul s τ hm _ _ _ (ht V _) (ht V _) (ht V _) (hact V _) (hact V _)
    (hact V _) _ _ _ fun k₁ k₂ => ?_
  have hb : (pointTotal pr V ((rX.app ⟨op V⟩).toFunctor.obj x)).base.left = V :=
    pointTotal_base_left pr V _
  have h := hg V x _ (eqToHom k₁) (𝟙 _) (eqToHom k₂) (hl k₁ hb) (over_vertical_id hb) (hl k₂ hb)
  exact h.trans (congrArg (fun b => (yonedaGrp.obj G).map (eqToHom k₁).op
    (gp V ((bX.app ⟨op V⟩).toFunctor.obj x)) * b) (hid _ _))

end HodgeAtoms
