module

public import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.common_stage_agree
public import Mathlib.Logic.Small.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The objectwise filtered bicolimit category at one object of the site

Let `D` be a filtered diagram of stacks in groupoids on a site `(C, J)`, indexed by `I`. At an
object `U` of `C`, the category `CommonStage.Obj J D U` has objects the pairs `(i, x)` with `x`
an object of `Dᵢ(U)`, and morphisms the classes of common-stage representatives under agreement
at a later stage, shrunk to the universe of the morphisms of `I` (`CommonStage.SmallHoms`, which
holds when `I` has a small cofinal category, `CommonStage.smallHoms_of_cofinal`). Composition is
composition at a common later stage. Every morphism is the class of a representative
(`homMk_surjective`), two representatives have the same class exactly when they agree
(`homMk_eq_iff`), and composites are computed at any common later stage (`homMk_comp_compAt`).
The category is a groupoid.
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms.CommonStage

open ObjectwiseBicolimitHomRep

variable {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
variable (J : GrothendieckTopology C)
variable (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn.{u, v, w, z} (C := C) J)

/-- An object of the objectwise filtered bicolimit at `U`: a stage `i` and an object of
`Dᵢ(U)`. -/
structure Obj (U : C) where
  /-- The stage. -/
  stage : I
  /-- The object at that stage. -/
  pt : (D.obj ⟨stage⟩).val.obj ⟨op U⟩

variable [IsFiltered I]

/-- Agreement of common-stage representatives as a setoid. -/
instance repSetoid {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} :
    Setoid (ObjectwiseBicolimitHomRep J D U i j x y) where
  r := ObjectwiseBicolimitHomRep.Agree
  iseqv := ⟨agree_refl, agree_symm, agree_trans⟩

/-- Classes of common-stage representatives between two objects. -/
abbrev HomQuot {U : C} (a b : Obj J D U) : Type (max z w) :=
  Quotient (repSetoid J D (U := U) (i := a.stage) (j := b.stage) (x := a.pt) (y := b.pt))

/-- The classes of representatives between any two objects form a `w`-small type. -/
class SmallHoms : Prop where
  small : ∀ (U : C) (a b : Obj J D U), Small.{w} (HomQuot J D a b)

/-- Under `SmallHoms`, each set of classes of representatives is `w`-small. -/
instance small_homQuot [SmallHoms J D] {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} :
    Small.{w} (Quotient (repSetoid J D (U := U) (i := i) (j := j) (x := x) (y := y))) :=
  SmallHoms.small U ⟨i, x⟩ ⟨j, y⟩

/-- Composition of classes, at the chosen common later stage. -/
noncomputable def compQ {U : C} {a b c : Obj J D U} :
    HomQuot J D a b → HomQuot J D b c → HomQuot J D a c :=
  Quotient.lift₂ (fun r s => ⟦compRep r s⟧) (fun r s r' s' (hr : Agree r r') (hs : Agree s s') =>
    Quotient.sound (by
    rw [compRep_eq, compRep_eq]
    exact compAt_agree hr hs _ _ _ _ _ _ _ _))

/-- The identity class. -/
def idQ {U : C} (a : Obj J D U) : HomQuot J D a a :=
  ⟦ofHom a.stage (𝟙 a.pt)⟧

/-- Composition of classes is computed on representatives at the chosen stage. -/
theorem compQ_mk {U : C} {a b c : Obj J D U}
    (r : ObjectwiseBicolimitHomRep J D U a.stage b.stage a.pt b.pt)
    (s : ObjectwiseBicolimitHomRep J D U b.stage c.stage b.pt c.pt) :
    compQ J D (⟦r⟧ : HomQuot J D a b) (⟦s⟧ : HomQuot J D b c) = ⟦compRep r s⟧ := by rfl

/-- The identity class is a left unit for composition of classes. -/
theorem idQ_compQ {U : C} {a b : Obj J D U} (φ : HomQuot J D a b) :
    compQ J D (idQ J D a) φ = φ := by
  induction φ using Quotient.inductionOn with
  | h r => exact Quotient.sound (ofHom_id_compRep r)

/-- The identity class is a right unit for composition of classes. -/
theorem compQ_idQ {U : C} {a b : Obj J D U} (φ : HomQuot J D a b) :
    compQ J D φ (idQ J D b) = φ := by
  induction φ using Quotient.inductionOn with
  | h r => exact Quotient.sound (compRep_ofHom_id r)

/-- Composition of classes is associative. -/
theorem compQ_assoc {U : C} {a b c d : Obj J D U} (φ : HomQuot J D a b)
    (ψ : HomQuot J D b c) (χ : HomQuot J D c d) :
    compQ J D (compQ J D φ ψ) χ = compQ J D φ (compQ J D ψ χ) := by
  induction φ using Quotient.inductionOn with
  | h r =>
    induction ψ using Quotient.inductionOn with
    | h s =>
      induction χ using Quotient.inductionOn with
      | h t => exact Quotient.sound (compRep_assoc r s t)

/-- The objectwise filtered bicolimit category at `U`. -/
noncomputable instance category [SmallHoms J D] (U : C) : Category.{w} (Obj J D U) where
  Hom a b := Shrink.{w} (HomQuot J D a b)
  id a := equivShrink.{w} _ (idQ J D a)
  comp f g := equivShrink.{w} _
    (compQ J D ((equivShrink.{w} _).symm f) ((equivShrink.{w} _).symm g))
  id_comp f := by simp only [Equiv.symm_apply_apply, idQ_compQ, Equiv.apply_symm_apply]
  comp_id f := by simp only [Equiv.symm_apply_apply, compQ_idQ, Equiv.apply_symm_apply]
  assoc f g h := by simp only [Equiv.symm_apply_apply, compQ_assoc]

variable [SmallHoms J D]

/-- Composition in the objectwise filtered bicolimit category is composition of classes. -/
theorem comp_def {U : C} {a b c : Obj J D U} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = equivShrink.{w} _
      (compQ J D ((equivShrink.{w} (HomQuot J D a b)).symm f)
        ((equivShrink.{w} (HomQuot J D b c)).symm g)) := by
  rfl

/-- The morphism of the objectwise filtered bicolimit represented by `r`. -/
noncomputable def homMk {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (⟨i, x⟩ : Obj J D U) ⟶ ⟨j, y⟩ :=
  equivShrink.{w} (HomQuot J D (⟨i, x⟩ : Obj J D U) ⟨j, y⟩) ⟦r⟧

/-- The morphism represented by `r` is the copy of its class. -/
theorem homMk_def {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    homMk J D r = equivShrink.{w} (HomQuot J D (⟨i, x⟩ : Obj J D U) ⟨j, y⟩) ⟦r⟧ := by
  rfl

/-- Two representatives give the same morphism exactly when they agree. -/
theorem homMk_eq_iff {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r s : ObjectwiseBicolimitHomRep J D U i j x y) :
    homMk J D r = homMk J D s ↔ r.Agree s := by
  unfold homMk
  rw [(equivShrink _).injective.eq_iff]
  exact Quotient.eq

/-- Every morphism is the class of a representative. -/
theorem homMk_surjective {U : C} {a b : Obj J D U} (φ : a ⟶ b) :
    ∃ r : ObjectwiseBicolimitHomRep J D U a.stage b.stage a.pt b.pt, homMk J D r = φ := by
  obtain ⟨r, hr⟩ := Quotient.exists_rep ((equivShrink.{w} (HomQuot J D a b)).symm φ)
  refine ⟨r, ?_⟩
  change equivShrink.{w} (HomQuot J D a b) ⟦r⟧ = φ
  rw [hr, Equiv.apply_symm_apply]

/-- The identity of `(i, x)` is the class of the identity of `x` at stage `i`. -/
theorem id_eq {U : C} (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    𝟙 (⟨i, x⟩ : Obj J D U) = homMk J D (ofHom i (𝟙 x)) := by rfl

/-- The composite of two classes is the class of their composite at the chosen stage. -/
theorem homMk_comp {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z') :
    homMk J D r ≫ homMk J D s = homMk J D (compRep r s) := by
  rw [comp_def]
  unfold homMk
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact congrArg _ (compQ_mk J D (a := ⟨i, x⟩) (b := ⟨j, y⟩) (c := ⟨l, z'⟩) r s)

/-- The composite of two classes is the class of their composite at any common later stage. -/
theorem homMk_comp_compAt {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    homMk J D r ≫ homMk J D s = homMk J D (compAt r s m p q h) := by
  rw [homMk_comp, homMk_eq_iff, compRep_eq]
  exact compAt_agree (agree_refl r) (agree_refl s) _ _ _ _ m p q h

/-- The objectwise filtered bicolimit category is a groupoid. -/
theorem isGroupoid (U : C) : IsGroupoid (Obj J D U) where
  all_isIso {a b} φ := by
    obtain ⟨r, rfl⟩ := homMk_surjective J D φ
    obtain ⟨s, hs₁, hs₂⟩ := exists_inverse r
    exact ⟨homMk J D s,
      by rw [homMk_comp]; exact ((homMk_eq_iff J D _ _).2 hs₁).trans (id_eq J D a.stage a.pt).symm,
      by rw [homMk_comp]; exact ((homMk_eq_iff J D _ _).2 hs₂).trans (id_eq J D b.stage b.pt).symm⟩

omit [SmallHoms J D] in
/-- If `I` has a `w`-small category `K` with a functor `E` whose structured arrows from every
object of `I` form a filtered category, the classes of representatives are `w`-small: every
representative agrees with one whose stage is in the image of `E`. -/
theorem smallHoms_of_cofinal {K : Type w} [Category.{w} K] (E : K ⥤ I)
    (hE : ∀ i, IsFiltered (StructuredArrow i E)) :
    SmallHoms J D ∧ ∀ (U : C) (i j : I)
      (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
      (r : ObjectwiseBicolimitHomRep J D U i j x y),
      ∃ (k : K) (fi : i ⟶ E.obj k) (fj : j ⟶ E.obj k),
        ∃ mor : ((D.map ⟨fi⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
            ((D.map ⟨fj⟩).hom.app ⟨op U⟩).toFunctor.obj y,
          r.Agree ⟨E.obj k, fi, fj, mor⟩ := by
  have hagree : ∀ (U : C) (i j : I)
      (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
      (r : ObjectwiseBicolimitHomRep J D U i j x y),
      ∃ (k : K) (fi : i ⟶ E.obj k) (fj : j ⟶ E.obj k),
        ∃ mor : ((D.map ⟨fi⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
            ((D.map ⟨fj⟩).hom.app ⟨op U⟩).toFunctor.obj y,
          r.Agree ⟨E.obj k, fi, fj, mor⟩ := by
    intro U i j x y r
    haveI := hE r.k
    obtain ⟨A⟩ : Nonempty (StructuredArrow r.k E) := IsFiltered.nonempty
    refine ⟨A.right, r.fi ≫ A.hom, r.fj ≫ A.hom, past r.fi r.fj A.hom r.mor, ?_⟩
    have h := agree_pastRep r A.hom
    rw [pastRep_eq] at h
    exact h
  refine ⟨⟨fun U a b => ?_⟩, hagree⟩
  let g : (Σ (k : K) (fi : a.stage ⟶ E.obj k) (fj : b.stage ⟶ E.obj k),
      ((D.map ⟨fi⟩).hom.app ⟨op U⟩).toFunctor.obj a.pt ⟶
        ((D.map ⟨fj⟩).hom.app ⟨op U⟩).toFunctor.obj b.pt) → HomQuot J D a b :=
    fun t => ⟦⟨E.obj t.1, t.2.1, t.2.2.1, t.2.2.2⟩⟧
  have hg : Function.Surjective g := by
    intro c
    induction c using Quotient.inductionOn with
    | h r =>
      obtain ⟨k, fi, fj, mor, hagr⟩ := hagree U a.stage b.stage a.pt b.pt r
      exact ⟨⟨k, fi, fj, mor⟩, Quotient.sound (agree_symm hagr)⟩
  exact small_of_surjective hg

end HodgeAtoms.CommonStage
