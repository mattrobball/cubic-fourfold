module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Unlifting strong transformations: lifts, and restriction along a lifted map -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

/-- Unlifting the universe lift of a strong transformation gives the transformation back. -/
theorem nonempty_unliftStrongTrans_liftStrongTrans_iso {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G) :
    Nonempty (unliftStrongTrans.{w} (liftStrongTrans.{w} η) ≅ η) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} g => ?_)))
    (fun {a b} f => ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply Cat.Hom₂.ext
    ext x
    have h : ((unliftStrongTrans.{w} (liftStrongTrans.{w} η)).naturality f).hom.toNatTrans.app x =
        (η.naturality f).hom.toNatTrans.app x := by
      change 𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    refine (Category.id_comp _).trans ?_
    refine (Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) h.symm ?_)
    exact ((G.map f).toFunctor.map_id _).symm

/-- Conjugating a commuting square by two pairs of isomorphisms. -/
private theorem conjugate_square {C D : Type*} [Category* C] [Category* D] (R : C ⥤ D)
    {ib i'b jb j'b : D} {ia i'a ja j'a : C} (E : jb ≅ ib) (E' : j'b ≅ i'b) (Ea : ja ≅ ia)
    (E'a : j'a ≅ i'a) (μ : jb ⟶ R.obj ja) (μ' : j'b ⟶ R.obj j'a) (ν : ib ⟶ R.obj ia)
    (ν' : i'b ⟶ R.obj i'a) (mb : ib ⟶ i'b) (ma : ia ⟶ i'a)
    (he : E.hom ≫ ν = μ ≫ R.map Ea.hom) (he' : E'.hom ≫ ν' = μ' ≫ R.map E'a.hom)
    (hm : mb ≫ ν' = ν ≫ R.map ma) :
    (E.hom ≫ mb ≫ E'.inv) ≫ μ' = μ ≫ R.map (Ea.hom ≫ ma ≫ E'a.inv) := by
  have hc : R.map E'a.hom ≫ R.map E'a.inv = 𝟙 _ := by
    rw [← R.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hμ' : μ' = E'.hom ≫ ν' ≫ R.map E'a.inv := by
    rw [← Category.assoc, he', Category.assoc, hc, Category.comp_id]
  rw [hμ', R.map_comp, R.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hm, reassoc_of% he]

/-- Two maps that agree, objectwise and naturally, with the universe lifts of isomorphic
strong transformations are isomorphic. -/
theorem nonempty_iso_of_iso_liftStrongTrans {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (P : B ⥤ᵖ B')
    {F : B ⥤ᵖ Cat.{v, u}} {H : B' ⥤ᵖ Cat.{v, u}} {i i' : F ⟶ P.comp H} (α : i ≅ i')
    (j j' : F.comp catULift.{w} ⟶ P.comp (H.comp catULift.{w}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{w} i).app T)
    (he : ∀ {a b : B} (f : a ⟶ b),
      (F.comp catULift.{w}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{w} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷ (P.comp (H.comp catULift.{w})).map f)
    (e' : ∀ T, j'.app T ≅ (liftStrongTrans.{w} i').app T)
    (he' : ∀ {a b : B} (f : a ⟶ b),
      (F.comp catULift.{w}).map f ◁ (e' b).hom ≫ ((liftStrongTrans.{w} i').naturality f).hom =
        (j'.naturality f).hom ≫ (e' a).hom ▷ (P.comp (H.comp catULift.{w})).map f) :
    Nonempty (j ≅ j') := by
  let m (T : B) : (liftStrongTrans.{w} i).app T ≅ (liftStrongTrans.{w} i').app T :=
    catULift.{w}.map₂Iso
      (Iso.mk (α.hom.as.app T) (α.inv.as.app T)
        (congrArg (fun k => k.as.app T) α.hom_inv_id)
        (congrArg (fun k => k.as.app T) α.inv_hom_id))
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun T => e T ≪≫ m T ≪≫ (e' T).symm)
    (fun {S T} f => ?_)⟩
  apply Cat.Hom₂.ext
  ext x
  have hl : ∀ k : F ⟶ P.comp H, ((liftStrongTrans.{w} k).naturality f).hom.toNatTrans.app x =
      ULift.up ((k.naturality f).hom.toNatTrans.app x) := fun k => by
    apply ULift.ext
    change 𝟙 _ ≫ (k.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have h1 := congrArg (fun k => k.toNatTrans.app x) (he f)
  have h2 := congrArg (fun k => k.toNatTrans.app x) (he' f)
  have h3 : (m T).hom.toNatTrans.app (((F.comp catULift.{w}).map f).toFunctor.obj x) ≫
      ((liftStrongTrans.{w} i').naturality f).hom.toNatTrans.app x =
      ((liftStrongTrans.{w} i).naturality f).hom.toNatTrans.app x ≫
        ((H.comp catULift.{w}).map (P.map f)).toFunctor.map ((m S).hom.toNatTrans.app x) := by
    rw [hl, hl]
    apply ULift.ext
    exact congrArg (fun k => k.toNatTrans.app x) (α.hom.as.naturality f)
  exact conjugate_square (((H.comp catULift.{w}).map (P.map f)).toFunctor)
    ((Cat.Hom.toNatIso (e T)).app (((F.comp catULift.{w}).map f).toFunctor.obj x))
    ((Cat.Hom.toNatIso (e' T)).app (((F.comp catULift.{w}).map f).toFunctor.obj x))
    ((Cat.Hom.toNatIso (e S)).app x) ((Cat.Hom.toNatIso (e' S)).app x)
    _ _ _ _ _ _ h1 h2 h3

/-- The diagram chase behind `nonempty_whiskerLeft_unliftStrongTrans_iso`: conjugating a
natural family by isomorphisms keeps it natural. -/
private theorem conjugate_naturality {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] (A B : C ⥤ D) (A' B' : C' ⥤ D') (R : C' ⥤ C) (R' : D' ⥤ D)
    (α : R ⋙ A ≅ A' ⋙ R') (β : R ⋙ B ≅ B' ⋙ R') {jb ib : C} {ja ia : C'}
    (E1 : jb ≅ ib) (E2 : ja ≅ ia) (μ : jb ⟶ R.obj ja) (ν : ib ⟶ R.obj ia)
    (he : E1.hom ≫ ν = μ ≫ R.map E2.hom) (ε1 : A.obj jb ⟶ B.obj jb) (ε2 : A'.obj ja ⟶ B'.obj ja)
    (hε : ε1 ≫ B.map μ ≫ β.hom.app ja = A.map μ ≫ α.hom.app ja ≫ R'.map ε2) :
    (A.map E1.inv ≫ ε1 ≫ B.map E1.hom) ≫ B.map ν ≫ β.hom.app ia =
      A.map ν ≫ α.hom.app ia ≫ R'.map (A'.map E2.inv ≫ ε2 ≫ B'.map E2.hom) := by
  have hν : ν = E1.inv ≫ μ ≫ R.map E2.hom := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hβ : B.map (R.map E2.hom) ≫ β.hom.app ia = β.hom.app ja ≫ R'.map (B'.map E2.hom) :=
    β.hom.naturality E2.hom
  have hα : A.map (R.map E2.hom) ≫ α.hom.app ia = α.hom.app ja ≫ R'.map (A'.map E2.hom) :=
    α.hom.naturality E2.hom
  have hc : R'.map (A'.map E2.hom) ≫ R'.map (A'.map E2.inv) = 𝟙 _ := by
    rw [← R'.map_comp, ← A'.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have L : (A.map E1.inv ≫ ε1 ≫ B.map E1.hom) ≫ B.map ν ≫ β.hom.app ia =
      A.map E1.inv ≫ A.map μ ≫ α.hom.app ja ≫ R'.map ε2 ≫ R'.map (B'.map E2.hom) := by
    have h1 : B.map E1.hom ≫ B.map ν = B.map μ ≫ B.map (R.map E2.hom) := by
      rw [← B.map_comp, he, B.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h1, hβ, reassoc_of% hε]
  have Rr : A.map ν ≫ α.hom.app ia ≫ R'.map (A'.map E2.inv ≫ ε2 ≫ B'.map E2.hom) =
      A.map E1.inv ≫ A.map μ ≫ α.hom.app ja ≫ R'.map ε2 ≫ R'.map (B'.map E2.hom) := by
    rw [hν]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hα, reassoc_of% hc]
  exact L.trans Rr.symm

/-- Let `j` agree, objectwise and naturally, with the universe lift of `i`. If two maps of lifts
become isomorphic after restriction along `j`, their unlifts become isomorphic after
restriction along `i`. -/
theorem nonempty_whiskerLeft_unliftStrongTrans_iso {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (P : B ⥤ᵖ B')
    {F : B ⥤ᵖ Cat.{v, u}} {H Z : B' ⥤ᵖ Cat.{v, u}} (i : F ⟶ P.comp H)
    (j : F.comp catULift.{w} ⟶ P.comp (H.comp catULift.{w}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{w} i).app T)
    (he : ∀ {a b : B} (f : a ⟶ b),
      (F.comp catULift.{w}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{w} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷ (P.comp (H.comp catULift.{w})).map f)
    (a b : H.comp catULift.{w} ⟶ Z.comp catULift.{w})
    (h : Nonempty (j ≫ P.whiskerLeft a ≅ j ≫ P.whiskerLeft b)) :
    Nonempty (i ≫ P.whiskerLeft (unliftStrongTrans a) ≅
      i ≫ P.whiskerLeft (unliftStrongTrans b)) := by
  obtain ⟨ε⟩ := h
  let I (T : B) : (liftStrongTrans.{w} i).app T ≫ a.app (P.obj T) ≅
      (liftStrongTrans.{w} i).app T ≫ b.app (P.obj T) :=
    Bicategory.whiskerRightIso (e T).symm (a.app (P.obj T)) ≪≫
      (Iso.mk (ε.hom.as.app T) (ε.inv.as.app T)
        (congrArg (fun m => m.as.app T) ε.hom_inv_id)
        (congrArg (fun m => m.as.app T) ε.inv_hom_id)) ≪≫
      Bicategory.whiskerRightIso (e T) (b.app (P.obj T))
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk
      (let up : F.obj T ⥤ ULiftHom.{w} (F.obj T) := ULiftHom.up
       let down : ULiftHom.{w} (Z.obj (P.obj T)) ⥤ Z.obj (P.obj T) := ULiftHom.down
       let IT : (show ULiftHom.{w} (F.obj T) ⥤ ULiftHom.{w} (Z.obj (P.obj T)) from
           ((liftStrongTrans.{w} i).app T ≫ a.app (P.obj T)).toFunctor) ≅
           (show ULiftHom.{w} (F.obj T) ⥤ ULiftHom.{w} (Z.obj (P.obj T)) from
           ((liftStrongTrans.{w} i).app T ≫ b.app (P.obj T)).toFunctor) := Cat.Hom.toNatIso (I T)
       Functor.isoWhiskerRight (Functor.isoWhiskerLeft up IT) down))
    (fun {S T} f => ?_)⟩
  apply Cat.Hom₂.ext
  ext x
  have hl : ((liftStrongTrans.{w} i).naturality f).hom.toNatTrans.app x =
      ULift.up ((i.naturality f).hom.toNatTrans.app x) := by
    apply ULift.ext
    change 𝟙 _ ≫ (i.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have h1 := congrArg (fun m => m.toNatTrans.app x) (he f)
  have h2 : (ε.hom.as.app T).toNatTrans.app (((F.comp catULift.{w}).map f).toFunctor.obj x) ≫
      ((j ≫ P.whiskerLeft b).naturality f).hom.toNatTrans.app x =
    ((j ≫ P.whiskerLeft a).naturality f).hom.toNatTrans.app x ≫
      ((Z.comp catULift.{w}).map (P.map f)).toFunctor.map ((ε.hom.as.app S).toNatTrans.app x) :=
    congrArg (fun m => m.toNatTrans.app x) (ε.hom.as.naturality f)
  have h3 := (congrArg (_ ≫ ·) (Pseudofunctor.StrongTrans.comp_naturality_hom_app j
    (P.whiskerLeft b) f x)).symm.trans (h2.trans (congrArg (· ≫ _)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app j (P.whiskerLeft a) f x)))
  have key := conjugate_naturality
    (a.app (P.obj T)).toFunctor (b.app (P.obj T)).toFunctor
    (a.app (P.obj S)).toFunctor (b.app (P.obj S)).toFunctor
    ((H.comp catULift.{w}).map (P.map f)).toFunctor
    ((Z.comp catULift.{w}).map (P.map f)).toFunctor
    (Cat.Hom.toNatIso (a.naturality (P.map f))) (Cat.Hom.toNatIso (b.naturality (P.map f)))
    ((Cat.Hom.toNatIso (e T)).app (((F.comp catULift.{w}).map f).toFunctor.obj x))
    ((Cat.Hom.toNatIso (e S)).app x)
    ((j.naturality f).hom.toNatTrans.app x)
    (((liftStrongTrans.{w} i).naturality f).hom.toNatTrans.app x) h1
    ((ε.hom.as.app T).toNatTrans.app (((F.comp catULift.{w}).map f).toFunctor.obj x))
    ((ε.hom.as.app S).toNatTrans.app x) (h3.trans (Category.assoc _ _ _))
  rw [hl] at key
  have k := congrArg ULift.down key
  change ULift.down ((I T).hom.toNatTrans.app ((F.map f).toFunctor.obj x)) ≫
      ((i ≫ P.whiskerLeft (unliftStrongTrans b)).naturality f).hom.toNatTrans.app x =
    ((i ≫ P.whiskerLeft (unliftStrongTrans a)).naturality f).hom.toNatTrans.app x ≫
      (Z.map (P.map f)).toFunctor.map (ULift.down ((I S).hom.toNatTrans.app x))
  refine (congrArg (_ ≫ ·) (Pseudofunctor.StrongTrans.comp_naturality_hom_app i
    (P.whiskerLeft (unliftStrongTrans b)) f x)).trans (Eq.trans ?_ (congrArg (· ≫ _)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app i
        (P.whiskerLeft (unliftStrongTrans a)) f x)).symm)
  exact k.trans (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
