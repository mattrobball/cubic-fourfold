module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Join two lists of lifts along the specified arrow on their common base.
Compatible arrows into the two lists induce an arrow into the joined list. -/
theorem relativeCechJoinFibre
    {A B C : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    {f : A ⥤ C} {t : B ⥤ C} {k k' : ℕ}
    (x : RelativeCechFibre f t (Fin k)) (y : RelativeCechFibre f t (Fin k')) (e : x.fst ≅ y.fst) :
    let L := RelativeCechFibre.reindex (f := f) (t := t) (Fin.castAdd (n := k) k')
    let R := RelativeCechFibre.reindex (f := f) (t := t) (Fin.natAdd (m := k') k)
    ∃ (z : RelativeCechFibre f t (Fin (k+k')))
      (l : L.obj z ≅ x) (r : R.obj z ≅ y),
      l.hom.fst ≫ e.hom = r.hom.fst ∧
      ∀ (v : RelativeCechFibre f t (Fin (k+k')))
        (a : L.obj v ⟶ x) (b : R.obj v ⟶ y),
        a.fst ≫ e.hom = b.fst → Nonempty (v ⟶ z) := by
  intro L R
  let D := Σ b : B, f.obj x.fst ≅ t.obj b
  let X : Fin k → D := fun i =>
    ⟨x.snd i, x.iso.hom i, x.iso.inv i, congrFun x.iso.hom_inv_id i, congrFun x.iso.inv_hom_id i⟩
  let Y : Fin k' → D := fun i =>
    ⟨y.snd i, f.mapIso e ≪≫
      ⟨y.iso.hom i, y.iso.inv i, congrFun y.iso.hom_inv_id i, congrFun y.iso.inv_hom_id i⟩⟩
  let Z : Fin (k+k') → D := Fin.addCases (motive := fun _ => D) X Y
  let z : RelativeCechFibre f t (Fin (k+k')) :=
    ⟨x.fst, fun i => (Z i).1, CategoryTheory.Pi.isoMk (fun i => (Z i).2)⟩
  have aux : ∀ d d' : D, d = d' →
      ∃ i : d.1 ≅ d'.1, d'.2.hom = d.2.hom ≫ t.map i.hom := by
    rintro d _ rfl
    exact ⟨Iso.refl _, by simp⟩
  choose il hl using fun i : Fin k => aux (Z (Fin.castAdd k' i)) (X i) (Fin.addCases_left i)
  choose ir hr using fun i : Fin k' => aux (Z (Fin.natAdd k i)) (Y i) (Fin.addCases_right i)
  let l : L.obj z ≅ x := CategoricalPullback.mkIso (Iso.refl _)
    (CategoryTheory.Pi.isoMk il) (by
      funext i
      change f.map (𝟙 x.fst) ≫ x.iso.hom i = (Z _).2.hom ≫ t.map (il i).hom
      erw [f.map_id, Category.id_comp]
      exact hl i)
  let r : R.obj z ≅ y := CategoricalPullback.mkIso e
    (CategoryTheory.Pi.isoMk ir) (by
      funext i
      exact hr i)
  refine ⟨z, l, r, Category.id_comp _, ?_⟩
  intro v a b h
  let a' := a ≫ l.inv
  let b' := b ≫ r.inv
  have hab : a'.fst = b'.fst := by
    change a.fst ≫ 𝟙 _ = b.fst ≫ e.inv
    erw [← h, Category.assoc, e.hom_inv_id]
    rfl
  have lift : ∀ i : Fin (k+k'), ∃ g : v.snd i ⟶ z.snd i,
      f.map a'.fst ≫ z.iso.hom i = v.iso.hom i ≫ t.map g := by
    refine Fin.addCases ?_ ?_
    · intro i
      exact ⟨a'.snd i, congrFun a'.w i⟩
    · intro i
      rw [hab]
      exact ⟨b'.snd i, congrFun b'.w i⟩
  choose g hg using lift
  exact ⟨⟨a'.fst, g, funext hg⟩⟩

/-- A modification commutes with the inverse restriction isomorphisms. -/
private theorem cechInvNaturality {P Q : SchPseudofunctor.{u}} {a b : P ⟶ Q}
    (e : a ≅ b) {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (g : W ⟶ W') (x : P.obj W) :
    (a.naturality g).inv.toNatTrans.app x ≫
      (e.hom.as.app W').toNatTrans.app ((P.map g).toFunctor.obj x) =
    (Q.map g).toFunctor.map ((e.hom.as.app W).toNatTrans.app x) ≫
      (b.naturality g).inv.toNatTrans.app x := by
  have h : (a.naturality g).inv ≫ (P.map g ◁ e.hom.as.app W') =
      (e.hom.as.app W ▷ Q.map g) ≫ (b.naturality g).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact e.hom.as.naturality g
  exact congrArg (fun m => m.toNatTrans.app x) h

/-- Two presheaf-indexed families of lists with isomorphic projections have a common
family in the chosen model for the joined index set, and it is the only family whose
two blocks map compatibly to the two given ones. -/
theorem relativeCechJoinSections
    {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (t : H ⟶ G)
    {k k' : ℕ} {P B : SchemePresheaf.{u}}
    (M : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin (k+k')) f t)
      (Pseudofunctor.ofPresheaf.{u+1} B))
    (a : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k) f t)
    (b : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k') f t)
    (e : a ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k) G) (relativeCechPowerHom (Fin k) t) ≅
        b ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k') G) (relativeCechPowerHom (Fin k') t)) :
    let L := relativeCechReindex.{_, _, u, u+1} (Fin.castAdd (n := k) k') f t
    let R := relativeCechReindex.{_, _, u, u+1} (Fin.natAdd (m := k') k) f t
    ∃ q : P ⟶ B,
      (∀ (W : Scheme.{u}ᵒᵖ) (x : P.obj W),
        ∃ (α : (L.app ⟨W⟩).toFunctor.obj ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨q.app W x⟩⟩) ⟶
            (a.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
          (β : (R.app ⟨W⟩).toFunctor.obj ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨q.app W x⟩⟩) ⟶
            (b.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩),
          α.fst ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ = β.fst) ∧
      ∀ (W : Scheme.{u}ᵒᵖ) (x : P.obj W) (y : B.obj W)
        (α : (L.app ⟨W⟩).toFunctor.obj ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩) ⟶
          (a.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
        (β : (R.app ⟨W⟩).toFunctor.obj ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩) ⟶
          (b.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩),
        α.fst ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ = β.fst → y = q.app W x := by
  intro L R
  let E := relativeCechLevel.{_, _, u, u+1} (Fin (k+k')) f t
  let p := TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
    (f ≫ relativeCechPowerDiagonal (Fin k) G) (relativeCechPowerHom (Fin k) t)
  let p' := TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
    (f ≫ relativeCechPowerDiagonal (Fin k') G) (relativeCechPowerHom (Fin k') t)
  let eps (W : Scheme.{u}ᵒᵖ) (x : P.obj W) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)).app ⟨⟨x⟩⟩
  have heps (W : Scheme.{u}ᵒᵖ) (x : P.obj W) :
      (eps W x).hom = (e.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ := by
    change (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩).hom.toNatTrans.app ⟨⟨x⟩⟩ = _
    rw [Pseudofunctor.StrongTrans.isoApp_hom]
  choose z l r he hlift using fun (W : Scheme.{u}ᵒᵖ) (x : P.obj W) =>
    relativeCechJoinFibre (f := (f.app ⟨W⟩).toFunctor) (t := (t.app ⟨W⟩).toFunctor)
      (k := k) (k' := k')
      ((a.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩) ((b.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩) (eps W x)
  have restr {W W' : Scheme.{u}ᵒᵖ} (g : W ⟶ W') (x : P.obj W) :
      Nonempty ((E.map g.toLoc).toFunctor.obj (z W x) ⟶ z W' (P.map g x)) := by
    let A := (a.naturality g.toLoc).inv.toNatTrans.app ⟨⟨x⟩⟩
    let B' := (b.naturality g.toLoc).inv.toNatTrans.app ⟨⟨x⟩⟩
    let T := (F.map g.toLoc).toFunctor
    have hn : A.fst ≫ (eps W' (P.map g x)).hom =
        T.map (eps W x).hom ≫ B'.fst := by
      have h := cechInvNaturality (a := a ≫ p) (b := b ≫ p') e g.toLoc ⟨⟨x⟩⟩
      erw [Pseudofunctor.StrongTrans.comp_naturality_inv_app a p g.toLoc ⟨⟨x⟩⟩,
        Pseudofunctor.StrongTrans.comp_naturality_inv_app b p' g.toLoc ⟨⟨x⟩⟩] at h
      have hp (v : (relativeCechLevel.{_, _, u, u+1} (Fin k) f t).obj ⟨W⟩) :
          (p.naturality g.toLoc).inv.toNatTrans.app v = 𝟙 (T.obj v.fst) := by
        rfl
      have hp' (v : (relativeCechLevel.{_, _, u, u+1} (Fin k') f t).obj ⟨W⟩) :
          (p'.naturality g.toLoc).inv.toNatTrans.app v = 𝟙 (T.obj v.fst) := by
        rfl
      erw [hp, hp', Category.id_comp, Category.id_comp] at h
      erw [← Pseudofunctor.StrongTrans.isoApp_hom e ⟨W'⟩,
        ← Pseudofunctor.StrongTrans.isoApp_hom e ⟨W⟩] at h
      exact h
    apply hlift W' (P.map g x) _
      (((relativeCechLevel.{_, _, u, u+1} (Fin k) f t).map g.toLoc).toFunctor.map (l W x).hom ≫ A)
      (((relativeCechLevel.{_, _, u, u+1} (Fin k') f t).map g.toLoc).toFunctor.map (r W x).hom ≫ B')
    change (T.map (l W x).hom.fst ≫ A.fst) ≫ (eps W' (P.map g x)).hom =
      T.map (r W x).hom.fst ≫ B'.fst
    erw [Category.assoc, hn, ← Category.assoc, ← T.map_comp, he W x]
    rfl
  let q : P ⟶ B :=
    { app := fun W => ↾fun x => Pseudofunctor.ofPresheaf.objEquiv W
        ((M.hom.app ⟨W⟩).toFunctor.obj (z W x))
      naturality := by
        intro W W' g
        ext x
        obtain ⟨φ⟩ := restr g x
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := B) (X := W')
          ((M.hom.app ⟨W'⟩).toFunctor.map φ) |>.symm.trans
            (Pseudofunctor.ofPresheaf.eq_of_hom (P := B) (X := W')
              ((M.hom.naturality g.toLoc).hom.toNatTrans.app (z W x))) }
  refine ⟨q, ?_, ?_⟩
  · intro W x
    let η := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp M.unit ⟨W⟩)).app (z W x)).inv
    refine ⟨(L.app ⟨W⟩).toFunctor.map η ≫ (l W x).hom,
      (R.app ⟨W⟩).toFunctor.map η ≫ (r W x).hom, ?_⟩
    change (η.fst ≫ (l W x).hom.fst) ≫ _ = η.fst ≫ (r W x).hom.fst
    rw [← heps]
    erw [Category.assoc, he W x]
  · intro W x y α β h
    obtain ⟨γ⟩ := hlift W x ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩) α β
      ((congrArg (fun m => α.fst ≫ m) (heps W x)).trans h)
    let ε := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp M.counit ⟨W⟩)).app ⟨⟨y⟩⟩
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := B) (X := W)
      (ε.inv ≫ (M.hom.app ⟨W⟩).toFunctor.map γ)

/-- In a represented diagram a pointwise arrow over a face proves the
corresponding strict equality of presheaf maps. -/
theorem relativeCechJoinFace {P A B : SchemePresheaf.{u}} {D E : SchPseudofunctor.{u}}
    (N : Bicategory.Equivalence D (Pseudofunctor.ofPresheaf.{u+1} A))
    (M : Bicategory.Equivalence E (Pseudofunctor.ofPresheaf.{u+1} B))
    (j : E ⟶ D) (q : P ⟶ B) (u : P ⟶ A)
    (h : ∀ (W : Scheme.{u}ᵒᵖ) (x : P.obj W), Nonempty (
      (j.app ⟨W⟩).toFunctor.obj ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨q.app W x⟩⟩) ⟶
      (N.inv.app ⟨W⟩).toFunctor.obj ⟨⟨u.app W x⟩⟩)) :
    q ≫ homOfStrongTrans (M.inv ≫ j ≫ N.hom) = u := by
  ext W x
  obtain ⟨φ⟩ := h W x
  let ε := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp N.counit ⟨W⟩)).app
    ⟨⟨u.app W x⟩⟩
  exact Pseudofunctor.ofPresheaf.eq_of_hom (P := A) (X := W)
    ((N.hom.app ⟨W⟩).toFunctor.map φ ≫ ε.hom)

end HodgeAtoms.Stack
