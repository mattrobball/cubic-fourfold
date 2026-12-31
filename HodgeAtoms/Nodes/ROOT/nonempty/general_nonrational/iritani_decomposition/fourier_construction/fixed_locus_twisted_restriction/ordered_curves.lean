module
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
open Limits
set_option cleanup.letToHave false
/-- Transport marked sections to the chart curve. Vertical arrows on the
slice induce comparisons of test curves over the test scheme. -/
theorem bigJFixed_ordered_curves {S U Y : Scheme.{0}} {q : Y ⟶ S} {k m : ℕ}
    (P : (markedMapSlicePseudofunctor q k).ObjectProperty) [P.IsClosedUnderMapObj]
    {W : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}} (L : W.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)
    (e : ∀ x, (L.obj x).base.left = x.base)
    (he : ∀ {x y : W.CoGrothendieck} (f : x ⟶ y), (L.map f).base.left =
      eqToHom (e x) ≫ f.base ≫ eqToHom (e y).symm)
    (T : P.fullsubcategory.CoGrothendieck) (hT : T.base.left = U)
    (a : ∀ x, L.obj x ⟶ T) (ha : ∀ {x y : W.CoGrothendieck} (f : x ⟶ y), L.map f ≫ a y = a x) :
    let C := fun x => (L.obj x).fiber.obj.of.obj.curve
    let π := T.fiber.obj.of.obj.curve.toBase ≫ eqToHom hT
    let d := fun x => (C x).toBase ≫ eqToHom (e x)
    let A := fun x => markedMapTotalCurveMap P (a x)
    ∀ w : ∀ x, Fin m → ((L.obj x).base.left ⟶ (C x).total),
    (∀ x i, w x i ≫ (C x).toBase = 𝟙 _) →
    (∀ {x y : W.CoGrothendieck} (f : x ⟶ y) i, w x i ≫ markedMapTotalCurveMap P (L.map f) =
      (L.map f).base.left ≫ w y i) →
    let s := fun x i => eqToHom (e x).symm ≫ w x i
    (∀ x, IsPullback (A x) (d x) π (eqToHom (e x).symm ≫ (a x).base.left ≫ eqToHom hT)) ∧
    (∀ x i, s x i ≫ d x = 𝟙 _) ∧
    (∀ {x y : W.CoGrothendieck} (f : x ⟶ y) i, s x i ≫ A x = f.base ≫ s y i ≫ A y) ∧
    ∀ (V : Scheme.{0}) (x y : W.obj ⟨op V⟩),
    let u : W.CoGrothendieck := ⟨V,x⟩
    let v : W.CoGrothendieck := ⟨V,y⟩
    ∀ l : L.obj u ⟶ L.obj v, l ≫ a v = a u →
    eqToHom (e u).symm ≫ l.base.left ≫ eqToHom (e v) = 𝟙 V →
    let r := markedMapTotalCurveMap P l
    r ≫ A v = A u ∧ r ≫ d v = d u ∧
      ((∀ i (z : V), (s u i ≫ r) z = s v i z) →
        ∀ i (z : (L.obj u).base.left),
          (w u i ≫ r) z = (l.base.left ≫ w v i) z) := by
  intro C π d A w hw hn s
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨pb,_⟩ := (exists_markedMapTotalCurveMap_iff P (x := L.obj x)
      (y := T) (a x).base (A x)).mp ⟨a x,rfl,rfl⟩
    exact pb.of_iso (Iso.refl _) (Iso.refl _) (eqToIso (e x)) (eqToIso hT)
      (by simp) (by simp [d,C]) (by simp [π]) (by simp)
  · intro x i
    simp [s,d,← Category.assoc,Category.assoc (eqToHom _),hw]
  · intro x y f i
    have h : markedMapTotalCurveMap P (L.map f) ≫ A y = A x := by
      unfold A
      rw [← markedMapTotalCurveMap_comp,ha]
    unfold s
    rw [← h,Category.assoc,← Category.assoc (w x i),hn,he]
    simp
  · intro V x y u v l hl hb r
    have eq : l.base.left ≫ eqToHom (e v) = eqToHom (e u) := by
      rw [← cancel_epi (eqToHom (e u).symm),hb]
      simp [u]
    refine ⟨by unfold r A; rw [← markedMapTotalCurveMap_comp,hl],?_,?_⟩
    · unfold d C r
      rw [← Category.assoc,(markedMapTotalCurveMap_comm P l).1,Category.assoc,eq]
    · intro h i z
      specialize h i (eqToHom (e u) z)
      have g : eqToHom (e u) ≫ eqToHom (e v).symm = l.base.left := by
        rw [← eq]; simp
      change (eqToHom (e u) ≫ s u i ≫ r) z = (eqToHom (e u) ≫ s v i) z at h
      unfold s at h
      rw [← Category.assoc,← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp,
        ← Category.assoc,g] at h
      exact h
end HodgeAtoms
