module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_binary
public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

open AlgebraicTopology.Singular
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p


/-- A singleton cocone with the universal property has invertible leg. -/
theorem bigJFixed_uniquePiece {C : Type*} [Category C] {Z : Fin 1 → C} {B : C}
    (b : ∀ i, Z i ⟶ B)
    (up : ∀ (T : C) (f : ∀ i, Z i ⟶ T), ∃! l : B ⟶ T, ∀ i, b i ≫ l = f i) :
    IsIso (b 0) := by
  let f₀ : ∀ j, Z j ⟶ Z 0 := fun j => eqToHom (congrArg Z (Subsingleton.elim j 0))
  obtain ⟨d,hd,_⟩ := up (Z 0) f₀
  have h₀ : b 0 ≫ d = 𝟙 _ := hd 0
  refine ⟨d,h₀,?_⟩
  apply (up _ b).unique _ (fun j => Category.comp_id _)
  intro j
  rw [Subsingleton.elim j 0,← Category.assoc,h₀,Category.id_comp]

/-- Remaining labels on a single component are a permutation. -/
theorem bigJFixed_singleLabel {k : ℕ} {m : Fin 1 → ℕ} (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j,a j⟩ : Σ i, Fin (m i)))
    (full : ∀ i (y : Fin (m i)), ∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) :
    ∃ e : Fin k ≃ Fin (m 0), ∀ j, (⟨c j,a j⟩ : Σ w, Fin (m w)) = ⟨0,e j⟩ := by
  have labels (w : Fin 1) (y : Fin (m w)) : ∃ t : Fin (m 0), (⟨w,y⟩ : Σ w, Fin (m w)) = ⟨0,t⟩ := by
    revert y
    rw [Subsingleton.elim w 0]
    exact fun y => ⟨y,rfl⟩
  choose E he using fun j => labels (c j) (a j)
  have bij : Function.Bijective E := by
    constructor
    · intro j l h
      exact ha ((he j).trans ((congrArg (fun t => (⟨0,t⟩ : Σ w, Fin (m w))) h).trans (he l).symm))
    · intro t
      obtain ⟨j,h⟩ := full 0 t
      exact ⟨j,eq_of_heq (Sigma.mk.inj ((he j).symm.trans h.symm)).2⟩
  exact ⟨Equiv.ofBijective E bij,he⟩

/-- A natural family of singleton colimits identifies the component
and its markings with the projected object in both directions. -/
theorem bigJFixed_singleNaturality {C D : Type*} [Category C] [Category D]
    {k : ℕ} {m : Fin 1 → ℕ} (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j,a j⟩ : Σ i, Fin (m i)))
    (full : ∀ i (y : Fin (m i)), ∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩)
    (S₀ G : D → C) (Z : D → Fin 1 → C)
    (p : ∀ x j, Fin (m j) → (S₀ x ⟶ Z x j)) (q : ∀ x, Fin k → (S₀ x ⟶ G x))
    (r : ∀ {x y : D}, (x ⟶ y) → (Z x 0 ⟶ Z y 0))
    (s : ∀ {x y : D}, (x ⟶ y) → (G x ⟶ G y))
    (b : ∀ x j, Z x j ⟶ G x)
    (hb : ∀ {x y} (f : x ⟶ y), b x 0 ≫ s f = r f ≫ b y 0)
    (hm : ∀ x j, p x (c j) (a j) ≫ b x (c j) = q x j)
    (up : ∀ x (T : C) (f : ∀ j, Z x j ⟶ T), ∃! l : G x ⟶ T, ∀ j, b x j ≫ l = f j) :
    ∃ (e : Fin k ≃ Fin (m 0)) (i : ∀ x, Z x 0 ≅ G x),
      (∀ j, (⟨c j,a j⟩ : Σ w, Fin (m w)) = ⟨0,e j⟩) ∧
      (∀ x, (i x).hom = b x 0) ∧ (∀ x, IsIso (b x 0)) ∧
      (∀ x j, p x 0 (e j) ≫ (i x).hom = q x j) ∧
      (∀ x j, q x j ≫ (i x).inv = p x 0 (e j)) ∧
      (∀ {x y} (h : x ⟶ y), (i x).inv ≫ r h = s h ≫ (i y).inv) := by
  obtain ⟨E,he⟩ := bigJFixed_singleLabel (m := m) c a ha full
  have iso (x) : IsIso (b x 0) := bigJFixed_uniquePiece (b x) (up x)
  let i (x : D) := @asIso _ _ _ _ (b x 0) (iso x)
  have marks (x) (j) : p x 0 (E j) ≫ (i x).hom = q x j := by
    let mark (w : Σ l, Fin (m l)) : S₀ x ⟶ G x :=
      p x w.1 w.2 ≫ b x w.1
    exact (congrArg mark (he j).symm).trans (hm x j)
  refine ⟨E,i,he,fun _ => rfl,iso,marks,?_,?_⟩
  · intro x j
    exact (congrArg (· ≫ (i x).inv) (marks x j).symm).trans
      ((Category.assoc _ _ _).trans (by rw [Iso.hom_inv_id,Category.comp_id]))
  · intro x y h
    exact (Iso.inv_comp_eq (i x)).mpr (by
      rw [← Category.assoc]
      exact ((congrArg (· ≫ (i y).inv) (hb h)).trans
        ((Category.assoc _ _ _).trans (by
          change r h ≫ (i y).hom ≫ (i y).inv = _
          rw [Iso.hom_inv_id,Category.comp_id]))).symm)

/-- Without branches the projection is the central family up to
the unique isomorphism given by its inclusion and a relabelling. -/
theorem bigJFixed_projected_single (F Y : SmoothProjectiveComplexVariety)
    (X : FppfSliceStack S) {k : ℕ} {m : Fin 1 → ℕ}
    (inc : F.over ⟶ Y.over) [IsClosedImmersion inc.left] :
    let W := Fin.cons (α := fun _ : Fin 1 => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (α := fun i => (W i).over ⟶ Y.over) inc (fun _ => 𝟙 Y.over)
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin 0 ↪ Fin (m 0)) (v : ∀ w : Fin 0, Fin (m w.succ))
    (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin 0, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩),
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    let _hQ : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X.val ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    ∀ Δ : IntegralSingularHomology 2 (ComplexPoint Y.over),
    let R := degreeStableMapProperty Y k Δ
    let _hR := degreeStableMapProperty_isClosed Y k Δ
    ∀ γ : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map γ
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b x i ≫ markedMapTotalCurveMap R (J.map h) = r h i ≫ b y i) →
      (∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (pieces x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (pieces x i).map ≫ pullback.fst _ _ ≫ (f i).left) ∧
        (∀ w, (pieces x 0).curve.marking (u w) ≫ b x 0 =
          (pieces x w.succ).curve.marking (v w) ≫ b x w.succ) ∧
        (∀ j, (pieces x (c j)).curve.marking (a j) ≫ b x (c j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (pieces x i).curve.total ⟶ Z),
        (∀ w, (pieces x 0).curve.marking (u w) ≫ f 0 =
          (pieces x w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i) →
    ∃ (e : Fin k ≃ Fin (m 0)) (i : ∀ x, (pieces x 0).curve.total ≅ (G x).curve.total),
      (∀ j, (⟨c j,a j⟩ : Σ w, Fin (m w)) = ⟨0,e j⟩) ∧
      (∀ x, (i x).hom = b x 0) ∧ (∀ x, IsIso (b x 0)) ∧
      (∀ x j, (pieces x 0).curve.marking (e j) ≫ (i x).hom = (G x).curve.marking j) ∧
      (∀ x j, (G x).curve.marking j ≫ (i x).inv = (pieces x 0).curve.marking (e j)) ∧
      (∀ {x y} (h : x ⟶ y), (i x).inv ≫ r h 0 =
        markedMapTotalCurveMap R (J.map h) ≫ (i y).inv) := by
  intro W f β u v c a ha full Q hQ p L pieces r Δ R hR γ J G b hb gl
  exact bigJFixed_singleNaturality (m := m) (C := Scheme.{0}) (D := X.val.CoGrothendieck)
    c a ha (fun j y => (full j y).elim id (fun h => h.elim
      (fun ⟨w,_⟩ => Fin.elim0 w) (fun ⟨w,_⟩ => Fin.elim0 w)))
    (fun x => x.base.left) (fun x => (G x).curve.total)
    (fun x j => (pieces x j).curve.total) (fun x j => (pieces x j).curve.marking)
    (fun x => (G x).curve.marking) (fun h => r h 0)
    (fun {x y} h => @markedMapTotalCurveMap _ _ _ _ R hR (J.obj x) (J.obj y) (J.map h)) b (fun {x y} h => hb h 0)
    (fun x => (gl x).2.2.2.2.1) (fun x T f => (gl x).2.2.2.2.2 T f (fun w => Fin.elim0 w))

end HodgeAtoms
