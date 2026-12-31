module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_projection
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api

public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

open AlgebraicTopology.Singular
/-- Transfer the ordered closed subfamilies to the actual map of
slice stacks, retaining all markings and compatibility with every arrow. -/
theorem bigJFixed_projected_pieces (Y : SmoothProjectiveComplexVariety)
    (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) {n k : ℕ} {m : Fin (n+1) → ℕ}
    (W : Fin (n+1) → SmoothProjectiveComplexVariety)
    (f : ∀ i, (W i).over ⟶ Y.over) [∀ i, IsClosedImmersion (f i).left]
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (δ : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    let _hQ : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let A := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    let P := degreeStableMapProperty Y k δ
    let _hP := degreeStableMapProperty_isClosed Y k δ
    ∀ (α : X ⟶ P.fullsubcategory)
      (M : ∀ x : X.CoGrothendieck, P.fullsubcategory.obj ⟨op x.base⟩),
    let G := fun x => (M x).obj.of.obj
    let H := fun x : X.CoGrothendieck => (⟨x.base,M x⟩ : P.fullsubcategory.CoGrothendieck)
    ∀ (b : ∀ x i, (A x i).curve.total ⟶ (G x).curve.total)
      (t : ∀ {x y : X.CoGrothendieck}, (x ⟶ y) → (H x ⟶ H y))
      (tid : ∀ x, t (𝟙 x) = 𝟙 _)
      (tc : ∀ {x y z} (h : x ⟶ y) (l : y ⟶ z), t (h ≫ l) = t h ≫ t l)
      (e : Pseudofunctor.CoGrothendieck.map α ≅
        ({ obj := H, map := fun h => t h, map_id := tid, map_comp := tc } : X.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck))
      (_eb : ∀ x : X.CoGrothendieck, (e.hom.app x).base = 𝟙 x.base)
      (_ht : ∀ {x y} (h : x ⟶ y), (t h).base = h.base ∧ ∀ i,
        b x i ≫ markedMapTotalCurveMap P (t h) = r h i ≫ b y i)
      (_gl : ∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (A x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (A x i).map ≫ pullback.fst _ _ ≫ (f i).left) ∧
        (∀ w, (A x 0).curve.marking (u w) ≫ b x 0 =
          (A x w.succ).curve.marking (v w) ≫ b x w.succ) ∧
        (∀ j, (A x (c j)).curve.marking (a j) ≫ b x (c j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (A x i).curve.total ⟶ Z),
        (∀ w, (A x 0).curve.marking (u w) ≫ f 0 =
          (A x w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i),
    let J := Pseudofunctor.CoGrothendieck.map α
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∃ b : ∀ x i, (A x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b x i ≫ markedMapTotalCurveMap P (J.map h) = r h i ≫ b y i) ∧
      ∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (A x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (A x i).map ≫ pullback.fst _ _ ≫ (f i).left) ∧
        (∀ w, (A x 0).curve.marking (u w) ≫ b x 0 =
          (A x w.succ).curve.marking (v w) ≫ b x w.succ) ∧
        (∀ j, (A x (c j)).curve.marking (a j) ≫ b x (c j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (A x i).curve.total ⟶ Z),
        (∀ w, (A x 0).curve.marking (u w) ≫ f 0 =
          (A x w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i := by
  intro Q _ p L A r P _ α M G H b t tid tc e eb ht gl J G'
  let d (x) := markedMapTotalCurveMap P (e.inv.app x)
  let c' (x) := markedMapTotalCurveMap P (e.hom.app x)
  have dc (x) : d x ≫ c' x = 𝟙 _ := by
    unfold d c'
    rw [← markedMapTotalCurveMap_comp,e.inv_hom_id_app,markedMapTotalCurveMap_id]
  have cd (x) : c' x ≫ d x = 𝟙 _ := by
    unfold d c'
    rw [← markedMapTotalCurveMap_comp,e.hom_inv_id_app,markedMapTotalCurveMap_id]
  have iso (x) : IsIso (d x) := ⟨c' x,dc x,cd x⟩
  refine ⟨fun x i => b x i ≫ d x,?_,?_⟩
  · intro x y h i
    have eq : d x ≫ markedMapTotalCurveMap P (J.map h) = markedMapTotalCurveMap P (t h) ≫ d y := by
      unfold d
      rw [← markedMapTotalCurveMap_comp,← markedMapTotalCurveMap_comp]
      exact congrArg (markedMapTotalCurveMap P) (e.inv.naturality h).symm
    rw [Category.assoc,eq,← Category.assoc,(ht h).2,Category.assoc]
  intro x
  obtain ⟨cl,base,maps,node,mark,univ⟩ := gl x
  have idb : (e.inv.app x).base = 𝟙 x.base := by
    have a := congrArg (fun h => h.base) (e.inv_hom_id_app x)
    change (e.inv.app x).base ≫ (e.hom.app x).base = 𝟙 x.base at a
    rw [eb] at a
    exact (Category.comp_id (e.inv.app x).base).symm.trans a
  obtain ⟨bb,mm,ff⟩ := markedMapTotalCurveMap_comm P (e.inv.app x)
  have bd : d x ≫ (G' x).curve.toBase = (G x).curve.toBase := by
    rw [idb,Over.id_left,Category.comp_id] at bb
    exact bb
  have md (l) : (G x).curve.marking l ≫ d x = (G' x).curve.marking l := by
    specialize mm l
    rw [idb,Over.id_left,Category.id_comp] at mm
    exact mm
  refine ⟨fun i => inferInstance,fun i => by rw [Category.assoc,bd,base],?_,?_,?_,?_⟩
  · intro i
    rw [Category.assoc]
    exact (congrArg (b x i ≫ ·) ff).trans (maps i)
  · intro w
    rw [← Category.assoc,node,Category.assoc]
  · intro l
    rw [← Category.assoc,mark,md]
  · intro Z F h
    obtain ⟨g,hg,uniq⟩ := univ Z F h
    refine ⟨c' x ≫ g,fun i => by rw [Category.assoc,← Category.assoc (d x),dc,Category.id_comp,hg],?_⟩
    intro l hl
    have eq : d x ≫ l = g := uniq _ fun i => by rw [← Category.assoc]; exact hl i
    rw [← eq,← Category.assoc,cd,Category.id_comp]
end HodgeAtoms
