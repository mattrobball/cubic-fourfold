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
/-- Glue projected stable maps to closed targets in a common ambient
space. The degree is the sum of the pushed-forward integral degrees. -/
theorem bigJFixed_slice_star (Y : SmoothProjectiveComplexVariety)
    (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) {n k : ℕ} {m : Fin (n+1) → ℕ}
    (W : Fin (n+1) → SmoothProjectiveComplexVariety)
    (f : ∀ i, (W i).over ⟶ Y.over) [∀ i, IsClosedImmersion (f i).left]
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩) :
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    letI : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let A := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    let d := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (f i)) (β i)
    let P := degreeStableMapProperty Y k (∑ i, d i)
    letI := degreeStableMapProperty_isClosed Y k (∑ i, d i)
    (∀ x w, (A x 0).curve.marking (u w) ≫ (A x 0).map ≫ pullback.fst _ _ ≫ (f 0).left =
      (A x w.succ).curve.marking (v w) ≫ (A x w.succ).map ≫ pullback.fst _ _ ≫ (f w.succ).left) →
    ∃ (α : X ⟶ P.fullsubcategory)
      (M : ∀ x : X.CoGrothendieck, P.fullsubcategory.obj ⟨op x.base⟩),
    let G := fun x => (M x).obj.of.obj
    let H := fun x : X.CoGrothendieck => (⟨x.base,M x⟩ : P.fullsubcategory.CoGrothendieck)
    ∃ (b : ∀ x i, (A x i).curve.total ⟶ (G x).curve.total)
      (t : ∀ {x y : X.CoGrothendieck}, (x ⟶ y) → (H x ⟶ H y))
      (tid : ∀ x, t (𝟙 x) = 𝟙 _)
      (tc : ∀ {x y z} (h : x ⟶ y) (l : y ⟶ z), t (h ≫ l) = t h ≫ t l)
      (e : Pseudofunctor.CoGrothendieck.map α ≅
        ({ obj := H, map := fun h => t h, map_id := tid, map_comp := tc } : X.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)),
      (∀ x : X.CoGrothendieck, (e.hom.app x).base = 𝟙 x.base) ∧
      (∀ {x y} (h : x ⟶ y), (t h).base = h.base ∧ ∀ i,
        b x i ≫ markedMapTotalCurveMap P (t h) = r h i ≫ b y i) ∧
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
  intro Q
  let : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
    degreeStableMapProperty_isClosed (W i) (m i) (β i)
  intro p L A r d P he
  let : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y k (∑ i, d i)
  let t (i) (T : Over S) := pullback.map (W i).structureMap T.hom Y.structureMap T.hom
    (f i).left (𝟙 T.left) (𝟙 S) (by rw [Category.comp_id]; exact (Over.w (f i)).symm) (by simp)
  have ht (i T) : t i T ≫ pullback.snd Y.structureMap T.hom =
      pullback.snd (W i).structureMap T.hom := by simp [t]
  let B (x : X.CoGrothendieck) (i) : MarkedMapObject Y.structureMap x.base.hom (m i) :=
    ⟨⟨(A x i).postcomp (t i x.base) (ht i x.base),((L i).obj x).fiber.obj.of.property⟩⟩
  have data := fun i => bigJFixed_slice_piece (W i) Y (f i) (m i) (β i) X (p i)
  have ev (x w) : (B x 0).of.obj.ev (u w) = (B x w.succ).of.obj.ev (v w) := by
    as_aux_lemma =>
    apply pullback.hom_ext
    · exact ((data 0).2.2.1 x (u w)).trans
        ((he x w).trans ((data w.succ).2.2.1 x (v w)).symm)
    · rw [← PrestableMap.marking_comp_map,← PrestableMap.marking_comp_map,
        Category.assoc,Category.assoc,(B x 0).of.obj.w,(B x w.succ).of.obj.w,
        PointedPrestableFamily.marking_comp_toBase,PointedPrestableFamily.marking_comp_toBase]
  obtain ⟨α,M,b,t',tid,tc,e,eb,compat,gl⟩ := bigJFixed_star_projection Y X B d
    (fun x i => (data i).1 x) (fun x i => (data i).2.1 x) u v ev c a ha hu hv full
    r (fun x i => (data i).2.2.2.1 x) (fun h l i => (data i).2.2.2.2.1 h l)
    (fun h i => ((data i).2.2.2.2.2 h).1) (fun h i => ((data i).2.2.2.2.2 h).2.1)
    (fun h i => ((data i).2.2.2.2.2 h).2.2)
  refine ⟨α,M,b,t',tid,tc,e,eb,compat,fun x => ⟨(gl x).1,?_,?_,(gl x).2.2⟩⟩
  · intro i
    rw [← (M x).obj.of.obj.w,← Category.assoc,(gl x).2.1]
    exact (B x i).of.obj.w
  intro i
  rw [← Category.assoc,(gl x).2.1]
  change ((A x i).map ≫ t i x.base) ≫ pullback.fst _ _ = _
  simp [t]
  rfl
end HodgeAtoms
