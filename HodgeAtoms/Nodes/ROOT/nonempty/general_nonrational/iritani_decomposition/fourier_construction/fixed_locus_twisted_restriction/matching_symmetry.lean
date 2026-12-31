module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_star
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_symmetry
public noncomputable section
open CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- The glued projection admits pointed lifts over arbitrary test maps
when its ordered branches admit lifts. -/
theorem bigJFixed_matching_symmetry
    (F Y : SmoothProjectiveComplexVariety) (f : F.over ⟶ Y.over) [IsClosedImmersion f.left]
    (T : Grp (Over S)) [ModObj T.X Y.over] (fixed : f ∈ (fixedPointFunctor T.X Y.over).obj (op F.over))
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (X : FppfSliceStack S) :
    let _hF := degreeStableMapProperty_isClosed F (m+1) d
    let _hY : ∀ j, (degreeStableMapProperty Y (k j + 1) (β j)).IsClosedUnderMapObj :=
      fun j => degreeStableMapProperty_isClosed Y (k j + 1) (β j)
    ∀ (p : X.val ⟶ (degreeStableMapProperty F (m+1) d).fullsubcategory)
      (q : ∀ j, X.val ⟶ (degreeStableMapProperty Y (k j+1) (β j)).fullsubcategory),
    (∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (j : Fin n),
      let M := ((p.app ⟨op U⟩).toFunctor.obj x).obj.of.obj
      let N := (((q j).app ⟨op U⟩).toFunctor.obj x).obj.of.obj
      M.curve.marking (u j).castSucc ≫ M.map ≫ pullback.fst _ _ ≫ f.left =
        N.curve.marking (Fin.last (k j)) ≫ N.map ≫ pullback.fst _ _) →
    (∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (j : Fin n) (g : U ⟶ T.X),
      let B := (((q j).app ⟨op U⟩).toFunctor.obj x).obj.of.obj
      ∃ σ : B.curve ≅ B.curve, σ.hom.hom ≫ B.map =
        B.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act U g).hom) →
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
    let N : Fin (n+1) → ℕ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
    let Q := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Q l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    let proj : ∀ l, X.val ⟶ (Q l).fullsubcategory :=
      Fin.cons (α := fun l => X.val ⟶ (Q l).fullsubcategory) p q
    let slots : Fin n ↪ Fin (N 0) := ⟨fun j => (u j).castSucc,
      fun _ _ h => u.injective (Fin.castSucc_injective _ h)⟩
    let tips : ∀ j : Fin n, Fin (N j.succ) := fun j => Fin.last (k j)
    ∀ {h : ℕ} (part : Fin h → Fin (n+1)) (lab : ∀ j, Fin (N (part j))),
    Function.Injective (fun j => (⟨part j, lab j⟩ : Σ l, Fin (N l))) →
    (∀ j w, (⟨part j,lab j⟩ : Σ l, Fin (N l)) ≠ ⟨0,slots w⟩) →
    (∀ z (w : Fin n), (⟨part z,lab z⟩ : Σ l, Fin (N l)) ≠ ⟨w.succ,tips w⟩) →
    (∀ l (y : Fin (N l)), (∃ j, (⟨l,y⟩ : Σ l, Fin (N l)) = ⟨part j,lab j⟩) ∨
      (∃ w, (⟨l,y⟩ : Σ l, Fin (N l)) = ⟨0,slots w⟩) ∨
      ∃ w : Fin n, (⟨l,y⟩ : Σ l, Fin (N l)) = ⟨w.succ,tips w⟩) →
    let L := fun i => Pseudofunctor.CoGrothendieck.map (proj i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    let ds := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (inc i)) (δ i)
    let P := degreeStableMapProperty Y h (∑ i, ds i)
    let _hYY := degreeStableMapProperty_isClosed Y h (∑ i, ds i)
    ∃ (α : X.val ⟶ P.fullsubcategory),
    (∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (V : Over S) (π : V ⟶ U) (g : V ⟶ T.X),
      let B := (markedMapPull Y.over.hom h π).obj (((α.app ⟨op U⟩).toFunctor.obj x).obj)
      ∃ σ : B.of.obj.curve ≅ B.of.obj.curve, σ.hom.hom ≫ B.of.obj.map =
        B.of.obj.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act V g).hom) ∧
    ∃ (M : ∀ x : X.val.CoGrothendieck, P.fullsubcategory.obj ⟨op x.base⟩),
    let G := fun x => (M x).obj.of.obj
    let H := fun x : X.val.CoGrothendieck => (⟨x.base,M x⟩ : P.fullsubcategory.CoGrothendieck)
    ∃ (b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total)
      (t : ∀ {x y : X.val.CoGrothendieck}, (x ⟶ y) → (H x ⟶ H y))
      (tid : ∀ x, t (𝟙 x) = 𝟙 _)
      (tc : ∀ {x y z} (h : x ⟶ y) (l : y ⟶ z), t (h ≫ l) = t h ≫ t l)
      (e : Pseudofunctor.CoGrothendieck.map α ≅
        ({ obj := H, map := fun h => t h, map_id := tid, map_comp := tc } : X.val.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)),
      (∀ x : X.val.CoGrothendieck, (e.hom.app x).base = 𝟙 x.base) ∧
      (∀ {x y} (h : x ⟶ y), (t h).base = h.base ∧ ∀ i,
        b x i ≫ markedMapTotalCurveMap P (t h) = r h i ≫ b y i) ∧
      ∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (pieces x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (pieces x i).map ≫ pullback.fst _ _ ≫ (inc i).left) ∧
        (∀ w, (pieces x 0).curve.marking (slots w) ≫ b x 0 =
          (pieces x w.succ).curve.marking (tips w) ≫ b x w.succ) ∧
        (∀ j, (pieces x (part j)).curve.marking (lab j) ≫ b x (part j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (pieces x i).curve.total ⟶ Z),
        (∀ w, (pieces x 0).curve.marking (slots w) ≫ f 0 =
          (pieces x w.succ).curve.marking (tips w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i := by
  intro hF hY p q matching sym W inc N δ Q hQQ proj slots tips h part lab ha hu hv full L pieces r' d' P' hYY
  obtain ⟨α,M,b,t,tid,tc,e,eb,compat,gl⟩ :=
    bigJFixed_matching_projection F Y f u d k β X p q matching part lab ha hu hv full
  refine ⟨α,?_,M,b,t,tid,tc,e,eb,compat,gl⟩
  let H : X.val.CoGrothendieck ⥤ P'.fullsubcategory.CoGrothendieck :=
    { obj := fun x => ⟨x.base,M x⟩, map := fun a => t a, map_id := tid, map_comp := tc }
  refine bigJFixed_projection_symmetry Y T h (∑ i, d' i) X α H e (fun _ => rfl) eb ?_
  intro x g
  let G := (M x).obj.of.obj
  obtain ⟨_,base,projEq,hn,hm,glue⟩ := gl x
  refine bigJFixed_star_symmetry T f fixed x.base g G (fun i => (pieces x i).curve)
    slots tips part lab (b x) hn hm glue ?_ ?_
  · exact ⟨(pieces x 0).map ≫ pullback.fst _ _,(projEq 0).trans (Category.assoc _ _ _).symm⟩
  · intro w
    have hmap : b x w.succ ≫ G.map = (pieces x w.succ).map := by
      apply pullback.hom_ext
      · rw [Category.assoc,projEq]
        exact (Category.assoc (pieces x w.succ).map (pullback.fst _ _) (inc w.succ).left).symm.trans
          (Category.comp_id ((pieces x w.succ).map ≫ pullback.fst _ _))
      · rw [Category.assoc,G.w,base]
        exact (pieces x w.succ).w.symm
    simp only [← Category.assoc (b x w.succ) G.map,hmap]
    exact sym x.base x.fiber w g
end HodgeAtoms
