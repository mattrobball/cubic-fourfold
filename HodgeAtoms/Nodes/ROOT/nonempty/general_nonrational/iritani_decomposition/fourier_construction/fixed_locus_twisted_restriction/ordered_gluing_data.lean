module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_matching_support
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open scoped TensorProduct Classical
local notation "Laur" => LaurentPolynomial ℂ
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open IsLocalRing
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

/-- The ordered pieces of a glued stable map. The inclusions are natural on all
test schemes. The marked points detect arrows, and the arm labels and the
lifting property specify the components over which the gluing is performed. -/
def bigJFixed_isOrderedGluing {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop) : Prop :=
    let point := Over.mk (𝟙 S)
    let h := h₀+1
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    let P := degreeStableMapProperty Y h total
    let V := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let t := Fin.cons (α := fun j => V j ⟶ Y.over) f (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let G := fun x => ((Pseudofunctor.CoGrothendieck.map α).obj x).fiber.obj
    ∃ (A : ∀ x : X.val.CoGrothendieck, ∀ j, MarkedMapObject (V j).hom x.base.hom (N j))
      (a : ∀ x j, (A x j).of.obj.curve.total ⟶ (G x).of.obj.curve.total),
    (∀ x,
        A x 0 = ((Pseudofunctor.CoGrothendieck.map p).obj x).fiber.obj ∧
        (∀ j : Fin n, A x j.succ = ((Pseudofunctor.CoGrothendieck.map (q j)).obj x).fiber.obj) ∧
    ∃ (part : Fin h → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)), code ((marks (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    (∀ j, (A x j).of.obj.IsStableMap) ∧
    (∀ j, IsClosedImmersion (a x j)) ∧
    (∀ j, a x j ≫ (G x).of.obj.curve.toBase = (A x j).of.obj.curve.toBase) ∧
    (∀ j, a x j ≫ (G x).of.obj.map ≫ pullback.fst _ _ =
      (A x j).of.obj.map ≫ pullback.fst _ _ ≫ (t j).left) ∧
    (∀ j, (A x 0).of.obj.curve.marking (u j).castSucc ≫ a x 0 =
      (A x j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ a x j.succ) ∧
    (∀ v, (A x (part v)).of.obj.curve.marking (lab v) ≫ a x (part v) = (G x).of.obj.curve.marking v) ∧
    (∀ (Z : Scheme.{0}) (f : ∀ j, (A x j).of.obj.curve.total ⟶ Z),
      (∀ j, (A x 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
        (A x j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
      ∃! l : (G x).of.obj.curve.total ⟶ Z, ∀ j, a x j ≫ l = f j) ∧
    ∀ (v : point ⟶ x.base) (j : Fin n),
      let M := (markedMapPull Y.over.hom (k j+1) v).obj (A x j.succ)
      let z := M.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
      connectedComponentIn ((M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range f.left) z = {z}) ∧
      (∀ {x y : X.val.CoGrothendieck} (h : x ⟶ y) j,
        ((A x 0).of.obj.curve.marking (u j).castSucc ≫ a x 0) ≫
          markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.map α).map h) =
        h.base.left ≫ (A y 0).of.obj.curve.marking (u j).castSucc ≫ a y 0) ∧
      (∀ (U : Over S) (x y : X.val.obj ⟨op U⟩),
      let incl := Pseudofunctor.CoGrothendieck.ι X.val U
      let F' := (α.app ⟨op U⟩).toFunctor
      let node := fun z w => (A (incl.obj z) 0).of.obj.curve.marking (u w).castSucc ≫ a (incl.obj z) 0
      ∀ g : F'.obj x ⟶ F'.obj y,
      (∀ w (z : U.left), (node x w ≫ g.hom.iso.hom.hom.curve.hom) z = node y w z) →
      ∃! h : x ⟶ y, F'.map h = g) ∧
    (∀ x : X.val.CoGrothendieck, markedMapDescendedDegreeOpen F.structureMap (m+1) x.base (A x 0) d = ⊤) ∧
    (∀ (x : X.val.CoGrothendieck) (v : point ⟶ x.base) (j : Fin n),
      ∃ a, tag j a ∧ Nonempty ((markedMapPull Y.over.hom (k j+1) v).obj (A x j.succ) ≅ a)) ∧
    (∀ (U : Over S) (H : MarkedMapObject F.over.hom U.hom (m+1))
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
    (degreeStableMapProperty F (m+1) d).prop ⟨op U⟩ H →
    (∀ j, lift U j (M j)) →
    (∀ j, H.of.obj.curve.marking (u j).castSucc ≫ H.of.obj.map ≫ pullback.fst _ _ ≫ f.left =
      (M j).of.obj.curve.marking (Fin.last (k j)) ≫ (M j).of.obj.map ≫ pullback.fst _ _) →
    let J := (Pseudofunctor.CoGrothendieck.ι X.val U).obj
    ∃ x, Nonempty (A (J x) 0 ≅ H) ∧ ∀ j : Fin n, Nonempty (A (J x) j.succ ≅ M j)) ∧
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
    let Q := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Q l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    ∃ proj : ∀ l, X.val ⟶ (Q l).fullsubcategory,
    HEq (proj 0) p ∧ (∀ j : Fin n, HEq (proj j.succ) (q j)) ∧
    let L := fun i => Pseudofunctor.CoGrothendieck.map (proj i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    ∃ b₀ : ∀ x i, (pieces x i).curve.total ⟶ (G x).of.obj.curve.total,
      (∀ x i, HEq (a x i) (b₀ x i)) ∧
      ∀ {x y} (h : x ⟶ y) i, b₀ x i ≫
        markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.map α).map h) = r h i ≫ b₀ y i

theorem bigJFixed_isOrderedGluing_iff {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop) :
    bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift ↔
    let point := Over.mk (𝟙 S)
    let h := h₀+1
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    let P := degreeStableMapProperty Y h total
    let V := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let t := Fin.cons (α := fun j => V j ⟶ Y.over) f (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let G := fun x => ((Pseudofunctor.CoGrothendieck.map α).obj x).fiber.obj
    ∃ (A : ∀ x : X.val.CoGrothendieck, ∀ j, MarkedMapObject (V j).hom x.base.hom (N j))
      (a : ∀ x j, (A x j).of.obj.curve.total ⟶ (G x).of.obj.curve.total),
    (∀ x,
        A x 0 = ((Pseudofunctor.CoGrothendieck.map p).obj x).fiber.obj ∧
        (∀ j : Fin n, A x j.succ = ((Pseudofunctor.CoGrothendieck.map (q j)).obj x).fiber.obj) ∧
    ∃ (part : Fin h → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)), code ((marks (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    (∀ j, (A x j).of.obj.IsStableMap) ∧
    (∀ j, IsClosedImmersion (a x j)) ∧
    (∀ j, a x j ≫ (G x).of.obj.curve.toBase = (A x j).of.obj.curve.toBase) ∧
    (∀ j, a x j ≫ (G x).of.obj.map ≫ pullback.fst _ _ =
      (A x j).of.obj.map ≫ pullback.fst _ _ ≫ (t j).left) ∧
    (∀ j, (A x 0).of.obj.curve.marking (u j).castSucc ≫ a x 0 =
      (A x j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ a x j.succ) ∧
    (∀ v, (A x (part v)).of.obj.curve.marking (lab v) ≫ a x (part v) = (G x).of.obj.curve.marking v) ∧
    (∀ (Z : Scheme.{0}) (f : ∀ j, (A x j).of.obj.curve.total ⟶ Z),
      (∀ j, (A x 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
        (A x j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
      ∃! l : (G x).of.obj.curve.total ⟶ Z, ∀ j, a x j ≫ l = f j) ∧
    ∀ (v : point ⟶ x.base) (j : Fin n),
      let M := (markedMapPull Y.over.hom (k j+1) v).obj (A x j.succ)
      let z := M.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
      connectedComponentIn ((M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range f.left) z = {z}) ∧
      (∀ {x y : X.val.CoGrothendieck} (h : x ⟶ y) j,
        ((A x 0).of.obj.curve.marking (u j).castSucc ≫ a x 0) ≫
          markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.map α).map h) =
        h.base.left ≫ (A y 0).of.obj.curve.marking (u j).castSucc ≫ a y 0) ∧
      (∀ (U : Over S) (x y : X.val.obj ⟨op U⟩),
      let incl := Pseudofunctor.CoGrothendieck.ι X.val U
      let F' := (α.app ⟨op U⟩).toFunctor
      let node := fun z w => (A (incl.obj z) 0).of.obj.curve.marking (u w).castSucc ≫ a (incl.obj z) 0
      ∀ g : F'.obj x ⟶ F'.obj y,
      (∀ w (z : U.left), (node x w ≫ g.hom.iso.hom.hom.curve.hom) z = node y w z) →
      ∃! h : x ⟶ y, F'.map h = g) ∧
    (∀ x : X.val.CoGrothendieck, markedMapDescendedDegreeOpen F.structureMap (m+1) x.base (A x 0) d = ⊤) ∧
    (∀ (x : X.val.CoGrothendieck) (v : point ⟶ x.base) (j : Fin n),
      ∃ a, tag j a ∧ Nonempty ((markedMapPull Y.over.hom (k j+1) v).obj (A x j.succ) ≅ a)) ∧
    (∀ (U : Over S) (H : MarkedMapObject F.over.hom U.hom (m+1))
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
    (degreeStableMapProperty F (m+1) d).prop ⟨op U⟩ H →
    (∀ j, lift U j (M j)) →
    (∀ j, H.of.obj.curve.marking (u j).castSucc ≫ H.of.obj.map ≫ pullback.fst _ _ ≫ f.left =
      (M j).of.obj.curve.marking (Fin.last (k j)) ≫ (M j).of.obj.map ≫ pullback.fst _ _) →
    let J := (Pseudofunctor.CoGrothendieck.ι X.val U).obj
    ∃ x, Nonempty (A (J x) 0 ≅ H) ∧ ∀ j : Fin n, Nonempty (A (J x) j.succ ≅ M j)) ∧
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
    let Q := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Q l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    ∃ proj : ∀ l, X.val ⟶ (Q l).fullsubcategory,
    HEq (proj 0) p ∧ (∀ j : Fin n, HEq (proj j.succ) (q j)) ∧
    let L := fun i => Pseudofunctor.CoGrothendieck.map (proj i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    ∃ b₀ : ∀ x i, (pieces x i).curve.total ⟶ (G x).of.obj.curve.total,
      (∀ x i, HEq (a x i) (b₀ x i)) ∧
      ∀ {x y} (h : x ⟶ y) i, b₀ x i ≫
        markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.map α).map h) = r h i ≫ b₀ y i := Iff.rfl

end HodgeAtoms
