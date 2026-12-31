module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_star
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_range
public noncomputable section
open CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- The glued map lifts a single refinement of the ambient action even
when each branch is presented with its own torus isogeny. -/
theorem bigJFixed_matching_refinement
    (F Y : SmoothProjectiveComplexVariety) (f : F.over ⟶ Y.over) [IsClosedImmersion f.left]
    (T : Grp (Over S)) [ModObj T.X Y.over] (fixed : f ∈ (fixedPointFunctor T.X Y.over).obj (op F.over))
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (X : FppfSliceStack S) (hT : IsSplitTorusOver T)
    (a : T ⟶ T) (ha' : TauCeti.GroupScheme.IsIsogeny a)
    (ρ : Fin n → (T ⟶ T)) (hρ : ∀ j, TauCeti.GroupScheme.IsIsogeny (ρ j)) :
    let A := fun l : T ⟶ T =>
      letI := CategoryTheory.Mod.scalarRestriction l.hom.hom Y.over
      TargetPresheafAction.ofModObj T Y.over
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
        B.map ≫ ((A (ρ j)).act U g).hom) →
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
    ∃ c : T ⟶ T, TauCeti.GroupScheme.IsIsogeny c ∧
    ∃ (α : X.val ⟶ P.fullsubcategory),
    (∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (V : Over S) (π : V ⟶ U) (g : V ⟶ T.X),
      let B := (markedMapPull Y.over.hom h π).obj (((α.app ⟨op U⟩).toFunctor.obj x).obj)
      ∃ σ : B.of.obj.curve ≅ B.of.obj.curve, σ.hom.hom ≫ B.of.obj.map =
        B.of.obj.map ≫ ((A a).act V (g ≫ c.hom.hom)).hom) ∧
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
  intro A hF hY p q matching sym W inc N δ Q hQQ proj slots tips h part lab ha hu hv full L pieces r' d' P' hYY
  obtain ⟨c,hc,comp⟩ := bigJFixed_common_symmetry hT Y.over a ha' ρ hρ
  have fixA := bigJFixed_fixed_restrict a.hom.hom f fixed
  let := CategoryTheory.Mod.scalarRestriction a.hom.hom Y.over
  have fixC := bigJFixed_fixed_restrict c.hom.hom f fixA
  have actC := TargetPresheafAction.ofModObj_act_scalarRestriction_hom T T c Y.over
  let := CategoryTheory.Mod.scalarRestriction c.hom.hom Y.over
  have arms (U : Over S) (x : X.val.obj ⟨op U⟩) (j : Fin n) (g : U ⟶ T.X) :
      let B := (((q j).app ⟨op U⟩).toFunctor.obj x).obj.of.obj
      ∃ σ : B.curve ≅ B.curve, σ.hom.hom ≫ B.map =
        B.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act U g).hom := by
    obtain ⟨z,_,hz⟩ := comp j
    obtain ⟨σ,eσ⟩ := sym U x j (g ≫ z.hom.hom)
    exact ⟨σ,eσ.trans (congrArg (fun h => _ ≫ h) ((actC U g).trans (hz U g)).symm)⟩
  obtain ⟨α,lift,projdata⟩ := bigJFixed_matching_symmetry F Y f T fixC u d k β X
    p q matching arms part lab ha hu hv full
  refine ⟨c,hc,α,?_,projdata⟩
  intro U x V π g
  obtain ⟨σ,eσ⟩ := lift U x V π g
  exact ⟨σ,eσ.trans (congrArg (fun h => _ ≫ h) (actC V g))⟩
end HodgeAtoms
