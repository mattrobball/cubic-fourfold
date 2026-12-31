module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_fixed_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_lift_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_tower_arrows
public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

set_option backward.isDefEq.respectTransparency false
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open CategoryTheory.Limits
open scoped Bicategory
set_option cleanup.letToHave false
/-- The fixed projection of the matching tower has the prescribed glued
family on the nose and has unique lifts of ordered arrows on every test. -/
theorem bigJFixed_ordered_projection
    (F Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    (f : F.over ⟶ Y.over) [IsClosedImmersion f.left]
    (fixed : f ∈ (fixedPointFunctor (T).X Y.over).obj (op F.over))
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : Fin n → (T ⟶ T)) (hρ : ∀ j, TauCeti.GroupScheme.IsIsogeny (ρ j))
    (rho0 : T ⟶ T) (hrho0 : TauCeti.GroupScheme.IsIsogeny rho0) :
    let Z := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      stableMapEquivariantChowStack Y T hT (k j+1) (β j) (𝟙 T)
    let ev := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      stableMapMarkedEvaluationOver Y T hT (k j+1) (β j) (𝟙 T) (Fin.last (k j))
    let i := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)
    ∀ {L : Fin n → StackOver S} {r : ∀ j, StackOver.Hom (L j) (Z j).toStackOver}
      {c : ∀ j, ConnectedComponents (StackPoints (L j).X)}
      (I : ∀ j, FixedComponentLocalizationInclusion (Z j) (r j) (c j)),
    let B := fun j => OnBase (I j).stack
    ∀ b : ∀ j, StackOver.Hom (B j) (Rep(F.over)),
    (∀ j (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (B j).X.toSchPseudofunctor.obj V),
      pt(i,V).obj (pt(b j,V).obj z) =
        pt(ev j,V).obj (pt(r j,V).obj (pt((I j).component,V).obj z))) →
    let _hF := degreeStableMapProperty_isClosed F (m+1) d
    let C : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let a := fun j => (sliceStackMapToScheme (X := C) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) d (u j).castSucc)).val
    let D := bigJFixedOrderedMatching (C := OnBase C) (F := Rep(F.over)) B a b
    ∀ (X : FppfSliceStack S) (e : StackOver.Hom (OnBase X) D.1),
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (OnBase X).X) (Y := D.1.X) e.left →
    let p := sliceMapOfStackOverHom (F := X) (H := C) (cmp e D.2.1)
    let q := fun j => sliceMapOfStackOverHom (F := X)
      (H := (Z j).stack)
      (cmp (cmp (cmp e (D.2.2 j)) (I j).component) (r j))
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
    let P := degreeStableMapProperty Y h (∑ i : Fin (n+1), ds i)
    let _hYY := degreeStableMapProperty_isClosed Y h (∑ i : Fin (n+1), ds i)
    letI := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
    let ambient := stableMapEquivariantChowStack Y T hT h (∑ i : Fin (n+1), ds i) (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData ambient.stack ambient.action,
    ∃ (α : X.val ⟶ P.fullsubcategory) (ψ : StackOver.Hom (OnBase X) R.stackOver),
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp R.toOriginalOver.left)
      (StackOver.ofSliceMap X.property.1 ambient.stack.property.1 X.property.2 ambient.stack.property.2 α).left) ∧
    let J := Pseudofunctor.CoGrothendieck.map α
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∃ b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b x i ≫ markedMapTotalCurveMap P (J.map h) = r h i ≫ b y i) ∧
      (∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (pieces x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (pieces x i).map ≫ pullback.fst _ _ ≫ (inc i).left) ∧
        (∀ w, (pieces x 0).curve.marking (slots w) ≫ b x 0 =
          (pieces x w.succ).curve.marking (tips w) ≫ b x w.succ) ∧
        (∀ j, (pieces x (part j)).curve.marking (lab j) ≫ b x (part j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (pieces x i).curve.total ⟶ Z),
        (∀ w, (pieces x 0).curve.marking (slots w) ≫ f 0 =
          (pieces x w.succ).curve.marking (tips w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i) ∧
      ∀ (U : Over S) (x y : X.val.obj ⟨op U⟩),
      let incl := Pseudofunctor.CoGrothendieck.ι X.val U
      let F' := (α.app ⟨op U⟩).toFunctor
      let node := fun z w => (pieces (incl.obj z) 0).curve.marking (slots w) ≫ b (incl.obj z) 0
      ∀ g : F'.obj x ⟶ F'.obj y,
      (∀ w (z : U.left), (node x w ≫ g.hom.iso.hom.hom.curve.hom) z = node y w z) →
      ∃! h : x ⟶ y, F'.map h = g := by
  intro Z ev i L₀ r₀ c₀ I B b hb hF C a D X e equiv p q W inc N δ Q hQQ proj slots tips
    h part lab ha hu hv full L pieces r ds P hYY
  have glue := bigJFixed_tower_fixed_map F Y hT f fixed u d k β ρ hρ rho0 hrho0 I b hb X e part lab ha hu hv full
  have ar := bigJFixed_fixed_tower_arrows F Y hT u d k β ρ I b X e equiv
  let := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
  intro ambient R
  have cl : ∀ j, IsClosedImmersion (inc j).left := by
    intro j
    cases j using Fin.cases with
    | zero => exact inferInstanceAs (IsClosedImmersion f.left)
    | succ j => exact inferInstanceAs (IsClosedImmersion (𝟙 Y.scheme))
  obtain ⟨α,ψ,hψ,M,b₀,t,tid,tc,iso,eb,ht,gl⟩ :=
    glue R
  obtain ⟨j,hj,gl'⟩ := bigJFixed_projected_pieces Y X.val W inc δ slots tips part lab
    (∑ i : Fin (n+1), ds i) proj α M b₀ t tid tc iso eb ht gl
  refine ⟨α,ψ,hψ,j,hj,gl',?_⟩
  have out : Fin.last m ∉ Set.range slots := by
    rintro ⟨w,hw⟩
    exact Fin.castSucc_ne_last (u w) hw
  intro U x y
  exact bigJFixed_slice_lift_unique Y X.val W inc δ slots tips part lab
    (∑ i : Fin (n+1), ds i) proj α j hj gl' full (Fin.last m) out U x y
    (ar U x y)
end HodgeAtoms
