module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_objects.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_shape.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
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


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open CategoryTheory.Limits
open scoped Bicategory
set_option cleanup.letToHave false
open MonoidalCategory CartesianMonoidalCategory IsLocalRing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
-- At implicit transparency rw [heq] fails on the central marking, where
-- the projected stable-map family and the zeroth Fin.cons component coincide.
set_option backward.isDefEq.respectTransparency false in
/-- Retain the natural family of inclusions behind the geometric support witness. -/
theorem bigJFixed_ordered_natural_support :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (f : F.over ⟶ Y.over) [IsClosedImmersion f.left],
        IsTorusFixedComponent Y F f →
    ∀ (hT : IsSplitTorusOver T)
      (_fixed : f ∈ (fixedPointFunctor (T).X Y.over).obj (op F.over))
    {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : Fin n → (T ⟶ T)) (_hρ : ∀ j, TauCeti.GroupScheme.IsIsogeny (ρ j))
    (rho0 : T ⟶ T) (_hrho0 : TauCeti.GroupScheme.IsIsogeny rho0)
    (d₀ : effectiveNumericalCurveClasses F.over.hom)
    (d₁ : Fin m → effectiveNumericalCurveClasses Y.over.hom),
    d ∈ representedStableMapHomologyClasses F.over d₀ →
    (∀ j, β j ∈ representedStableMapHomologyClasses Y.over (d₁ (u j))) →
    (∀ w, w ∉ Set.range u → d₁ w = 0) →
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    (∀ i, i ∉ Set.range u → (marks i).card = 1) →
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
    (∀ j, letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      let H := Z j
      let Q := trivialEquivariantDMStack (I j).stack (I j).isDM 1
      ∃ M : StackFiniteLocallyFreeModule (stackActionQuotient T H.stack H.action).X,
      IsStableMapQuotientMarkedLine Y T hT (k j+1) (β j) (𝟙 T) (Fin.last _) M ∧
      ¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T Q.stack H.stack
          Q.action H.action (I j).equivariant).left M) 1)) →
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
    ∀ totalClass : IntegralSingularHomology 2 (ComplexPoint Y.over),
    (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = totalClass →
    let h := h₀+1
    let P := degreeStableMapProperty Y h totalClass
    let _hYY := degreeStableMapProperty_isClosed Y h totalClass
    letI := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
    let ambient := stableMapEquivariantChowStack Y T hT h totalClass (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData ambient.stack ambient.action)
      (J : ∀ c, FixedComponentLocalizationInclusion ambient R.toOriginalOver c),
    ∃ (α : X.val ⟶ P.fullsubcategory) (ψ : StackOver.Hom (OnBase X) R.stackOver),
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp R.toOriginalOver.left)
      (StackOver.ofSliceMap X.property.1 ambient.stack.property.1 X.property.2 ambient.stack.property.2 α).left) ∧
    let point := Over.mk (𝟙 S)
    let q₀ := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op point)
    (∀ (c : ConnectedComponents (StackPoints R.stackOver.X))
      (x : (OnBase X).X.toSchPseudofunctor.obj ⟨op S⟩), (OnBase X).str x = 𝟙 S →
      (∀ v : S, ConnectedComponents.mk (show StackPoints R.stackOver.X from
        stackPointsMap ψ.left (StackPoints.ofObj x v)) = c) →
      ∃ w : (J c).stack.val.obj ⟨op point⟩,
        IsBigJFixedShape Y F f (((J c).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj ⟨m,d₀,σ,d₁⟩) ∧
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
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
    let Q := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Q l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    let proj : ∀ l, X.val ⟶ (Q l).fullsubcategory :=
      Fin.cons (α := fun l => X.val ⟶ (Q l).fullsubcategory) p q
    let L := fun i => Pseudofunctor.CoGrothendieck.map (proj i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    ∃ b₀ : ∀ x i, (pieces x i).curve.total ⟶ (G x).of.obj.curve.total,
      (∀ x i, HEq (a x i) (b₀ x i)) ∧
      ∀ {x y} (h : x ⟶ y) i, b₀ x i ≫
        markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.map α).map h) = r h i ≫ b₀ y i := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F f hi hfix hT fixed n m h₀ u σ d β ρ hρ rho0 hrho0 d₀ d₁ hd hβ zero marks k free
    Z ev i L r c I moving B b hb hF C a D X e equiv p q totalClass eq
  have thin (x : X.val.CoGrothendieck) (v : Over.mk (𝟙 S) ⟶ x.base) (j : Fin n) :=
    let t := moving j
    bigJFixed_arm_thin Y F f hfix ⟨ρ j,hρ j⟩ hT (k j+1) (β j) (Fin.last _) (I j)
      t.choose t.choose_spec.1 t.choose_spec.2 (b j) (hb j) X (cmp e (D.2.2 j)) x.base x.fiber v
  have gl := bigJFixed_ordered_gluing F Y hT f fixed u σ d β ρ hρ rho0 hrho0 free I b hb X e equiv
  let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
  let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
  let N : Fin (n+1) → ℕ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
  let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
  let ds := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (inc i)) (δ i)
  have total : ∑ i : Fin (n+1), ds i = totalClass := by
    rw [← eq,Fin.sum_univ_succ]
    apply congrArg₂ (· + ·) rfl
    refine Finset.sum_congr rfl fun j _ => ?_
    change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (𝟙 Y.over))
      (β j) = β j
    rw [complexAnalytification.map_id, IntegralKronecker.integralHomologyMap_id]
    rfl
  clear eq
  subst totalClass
  intro h P hYY
  let := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
  intro ambient R J
  obtain ⟨α,ψ,hψ,part,lab,ho,hm,ha,b₀,hb₀⟩ := gl R
  have inclNat := @hb₀.1
  have nat := @hb₀.2.1
  have families := hb₀.2.2.2.1
  have uniq := hb₀.2.2.2.2
  choose A g hg using families
  have isolated (x : X.val.CoGrothendieck) (v : Over.mk (𝟙 S) ⟶ x.base) (j : Fin n) :
      let M := (markedMapPull Y.over.hom (k j+1) v).obj (A x j.succ)
      let z := M.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
      connectedComponentIn ((M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range f.left) z = {z} := by
    rw [(hg x).2.1 j]
    exact thin x v j
  have heq (z : X.val.CoGrothendieck) (j : Fin n) :
      (A z 0).of.obj.curve.marking (u j).castSucc ≫ g z 0 =
      ((Pseudofunctor.CoGrothendieck.map p).obj z).fiber.obj.of.obj.curve.marking (u j).castSucc ≫ b₀ z 0 := by
    have h₁ := (hg z).1
    have h₂ := (hg z).2.2.1 0
    congr 1
    · rw [h₁]
    · rw [h₁]
  refine ⟨α,ψ,hψ,?_,A,g,?_,?_,?_,b₀,fun x => (hg x).2.2.1,inclNat⟩
  · apply bigJFixed_matching_component Y F f hT h₀ _ R J X α ψ hψ ⟨m,d₀,σ,d₁⟩
    intro y
    let point := Over.mk (𝟙 S)
    let x := (Pseudofunctor.CoGrothendieck.ι X.val point).obj y
    have hx := hg x
    have data := hx.2.2.2
    refine bigJFixed_ordered_shape Y F f u σ d₀ d₁ free zero _ (A x) (g x)
      ⟨part,lab,ho,hm,ha,data.1,data.2.1,data.2.2.1,data.2.2.2.1,
        data.2.2.2.2.1,data.2.2.2.2.2.1,data.2.2.2.2.2.2,isolated x (𝟙 point)⟩ ?_ ?_
    · rw [hx.1]
      exact ⟨d,hd,degreeStableMapProperty_degree ((p.app ⟨op point⟩).toFunctor.obj y).property⟩
    · intro j
      rw [hx.2.1 j]
      exact ⟨β j,hβ j,degreeStableMapProperty_degree (((q j).app ⟨op point⟩).toFunctor.obj y).property⟩
  · intro x
    have hx := hg x
    have data := hx.2.2.2
    exact ⟨hx.1,hx.2.1,part,lab,ho,hm,ha,data.1,data.2.1,data.2.2.1,data.2.2.2.1,
        data.2.2.2.2.1,data.2.2.2.2.2.1,data.2.2.2.2.2.2,isolated x⟩
  · intro x y h j
    rw [heq,heq]
    exact nat h j
  · intro U x y incl F' node g' hn
    have heq (z : X.val.obj ⟨op U⟩) (w : Fin n) :
        node z w = (((p.app ⟨op U⟩).toFunctor.obj z).obj.of.obj.curve.marking (u w).castSucc ≫
          b₀ (incl.obj z) 0) := by
      exact heq (incl.obj z) w
    apply uniq U x y g'
    intro w z
    have hh := hn w z
    rw [heq,heq] at hh
    exact hh

/-- The same ordered family realizes the matching objects and the prescribed geometric
support, with natural inclusions of all components over arbitrary arrows. -/
theorem bigJFixed_ordered_matching_support :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (f : F.over ⟶ Y.over) [IsClosedImmersion f.left],
        IsTorusFixedComponent Y F f →
    ∀ (hT : IsSplitTorusOver T)
      (_fixed : f ∈ (fixedPointFunctor (T).X Y.over).obj (op F.over))
    {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : Fin n → (T ⟶ T)) (_hρ : ∀ j, TauCeti.GroupScheme.IsIsogeny (ρ j))
    (rho0 : T ⟶ T) (_hrho0 : TauCeti.GroupScheme.IsIsogeny rho0)
    (d₀ : effectiveNumericalCurveClasses F.over.hom)
    (d₁ : Fin m → effectiveNumericalCurveClasses Y.over.hom),
    d ∈ representedStableMapHomologyClasses F.over d₀ →
    (∀ j, β j ∈ representedStableMapHomologyClasses Y.over (d₁ (u j))) →
    (∀ w, w ∉ Set.range u → d₁ w = 0) →
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    (∀ i, i ∉ Set.range u → (marks i).card = 1) →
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
    (∀ j, letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      let H := Z j
      let Q := trivialEquivariantDMStack (I j).stack (I j).isDM 1
      ∃ M : StackFiniteLocallyFreeModule (stackActionQuotient T H.stack H.action).X,
      IsStableMapQuotientMarkedLine Y T hT (k j+1) (β j) (𝟙 T) (Fin.last _) M ∧
      ¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T Q.stack H.stack
          Q.action H.action (I j).equivariant).left M) 1)) →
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
    let point := Over.mk (𝟙 S)
    ∀ tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) (k j+1) → Prop,
    (∀ j y, tag j ((((q j).app ⟨op point⟩).toFunctor.obj y).obj)) →
    ∀ totalClass : IntegralSingularHomology 2 (ComplexPoint Y.over),
    (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = totalClass →
    let h := h₀+1
    let P := degreeStableMapProperty Y h totalClass
    let _hYY := degreeStableMapProperty_isClosed Y h totalClass
    letI := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
    let ambient := stableMapEquivariantChowStack Y T hT h totalClass (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData ambient.stack ambient.action)
      (J : ∀ c, FixedComponentLocalizationInclusion ambient R.toOriginalOver c),
    ∃ (α : X.val ⟶ P.fullsubcategory) (ψ : StackOver.Hom (OnBase X) R.stackOver),
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp R.toOriginalOver.left)
      (StackOver.ofSliceMap X.property.1 ambient.stack.property.1 X.property.2 ambient.stack.property.2 α).left) ∧
    let point := Over.mk (𝟙 S)
    let q₀ := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op point)
    (∀ (c : ConnectedComponents (StackPoints R.stackOver.X))
      (x : (OnBase X).X.toSchPseudofunctor.obj ⟨op S⟩), (OnBase X).str x = 𝟙 S →
      (∀ v : S, ConnectedComponents.mk (show StackPoints R.stackOver.X from
        stackPointsMap ψ.left (StackPoints.ofObj x v)) = c) →
      ∃ w : (J c).stack.val.obj ⟨op point⟩,
        IsBigJFixedShape Y F f (((J c).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj ⟨m,d₀,σ,d₁⟩) ∧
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
    (let R := fun j => sliceMapOfStackOverHom (F := (I j).stack) (H := (Z j).stack)
      (cmp (I j).component (r j))
    ∀ (U : Over S) (H : MarkedMapObject F.over.hom U.hom (m+1))
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
    (degreeStableMapProperty F (m+1) d).prop ⟨op U⟩ H →
    (∀ j, ∃ z, Nonempty ((((R j).app ⟨op U⟩).toFunctor.obj z).obj ≅ M j)) →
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
    let proj : ∀ l, X.val ⟶ (Q l).fullsubcategory :=
      Fin.cons (α := fun l => X.val ⟶ (Q l).fullsubcategory) p q
    let L := fun i => Pseudofunctor.CoGrothendieck.map (proj i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    ∃ b₀ : ∀ x i, (pieces x i).curve.total ⟶ (G x).of.obj.curve.total,
      (∀ x i, HEq (a x i) (b₀ x i)) ∧
      ∀ {x y} (h : x ⟶ y) i, b₀ x i ≫
        markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.map α).map h) = r h i ≫ b₀ y i := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F f hi hfix hT fixed n m h₀ u σ d β ρ hρ rho0 hrho0 d₀ d₁ hd hβ zero marks k free
    Z ev i L r c I moving B b hb hF C a D X e equiv p q point tag ht totalClass eq
  have objects := bigJFixed_ordered_objects F Y hT f u d k β ρ I b hb X e equiv
  have support := bigJFixed_ordered_natural_support Y F f hfix hT fixed u σ d β ρ hρ rho0 hrho0
    d₀ d₁ hd hβ zero free I moving b hb X e equiv totalClass eq
  intro h P hYY
  let := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
  intro ambient R J
  obtain ⟨α,ψ,hψ,geom,A,g,hA,hn,un,nat⟩ := support R J
  have obj := objects A (fun x => (hA x).1) (fun x => (hA x).2.1) tag ht
  exact ⟨α,ψ,hψ,geom,A,g,hA,hn,un,obj.1,obj.2.1,obj.2.2,nat⟩
end HodgeAtoms
