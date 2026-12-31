module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing_data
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
/-- A matching slice carries an ordered gluing with its actual projection to
the fixed stack. The projected components have the indicated shape. -/
theorem bigJFixed_ordered_projection_data :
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
    let armMap := fun j => sliceMapOfStackOverHom (F := (I j).stack) (H := (Z j).stack)
      (cmp (I j).component (r j))
    let lift := fun (U : Over S) j (B : MarkedMapObject Y.over.hom U.hom (k j+1)) =>
      ∃ z, Nonempty ((((armMap j).app ⟨op U⟩).toFunctor.obj z).obj ≅ B)
    bigJFixed_isOrderedGluing f u σ d β totalClass X p q α tag lift := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F f hi hfix hT fixed n m h₀ u σ d β ρ hρ rho0 hrho0 d₀ d₁ hd hβ zero marks k free
    Z ev i L r c I moving B b hb hF C a D X e equiv p q point tag ht totalClass eq
  have S₀ := bigJFixed_ordered_matching_support Y F f hfix hT fixed u σ d β ρ hρ rho0 hrho0
    d₀ d₁ hd hβ zero free (L := L) (r := r) (c := c) I moving b hb X e equiv tag ht totalClass eq
  intro h P hYY
  let := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
  intro ambient R J
  have result := S₀ R J
  refine result.imp fun α hα => hα.imp fun ψ H => ⟨H.1,H.2.1,?_⟩
  intro armMap lift
  refine (bigJFixed_isOrderedGluing_iff f u σ d β totalClass X p q α tag lift).mpr ?_
  have data := H.2.2
  extract_lets -descend at data
  refine data.imp fun A ha => ha.imp fun g G => ?_
  refine ⟨G.1,G.2.1,G.2.2.1,G.2.2.2.1,G.2.2.2.2.1,G.2.2.2.2.2.1,?_⟩
  have nat := G.2.2.2.2.2.2
  extract_lets -descend W δ Q hQQ proj at nat
  exact ⟨proj,HEq.rfl,fun _ => HEq.rfl,nat⟩

end HodgeAtoms
