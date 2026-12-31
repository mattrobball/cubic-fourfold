module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_realization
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

/-- A connected power-symmetric arm with isolated attaching mark has a
single admissible inverse label. The component realizes the entire family
and its label agrees with every geometric fibre. -/
theorem bigJFixed_arm_label :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    ∀ (hT : IsSplitTorusOver T') (k : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom),
    let J := ↥(representedStableMapNumericalFiber Y d)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : J → {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun j : J =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T' hT (k+1) j.val.2 (𝟙 T')
    ∀ R : ∀ j, ReparametrizedHomotopyFixedData (Z j).stack (Z j).action,
    let K := fun j => ConnectedComponents (StackPoints (R j).stackOver.X)
    ∀ [∀ j, Fintype (K j)] (inc : ∀ j c, FixedComponentLocalizationInclusion (Z j)
        (R j).toOriginalOver c) (nil : ∀ j, K j → Prop),
    (∀ j, letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
          let X := Z j
          ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X,
            IsStableMapQuotientMarkedLine Y T' hT (k+1) j.val.2 (𝟙 T') (Fin.last k) L ∧
            ∀ c, let Q := trivialEquivariantDMStack (inc j c).stack (inc j c).isDM 1
                 nil j c ↔ IsNilpotent (localizedEquivariantChernCap Q
                   (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
                     Q.action X.action (inc j c).equivariant).left L) 1)) →
    let ok := fun j c =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
      let f := (inc j c).component.left.vcomp ((R j).toOriginalOver.left.vcomp
        (stableMapMarkedEvaluationOver Y T' hT (k+1) j.val.2 (𝟙 T') (Fin.last k)).left)
      ¬ nil j c ∧ ∃ (x : (OnBase (inc j c).stack).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F₀.scheme),
        p ≫ i₀.left = ((f.app ⟨op S⟩).toFunctor.obj x).down.as
    let e := fun j => (Fintype.equivFin (K j)).symm
    let U := Σ j, {a : Fin (Fintype.card (K j)) // ok j (e j a)}
    let I := fun x : U => inc x.1 (e x.1 x.2.val)
    let pt := Over.mk (𝟙 S)
    let arm := fun (x : U) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (I x).stack)) =>
      ((sliceMapOfStackOverHom (F := B) (H := (Z x.1).stack)
        (cmp (cmp p (I x).component) (R x.1).toOriginalOver)).app ⟨op pt⟩).toFunctor
    let M := MarkedMapObject Y.over.hom (𝟙 S) (k+1)
    ∀ tag : U → M → Prop,
    (∀ x B p z, tag x (((arm x B p).obj z).obj)) →
    ∀ (V : Over S) [ConnectedSpace V.left] [IsNoetherian V.left]
      (v : pt ⟶ V) (B : MarkedMapObject Y.over.hom V.hom (k+1)),
    B.of.obj.IsStableMap →
    (letI := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
     BigJFixedPowerSymmetry (TargetPresheafAction.ofModObj T' Y.over) B) →
    (let A := (markedMapPull Y.over.hom (k+1) v).obj B
     let z := A.of.obj.curve.marking (Fin.last k) (IsLocalRing.closedPoint ℂ)
     connectedComponentIn ((A.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z}) →
    (∃ β ∈ representedStableMapHomologyClasses Y.over d,
      markedMapDescendedDegreeOpen Y.structureMap (k+1) V B β = ⊤) →
    ∃ x : U,
      (∃ y : (I x).stack.val.obj ⟨op V⟩,
        Nonempty ((((sliceMapOfStackOverHom (F := (I x).stack) (H := (Z x.1).stack)
          (cmp (I x).component (R x.1).toOriginalOver)).app ⟨op V⟩).toFunctor.obj y).obj ≅ B)) ∧
      ∀ p : pt ⟶ V, ∃ a, tag x a ∧ Nonempty ((markedMapPull Y.over.hom (k+1) p).obj B ≅ a) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b hT k d J
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K ft inc nil good ok e U I pt arm M tag proj V _ _ v B st power thin deg
  obtain ⟨β,hβ,hB⟩ := deg
  let j : J := ⟨(d,β),(mem_representedStableMapNumericalFiber Y d _).mpr ⟨hβ,rfl⟩⟩
  obtain ⟨c,y,iso,fib⟩ := bigJFixed_arm_component Y hT (k+1) j.val.2 V B st hB b (ρ j) power (R j) (inc j)
  have hc : ok j c := by
    obtain ⟨L,hL,hn⟩ := good j
    obtain ⟨u⟩ := fib v
    let w := ((inc j c).stack.val.map v.op.toLoc).toFunctor.obj y
    obtain ⟨non,p,hp⟩ := (bigJFixed_arm_selected Y F₀ i₀ hfix (ρ j) hT (k+1) j.val.2
      (Fin.last k) (inc j c) L hL w _ u).mp thin
    exact ⟨fun h => non ((hn c).mp h),_,p,hp⟩
  obtain ⟨r,hr⟩ := (e j).surjective c
  subst c
  let x : U := ⟨j,r,hc⟩
  refine ⟨x,⟨y,iso⟩,?_⟩
  intro p
  let w := ((I x).stack.val.map p.op.toLoc).toFunctor.obj y
  obtain ⟨u⟩ := fib p
  let := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
  obtain ⟨h⟩ := bigJFixed_component_family Y hT (k+1) j.val.2 (I x) pt w
  refine ⟨_,?_,⟨u.symm ≪≫ h⟩⟩
  have g := proj x (I x).stack (𝟙 (OnBase (I x).stack).toOver) w
  dsimp only [arm] at g
  rw [Category.id_comp] at g
  exact g
end HodgeAtoms
