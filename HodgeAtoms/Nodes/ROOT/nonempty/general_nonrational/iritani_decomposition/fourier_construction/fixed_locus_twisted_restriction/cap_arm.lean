module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_fixed_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
public section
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
open scoped Bicategory
open MonoidalCategory CartesianMonoidalCategory
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


/-- The same inverse-component polynomial evaluates on the full ordered
tower at its arm marks and on the isolated arm with the node insertion. -/
theorem bigJFixed_cap_arm (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (hT : IsSplitTorusOver T)
    (ρ : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b})
    (k : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
    ∀ {B : StackOver S}
      (π₀ : StackOver.Hom B (stableMapEquivariantChowStack Y T hT (k+1) β (𝟙 T)).toStackOver)
      {c : ConnectedComponents (StackPoints B.X)}
      (inc : FixedComponentLocalizationInclusion
        (stableMapEquivariantChowStack Y T hT (k+1) β (𝟙 T)) π₀ c),
    let X := OnBase inc.stack
    let f := fun i : Fin k =>
      cmp inc.component (cmp π₀ (stableMapMarkedEvaluationOver Y T hT (k+1) β (𝟙 T) i.castSucc))
    ∀ (F : SmoothProjectiveComplexVariety) (endpt : StackOver.Hom X Rep(F.over))
      (b : Fin k → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (d : Fin k → ℕ)
      (_ : ∀ i n, n ≠ d i → b i n = 0),
    ∃ (L : SmoothProjectiveComplexVariety) (D : ℕ) (a : L.over ⟶ F.over)
        (p : Fin k → (L.over ⟶ Y.over)) (g : StackOver.Hom X (schemeOverStack L.over))
        (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint L.over) ℂ)),
      Flat a.left ∧ (∃ l, SmoothOfRelativeDimension l a.left) ∧ IsProper a.left ∧ SmoothOfRelativeDimension D L.over.hom ∧
      (∀ V z, (pt(g,V).obj z).down.as ≫ a.left = (pt(endpt,V).obj z).down.as ∧
        ∀ i, (pt(g,V).obj z).down.as ≫ (p i).left = (pt(f i,V).obj z).down.as) ∧
      w.map (ordinaryCohomologyParity (ComplexPoint L.over)).toRingEquiv.toRingHom =
        (-1 : ℂ)^(∑ i, d i) • w ∧
      (∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
        {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
        (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
        (r : StackOver.Hom B Rep(L.over)) (e : Fin k → StackOver.Hom B Rep(Y.over)),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun (Z : Over S) (u : StackOver.Hom B Rep(Z)) =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc u).val).hom
      (∀ i z, (pt(r,⟨op S⟩).obj z).down.as ≫ (p i).left = (pt(e i,⟨op S⟩).obj z).down.as) →
      ∀ (he : ∀ i (t : ℂˣ) (x : A), ev Y.over (e i) (t • x) = t • ev Y.over (e i) x),
        w.map (ordinaryCohomologyPullback ℂ (ev L.over r)).toRingHom =
          (List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over (e i)) (he i) (b i))).prod) ∧
      ∀ (hX : IsSeparatedDMFiniteType X)
        {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
        (hc : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun (Z : Over S) (u : StackOver.Hom X Rep(Z)) =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hc u).val).hom
      ∀ (he : ∀ i (t : ℂˣ) (x : A), ev Y.over (f i) (t • x) = t • ev Y.over (f i) x)
        (y : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        (w * Polynomial.C (ordinaryCohomologyPullback ℂ (Point.continuousMap a) y)).map
          (ordinaryCohomologyPullback ℂ (ev L.over g)).toRingHom =
        (List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (ev Y.over (f i)) (he i) (b i))).prod *
          Polynomial.C (ordinaryCohomologyPullback ℂ (ev F.over endpt) y) := by
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
  intro B π₀ c inc X f F endpt b d hb
  obtain ⟨L,D,a,p,g,w,flat,smooth,proper,dim,hg,par,word⟩ :=
    bigJFixed_arm_target F Y endpt f
      (fun i => bigJFixed_arm_fixed_target Y hT ρ (k+1) β i.castSucc π₀ inc) b d hb
  refine ⟨L,D,a,p,g,w,flat,smooth,proper,dim,hg,par,word,?_⟩
  intro hX M π hc A ev he y
  have hw := word hX π hc g f (fun i z => (hg _ z).2 i) he
  have ha := (bigJFixed_branch_endpoint hX π hc a endpt).2 g (fun z => (hg _ z).1)
  rw [Polynomial.map_mul, hw, Polynomial.map_C]
  change _ = _ * Polynomial.C (ordinaryCohomologyPullback ℂ (ev F.over endpt) y)
  have eq : ev F.over endpt = (Point.continuousMap a).comp (ev L.over g) := ha
  rw [eq, ordinaryCohomologyPullback_comp]
  rfl

end HodgeAtoms
