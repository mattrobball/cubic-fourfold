module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mark_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_range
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

/-- Marked evaluation on a component fixed after an isogeny factors through
a smooth projective target fixed by the original complex torus. -/
theorem bigJFixed_arm_fixed_target (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (hT : IsSplitTorusOver T)
    (ρ : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b})
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (m : Fin n) :
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
    ∀ {L : StackOver S}
    (p : StackOver.Hom L (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver)
    {c : ConnectedComponents (StackPoints L.X)}
    (D : FixedComponentLocalizationInclusion
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) p c),
    let φ := cmp D.component (cmp p (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m))
    ∃ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
      (b : StackOver.Hom (OnBase D.stack) (schemeOverStack F.over)),
      (∀ (t : ℂˣ) (v : ComplexPoint F.over), t • Point.map i v = Point.map i v) ∧
      ∀ V z, (pt(b,V).obj z).down.as ≫ i.left = (pt(φ,V).obj z).down.as := by
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
  intro L p c D φ
  obtain ⟨F,i,b,fix,fac⟩ := bigJFixed_mark_target Y hT n β m p D
  refine ⟨F,i,b,?_,fac⟩
  intro t v
  refine bigJFixed_lift_torus Y.over ρ.val ρ.property (Point.map i v) ?_ t
  intro w
  change (T).X ◁ i ≫ ModObj.smul (M := (T).X) (X := Y.over) =
    CartesianMonoidalCategory.snd (T).X F.over ≫ i at fix
  have eq := congrArg (fun h => CartesianMonoidalCategory.lift w v ≫ h) fix
  simp only [CartesianMonoidalCategory.lift_whiskerLeft_assoc,
    CartesianMonoidalCategory.lift_snd_assoc] at eq
  exact eq
end HodgeAtoms
