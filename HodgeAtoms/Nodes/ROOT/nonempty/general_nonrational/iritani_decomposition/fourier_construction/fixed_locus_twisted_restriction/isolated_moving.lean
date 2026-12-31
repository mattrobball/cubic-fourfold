module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_nonzero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isolated_branch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
/-- An isolated fixed marking has nonnilpotent localized cotangent cap. -/
theorem bigJFixed_isolated_moving :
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
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∀ (hT : IsSplitTorusOver T') (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (j : Fin n),
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    ∀ {Z : StackOver S} {p : StackOver.Hom Z X.toStackOver}
      {c : ConnectedComponents (StackPoints Z.X)} (I : FixedComponentLocalizationInclusion X p c),
    let Q := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
      IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') j L →
    let pt := Over.mk (𝟙 S)
    let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
    let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
      (show MarkedMapObject Y.over.hom (𝟙 S) n from
        ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
    ∀ w : I.stack.val.obj ⟨op pt⟩,
    let ξ := fam w
    let C := ξ.of.obj.curve
    let Z := (ξ.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left
    let x := C.marking j (IsLocalRing.closedPoint ℂ)
    connectedComponentIn Z x = {x} →
      ¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
          Q.action X.action I.equivariant).left L) 1) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have test := fun {n : ℕ} => bigJFixed_isolated_branch Y F₀ i₀ hfix b (n := n)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro hT n β j X Z₀ p c I Q₀ L hL pt q fam w ξ C Z x one hn
  have v := bigJFixed_trivial_nonzero I.stack I.isDM
    (bigJFixed_coarse_fixed Y hT n β p I).1 w
  exact test j ξ one (bigJFixed_stationary_mark Y hT n β j I v.choose v.choose_spec L hL hn w)
end HodgeAtoms
