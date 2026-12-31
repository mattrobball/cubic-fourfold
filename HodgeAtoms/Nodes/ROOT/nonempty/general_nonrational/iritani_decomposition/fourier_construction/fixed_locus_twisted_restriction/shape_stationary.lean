module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_selected.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_nonzero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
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
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false
/-- A shape at one complex point forces stationarity of the output on every
fibre of the component, independently of the chosen localized cycle. -/
theorem bigJFixed_shape_stationary :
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
    ∀ (hT : IsSplitTorusOver T') (m : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
    let n := m+1
    let j := Fin.last m
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    ∀ {Z : StackOver S} {p : StackOver.Hom Z X.toStackOver}
      {c : ConnectedComponents (StackPoints Z.X)} (I : FixedComponentLocalizationInclusion X p c),
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
      IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') j L →
    let pt := Over.mk (𝟙 S)
    let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
    let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
      (show MarkedMapObject Y.over.hom (𝟙 S) n from
        ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
    ∀ w : I.stack.val.obj ⟨op pt⟩,
    ∀ g : Σ t, effectiveNumericalCurveClasses F₀.over.hom × (Fin m → Fin t) ×
        (Fin t → effectiveNumericalCurveClasses Y.over.hom),
    IsBigJFixedShape Y F₀ i₀ (fam w) g →
    ∀ w : I.stack.val.obj ⟨op pt⟩,
    let ξ := fam w
    ∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
      (k : Q'.left ⟶ ξ.of.obj.curve.total) (_ : k ≫ ξ.of.obj.curve.toBase = Q'.hom)
      (_ : ξ.of.obj.curve.marking j (IsLocalRing.closedPoint ℂ) ∈ Set.range k)
      (f : Q' ⟶ Y.over), k ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q') := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have sel := bigJFixed_shape_selected Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro hT m β n j X Z p c I L hL pt q fam w g h
  obtain ⟨proper,M,π,hc,_⟩ := bigJFixed_coarse_fixed Y hT n β p I
  obtain ⟨x,hx⟩ := bigJFixed_trivial_nonzero I.stack I.isDM proper w
  exact bigJFixed_stationary_mark Y hT n β j I x hx L hL
    (sel hT m β I L hL w g h M π hc).1
end HodgeAtoms
