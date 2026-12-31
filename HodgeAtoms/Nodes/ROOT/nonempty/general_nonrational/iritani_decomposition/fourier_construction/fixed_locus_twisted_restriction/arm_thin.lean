module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_pull
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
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
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option backward.isDefEq.respectTransparency false
/-- The output of an arm selected by its moving cap is isolated in the inverse image
of the centre after every complex specialization of the matching projection. -/
theorem bigJFixed_arm_thin :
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
      (¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
          Q.action X.action I.equivariant).left L) 1)) →
    let f := I.component.left.vcomp (p.left.vcomp (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') j).left)
    ∀ b₀ : StackOver.Hom (OnBase I.stack)
      (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj F₀.over)),
    (∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (OnBase I.stack).X.toSchPseudofunctor.obj V),
      ((StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i₀)).left.app V).toFunctor.obj
        ((b₀.left.app V).toFunctor.obj z) = (f.app V).toFunctor.obj z) →
    ∀ (B : FppfSliceStack S) (a : StackOver.Hom (OnBase B) (OnBase I.stack))
      (U : Over S) (x : B.val.obj ⟨op U⟩) (v : Over.mk (𝟙 S) ⟶ U),
    let π := sliceMapOfStackOverHom (F := B) (H := X.stack) (cmp (cmp a I.component) p)
    let A := (markedMapPull Y.over.hom n v).obj (((π.app ⟨op U⟩).toFunctor.obj x).obj)
    let z := A.of.obj.curve.marking j (IsLocalRing.closedPoint ℂ)
    connectedComponentIn ((A.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z} := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have test := bigJFixed_arm_selected Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro hT n β j X Z p c I Q L hL hn f b₀ hb B a U x v π A z
  let θ := sliceMapOfStackOverHom (F := B) (H := I.stack) a
  let y := (θ.app ⟨op U⟩).toFunctor.obj x
  let w := (I.stack.val.map v.op.toLoc).toFunctor.obj y
  let J := inclFibre (F := X.stack.val) U.left U.hom
  let K := inclFibre (F := I.stack.val) U.left U.hom
  let M := inclFibre (F := B.val) U.left U.hom
  have eq : (a.left.app ⟨op U.left⟩).toFunctor.obj (M.obj x) = K.obj y := by
    rw [← sliceMapExtension_app (F := B) (H := I.stack) a U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq θ U.left U.hom) x
  let φ := cmp (cmp a I.component) p
  have fact : (φ.left.app ⟨op U.left⟩).toFunctor.obj (M.obj x) =
      J.obj ((π.app ⟨op U⟩).toFunctor.obj x) := by
    rw [← sliceMapExtension_app (F := B) (H := X.stack) φ U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq π U.left U.hom) x
  let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op U)
  let t := (I.equivariant.app ⟨q⟩).toFunctor.obj y
  obtain ⟨h⟩ := fixedComponent_evaluation_hom X p I (W := X.toStackOver.X)
    (𝟙 _) U.left U.hom y t HEq.rfl
  let E := ((cmp I.component p).left.app ⟨op U.left⟩).toFunctor
  let g : J.obj t ⟶ E.obj (K.obj y) := h
  let h₀ : t ⟶ (π.app ⟨op U⟩).toFunctor.obj x := J.preimage
    (g ≫ eqToHom ((congrArg E.obj eq.symm).trans fact))
  have aux {D D' : MarkedMapObject Y.over.hom U.hom n} (r : D ⟶ D') : D ≅ D' := asIso r
  obtain ⟨l⟩ := bigJFixed_family_pull 1 Y hT n β I y v
  refine (test hT n β j I L hL w A (l ≪≫ (markedMapPull Y.over.hom n v).mapIso
    (aux h₀.hom))).mpr ⟨hn,?_⟩
  let o := (inclFibre (F := I.stack.val) S (𝟙 S)).obj w
  have e := hb ⟨op S⟩ o
  rw [StackOver.ofAlgSpaceMap_left] at e
  exact ⟨((b₀.left.app ⟨op S⟩).toFunctor.obj o).down.as,
    congrArg (fun t : ULift.{1} (Discrete (S ⟶ Y.scheme)) => t.down.as) e⟩
end HodgeAtoms
