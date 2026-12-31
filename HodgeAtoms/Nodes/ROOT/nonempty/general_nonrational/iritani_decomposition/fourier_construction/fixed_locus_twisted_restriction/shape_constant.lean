module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_shapes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.connected_shapes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.germ_iso
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_mark
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Classical
open Opposite AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- If the output marking is stationary on every complex fibre of a connected fixed component, each ordered shape realized by one object is realized by every object. -/
theorem bigJFixed_shape_constant_geometric :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
      ∀ (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
      let n := m₀ + 1
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
    (∀ w : I.stack.val.obj ⟨op pt⟩,
    let ξ := fam w
    ∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
      (k : Q'.left ⟶ ξ.of.obj.curve.total) (_ : k ≫ ξ.of.obj.curve.toBase = Q'.hom)
      (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range k)
      (f : Q' ⟶ Y.over), k ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
        ∀ (g : Σ k : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin k) ×
          (Fin k → effectiveNumericalCurveClasses Y.over.hom)) (a b : I.stack.val.obj ⟨op pt⟩),
          IsBigJFixedShape Y F₀ i₀ (fam a) g → IsBigJFixedShape Y F₀ i₀ (fam b) g := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix m₀ β n hT b
  have const := bigJFixed_connected_shapes Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X
  let := (torusReparametrizations_isFiltered hT).1
  intro R c I pt q fam stationary g
  let := degreeStableMapProperty_isClosed Y n β
  have : ConnectedSpace (StackPoints (StackOver.ofSlice I.stack.val I.stack.property.1
      I.stack.property.2).X) := fixedComponent_connectedSpace I.component.left c I.isComponent
  let P (a : I.stack.val.obj ⟨op pt⟩) := IsBigJFixedShape Y F₀ i₀ (fam a) g
  refine bigJFixed_slice_constant I.stack.val I.stack.property.1 I.stack.property.2
    I.isDM.2.2 P ?_ ?_
  · intro a b e
    let f := (I.equivariant.app ⟨q⟩).toFunctor
    exact ⟨bigJFixed_shape_iso Y F₀ i₀ (f.map e.hom).hom g,
      bigJFixed_shape_iso Y F₀ i₀ (f.map e.inv).hom g⟩
  intro D _ _ _ base _ w u v hu
  let U := Over.mk base
  let z := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op U)
  let G : MarkedMapObject Y.over.hom base n := ((I.equivariant.app ⟨z⟩).toFunctor.obj w).obj
  have stable : G.of.obj.IsStableMap := by
    as_aux_lemma =>
      exact stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable (Y := Y)
        (n := n) (β := β) («T» := ⟨op U⟩) (ξ := G)
        ((I.equivariant.app ⟨z⟩).toFunctor.obj w).property)
  have cmp (s : pt ⟶ U) : Nonempty (fam ((I.stack.val.map s.op.toLoc).toFunctor.obj w) ≅
      (markedMapPull Y.over.hom n s).obj G) :=
    bigJFixed_family_pull 1 Y hT n β I w s
  obtain ⟨eu⟩ := cmp u
  obtain ⟨ev⟩ := cmp v
  apply bigJFixed_shape_iso Y F₀ i₀ ev.inv g
  refine const D base m₀ G stable ?_ ?_ u v g (bigJFixed_shape_iso Y F₀ i₀ eu.hom g hu)
  · intro l hl
    apply bigJFixed_component_period 1 Y hT n β I U w
    let f := (yonedaGrp.obj T').map (SemiCartesianMonoidalCategory.toUnit U).op
    obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hl
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,?_⟩
    change (f l) ^ k = 1
    rw [← map_pow,he,map_one]
  · intro s
    obtain ⟨e⟩ := cmp s
    exact bigJFixed_germ_iso Y.over e.inv (Fin.last m₀)
      (stationary _)

/-- Every object on the same fixed component has the same set of ordered shapes. -/
theorem bigJFixed_shape_constant :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
      ∀ (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
      let n := m₀ + 1
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
    let F := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ (x : LocalizedEquivariantChow F), x ≠ 0 →
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
      IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') (Fin.last m₀) L →
      IsNilpotent (localizedEquivariantChernCap F
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' F.stack X.stack
          F.action X.action I.equivariant).left L) 1) →
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
        ∀ (g : Σ k : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin k) ×
          (Fin k → effectiveNumericalCurveClasses Y.over.hom)) (a b : I.stack.val.obj ⟨op pt⟩),
          IsBigJFixedShape Y F₀ i₀ (fam a) g → IsBigJFixedShape Y F₀ i₀ (fam b) g := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix m₀ β n hT b
  have geom := bigJFixed_shape_constant_geometric Y F₀ i₀ hfix m₀ β b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X
  let := (torusReparametrizations_isFiltered hT).1
  intro R c I F x hx L hL hnil
  exact geom R c I (bigJFixed_stationary_mark Y hT n β (Fin.last m₀) I x hx L hL hnil)
end HodgeAtoms
