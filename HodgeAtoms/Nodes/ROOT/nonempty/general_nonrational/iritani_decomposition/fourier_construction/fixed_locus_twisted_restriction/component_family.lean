module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_unique_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)


open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The family determined by the equivariant inclusion agrees with the
slice family used by the component projection on arbitrary test schemes. -/
theorem bigJFixed_component_family (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ {L : StackOver S} {ev : StackOver.Hom L X.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X ev c)
      (U : Over S) (z : I.stack.val.obj ⟨op U⟩),
    let q := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let a := (I.equivariant.app ⟨q⟩).toFunctor.obj z
    let b := sliceMapOfStackOverHom (F := I.stack) (H := X.stack) (cmp I.component ev)
    Nonempty (a.obj ≅ ((b.app ⟨op U⟩).toFunctor.obj z).obj) := by
  intro X L ev c I U z q a b
  let J := inclFibre (F := X.stack.val) U.left U.hom
  let w := (inclFibre (F := I.stack.val) U.left U.hom).obj z
  let φ := cmp I.component ev
  have fact : (φ.left.app ⟨op U.left⟩).toFunctor.obj w =
      J.obj ((b.app ⟨op U⟩).toFunctor.obj z) := by
    rw [← sliceMapExtension_app (F := I.stack) (H := X.stack) φ U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq b U.left U.hom) z
  obtain ⟨f⟩ := fixedComponent_evaluation_hom X ev I (W := X.toStackOver.X)
    (𝟙 _) U.left U.hom z a HEq.rfl
  let g : J.obj a ⟶ (φ.left.app ⟨op U.left⟩).toFunctor.obj w := f
  let h : a ⟶ (b.app ⟨op U⟩).toFunctor.obj z := J.preimage (g ≫ eqToHom fact)
  have aux {A B : MarkedMapObject Y.over.hom U.hom n} (p : A ⟶ B) : Nonempty (A ≅ B) :=
    ⟨asIso p⟩
  exact aux h.hom
end HodgeAtoms
