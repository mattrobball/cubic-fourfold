module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
set_option backward.isDefEq.respectTransparency false

/-- The actual projection through a fixed component in a matching
tower carries pointed symmetries for arbitrary torus sections. -/
theorem bigJFixed_branch_symmetry (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T(r)) [ModObj T(r).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T(r) hT n β (𝟙 T(r))
    ∀ {L : StackOver S} {ev : StackOver.Hom L X.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X ev c)
      (Z : FppfSliceStack S) (p : StackOver.Hom (OnBase Z) (OnBase I.stack))
      (U : Over S) (x : Z.val.obj ⟨op U⟩) (g : U ⟶ T(r).X),
    let q := sliceMapOfStackOverHom (F := Z) (H := X.stack) (cmp (cmp p I.component) ev)
    let G := ((q.app ⟨op U⟩).toFunctor.obj x).obj.of.obj
    ∃ e : G.curve ≅ G.curve,
      e.hom.hom ≫ G.map = G.map ≫ ((TargetPresheafAction.ofModObj T(r) Y.over).act U g).hom := by
  intro X L ev c I Z p U x g q G
  let a := ((sliceMapOfStackOverHom (F := Z) (H := I.stack) p).app ⟨op U⟩).toFunctor.obj x
  let z := (yonedaGrp.obj T(r)).singleObjSection.toFunctor.obj (op U)
  let y : X.stack.val.obj ⟨op U⟩ := (I.equivariant.app ⟨z⟩).toFunctor.obj a
  let b := (q.app ⟨op U⟩).toFunctor.obj x
  have h (W : FppfSliceStack S) (l : StackOver.Hom (OnBase Z) (OnBase W)) :
      (l.left.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := Z.val) U.left U.hom).obj x) =
        (inclFibre (F := W.val) U.left U.hom).obj
          (((sliceMapOfStackOverHom (F := Z) (H := W) l).app ⟨op U⟩).toFunctor.obj x) := by
    rw [← sliceMapExtension_app (F := Z) (H := W) l U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq
      (sliceMapOfStackOverHom (F := Z) (H := W) l) U.left U.hom) x
  let J := inclFibre (F := X.stack.val) U.left U.hom
  have arrow : Nonempty (J.obj y ⟶ J.obj b) := by
    as_aux_lemma =>
    dsimp only [J,b,q]
    rw [← h X.stack (cmp (cmp p I.component) ev)]
    change Nonempty (_ ⟶ (ev.left.app ⟨op U.left⟩).toFunctor.obj
      ((I.component.left.app ⟨op U.left⟩).toFunctor.obj
        ((p.left.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := Z.val) U.left U.hom).obj x))))
    rw [h I.stack p]
    exact fixedComponent_evaluation_hom X ev I (W := X.toStackOver.X) (𝟙 _)
      U.left U.hom a y HEq.rfl
  obtain ⟨l⟩ := arrow
  let e := (ObjectProperty.ι _ ⋙ PrestableMap.toCurve).mapIso (J.preimage l).hom.iso
  obtain ⟨σ,_,hs⟩ := bigJFixed_family_lift r Y hT n β I U a g
  refine ⟨e.symm ≪≫ σ ≪≫ e,?_⟩
  have h₁ : e.hom.hom ≫ G.map = y.obj.of.obj.map :=
    (J.preimage l).hom.iso.hom.hom.hom_comp_map
  have h₂ : e.inv.hom ≫ y.obj.of.obj.map = G.map :=
    (J.preimage l).hom.iso.inv.hom.hom_comp_map
  change σ.hom.hom ≫ y.obj.of.obj.map = y.obj.of.obj.map ≫ _ at hs
  simp only [Iso.trans_hom,Iso.symm_hom,PointedPrestableFamily.comp_hom,Category.assoc,h₁,hs]
  rw [← Category.assoc,h₂]
end HodgeAtoms
