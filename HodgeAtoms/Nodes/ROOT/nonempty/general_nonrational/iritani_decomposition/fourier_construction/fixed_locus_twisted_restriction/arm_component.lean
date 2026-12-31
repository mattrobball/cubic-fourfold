module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_power
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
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

/-- Power symmetry puts a connected arm family into a single component
for the independently chosen isogeny. Its geometric fibres are the
families of the equivariant inclusion on that component. -/
theorem bigJFixed_arm_component (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over S) [IsNoetherian U.left] [ConnectedSpace U.left]
    (A : MarkedMapObject Y.over.hom U.hom n) (st : A.of.obj.IsStableMap)
    (hβ : markedMapDescendedDegreeOpen Y.structureMap n U A β = ⊤)
    (b ρ : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b})
    (power : letI := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
             BigJFixedPowerSymmetry (TargetPresheafAction.ofModObj T Y.over) A) :
    letI := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
    ∃ c, ∃ z : (I c).stack.val.obj ⟨op U⟩,
      let f := sliceMapOfStackOverHom (F := (I c).stack) (H := X.stack)
        (cmp (I c).component R.toOriginalOver)
      Nonempty (((f.app ⟨op U⟩).toFunctor.obj z).obj ≅ A) ∧
      ∀ v : Over.mk (𝟙 S) ⟶ U,
        let q := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op (Over.mk (𝟙 S)))
        let w := ((I c).stack.val.map v.op.toLoc).toFunctor.obj z
        Nonempty ((((I c).equivariant.app ⟨q⟩).toFunctor.obj w).obj ≅
          (markedMapPull Y.over.hom n v).obj A) := by
  let x : (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack.val.obj ⟨op U⟩ :=
    ⟨A,degreeStableMapProperty_intro hβ (stableMapObjectProperty_prop_iff.mpr st)⟩
  have stage := stableMapFixed_of_branch_power Y hT n β U x b.val b.property ρ.val ρ.property power
  let := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
  intro X
  let := (torusReparametrizations_isFiltered hT).1
  intro R I
  obtain ⟨c,⟨z,⟨l⟩⟩,_⟩ := stableMapFixed_unique_component Y hT n β R I U x stage
  have aux {B C : MarkedMapObject Y.over.hom U.hom n} (f : B ⟶ C) : B ≅ C := asIso f
  let e := aux l.hom.hom
  refine ⟨c,z,⟨e⟩,?_⟩
  intro v
  obtain ⟨a⟩ := bigJFixed_component_family Y hT n β (I c) U z
  obtain ⟨g⟩ := bigJFixed_family_pull 1 Y hT n β (I c) z v
  exact ⟨g ≪≫ (markedMapPull Y.over.hom n v).mapIso (a ≪≫ e)⟩
end HodgeAtoms
