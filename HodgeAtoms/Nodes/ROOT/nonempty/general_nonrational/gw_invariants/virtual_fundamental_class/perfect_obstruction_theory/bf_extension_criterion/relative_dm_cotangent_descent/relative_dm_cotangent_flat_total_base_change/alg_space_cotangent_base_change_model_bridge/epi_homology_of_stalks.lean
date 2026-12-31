module

public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.TorIndependentDerivedPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.epi_homology_map

public section

open CategoryTheory CategoryTheory.Limits Stacks

universe w

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [LocallySmall.{w} C] (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A map of complexes of sheaves of modules is an epimorphism on homology in a degree as soon as
its stalks at the members of a conservative family of points are. -/
theorem epi_homologyMap_of_forall_sheafModuleFiber {I : Type*} (p : I → J.Point.{w})
    (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    {K L : CochainComplex (SheafOfModules.{w} (commRingSheafToRingSheaf O)) ℤ} (φ : K ⟶ L) (n : ℤ)
    (h : ∀ i, Epi (HomologicalComplex.homologyMap
      (((sheafModuleFiberOfCommRing (p i) O).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ) n)) :
    Epi (HomologicalComplex.homologyMap φ n) := by
  refine epi_of_epi_sheafModuleFiber _ hp _ (fun Φ => ?_)
  obtain ⟨i, hi⟩ := (ObjectProperty.ofObj_iff _ Φ.obj).1 Φ.property
  rw [← hi]
  have h1 : Epi ((ModuleCat.restrictScalars (commRingSheafFiberIso (p i) O).inv.hom).map
      ((sheafModuleFiber (p i) (commRingSheafToRingSheaf O)).map
        (HomologicalComplex.homologyMap φ n))) :=
    epi_map_homologyMap (sheafModuleFiberOfCommRing (p i) O) φ n (h i)
  exact (ModuleCat.restrictScalars (commRingSheafFiberIso (p i) O).inv.hom).epi_of_epi_map h1

end HodgeAtoms.Stack
