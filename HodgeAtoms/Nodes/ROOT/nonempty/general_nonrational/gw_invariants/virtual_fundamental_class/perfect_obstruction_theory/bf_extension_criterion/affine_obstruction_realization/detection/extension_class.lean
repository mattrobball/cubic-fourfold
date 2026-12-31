module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.cotangentComplexBridge
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical
public import StacksFrontier.Deformation.AlgebraExtension.ExtClass
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.naive_factor

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Deformation (AlgebraExtension)

namespace HodgeAtoms.Stack

universe w

/-- Realization on the ringed site, retaining the chosen comparison with the
full complex and the canonical map to the naive complex. -/
public theorem exists_algebraExtension_full_cotangent_class
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J CommRingCat.{w}] [J.WEqualsLocallyBijective CommRingCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [hd : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    (M : SheafOfModules.{w} (ringCatSheaf B)) :
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hd
    letI : HasDerivedCategory.{w} (Stacks.CategoryTheory.Sheaf.targetModules.{w,w,w} J B) := hd
    ∃ e : cotangentCochainComplexOfSheafMap φ ≅
        Stacks.CategoryTheory.Sheaf.cotangentComplex.{w,w,w} J φ,
      ∀ ξ : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ⟶
          ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧,
        ∃ E : AlgebraExtension φ M,
          DerivedCategory.Q.map e.hom ≫
            DerivedCategory.Q.map (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{w,w,w} J φ) ≫
            E.extClass = ξ := by
  letI : HasDerivedCategory.{w} (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hd
  letI : HasDerivedCategory.{w} (Stacks.CategoryTheory.Sheaf.targetModules.{w,w,w} J B) := hd
  obtain ⟨e⟩ := cotangentCochainComplexOfSheafMap_iso_stacksCotangentComplex φ
  refine ⟨e, fun ξ => ?_⟩
  let c := Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{w,w,w} J φ
  have hc : ∀ i : ℤ, -1 ≤ i → IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{w} (ringCatSheaf B)) i).map (DerivedCategory.Q.map c)) :=
    fun i hi => Stacks.CategoryTheory.isIso_homologyFunctor_map_Q_map c i
      (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison_isIso_homologyMap.{w,w,w} J φ i hi)
  obtain ⟨η, hη⟩ := degreeOne_factor_of_homology_iso (C := SheafOfModules.{w} (ringCatSheaf B))
    (DerivedCategory.Q.map c) hc M
    (DerivedCategory.Q.map e.inv ≫ ξ)
  obtain ⟨E, hE⟩ := Stacks.Deformation.AlgebraExtension.exists_extClass_eq (a := φ) (M := M) η
  refine ⟨E, ?_⟩
  exact (congrArg (fun z => DerivedCategory.Q.map e.hom ≫ z)
    ((congrArg (fun z => DerivedCategory.Q.map c ≫ z) hE).trans hη)).trans
    ((DerivedCategory.Q.mapIso e).hom_inv_id_assoc ξ)

end HodgeAtoms.Stack
