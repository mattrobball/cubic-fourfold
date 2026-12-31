module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonAugmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.cotangentComplexBridge
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical
import Mathlib.Algebra.Homology.SingleHomology

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

/-- For a smooth scheme map the naive complex on the project étale site has
zero homology in degree minus one. -/
theorem smoothEtale_naiveCotangent_vanish
    {Y B : Scheme.{u}} (p : Y ⟶ B) [Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))] :
    let φ := (inducedEtaleRingedToposMorphism
      (ofPresheafHom (yoneda.map p) : StackInGroupoids.Hom
        (schemeStack Y) (schemeStack B)) hB hY).structureMap
    letI := Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u+1,u+1,u+1}
      (etaleTopology (schemeStack Y).toSchPseudofunctor)
    IsZero ((Stacks.SheafOfModules.naiveCotangentComplex.{u+1,u+1,u+1,u+1}
      _ _ _ φ).homology (-1)) := by
  intro φ
  let e := (cotangentDegreeZeroAugmentation_existsUnique φ).choose
  have he : IsIso (DerivedCategory.Q.map e) := smoothEtaleCotangentComparisonAugmentation p hY hB
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := e)).mp he
  have he₁ : IsIso (homologyMap e (-1)) :=
    (quasiIsoAt_iff_isIso_homologyMap e (-1)).mp (hq.quasiIsoAt (-1))
  have hz : IsZero ((cotangentCochainComplexOfSheafMap φ).homology (-1)) :=
    (isZero_single_obj_homology (ComplexShape.up ℤ) 0 (sheafDifferentialPair φ).1
      (-1) (by decide)).of_iso (asIso (homologyMap e (-1)))
  obtain ⟨c⟩ := cotangentCochainComplexOfSheafMap_iso_stacksCotangentComplex.{u+1} φ
  have hc := hz.of_iso (homologyMapIso c (-1)).symm
  have hi := Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison_isIso_homologyMap.{u+1,u+1,u+1}
    _ φ (-1) le_rfl
  exact hc.of_iso (asIso (homologyMap
    (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{u+1,u+1,u+1} _ φ) (-1))).symm

end HodgeAtoms.Stack
