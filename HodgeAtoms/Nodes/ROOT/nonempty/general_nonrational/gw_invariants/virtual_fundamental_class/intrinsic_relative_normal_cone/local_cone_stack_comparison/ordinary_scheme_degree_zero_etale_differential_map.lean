module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_derivation_to_etale_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ulift_relative_differentials_universal_from_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_isSheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- Compare ordinary differentials with the direct image of the étale universal differential. -/
@[blueprint "ordinary_scheme_degree_zero_etale_differential_map"]
theorem ordinarySchemeDegreeZeroEtaleDifferentialMap {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let P := sheafDifferentialPair φ.structureMap
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D := X.relativeDifferentials R
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∃ f : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ⟶
        schemeEtaleZariskiModulePresheaf X P.1,
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let dEt := P.2.d xEt
        f.app (op U) (ULift.up ((X.universalDerivation R).d x)) = dEt := by
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  obtain ⟨δ, hδ⟩ := ordinarySchemeDerivationToEtaleRealization eA s
  obtain ⟨f, hf⟩ := uliftRelativeDifferentialsUniversalFromDerivation
    ⟨schemeEtaleZariskiModulePresheaf X _, schemeEtaleZariskiModulePresheaf_isSheaf _⟩ δ
  exact ⟨f, fun U x => by
    have h1 := hf U x
    have h2 := hδ U x
    calc f.app (op U) (ULift.up ((X.universalDerivation R).d x)) = δ.d (X := op U) x := h1
      _ = (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap s) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))).structureMap).2.d (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction (etaleZariskiRingedToposMorphism X).geometric).homEquiv _ _ (etaleZariskiRingedToposMorphism X).structureMap).hom.app (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) (ULift.up x)) := h2⟩

end HodgeAtoms.Stack
