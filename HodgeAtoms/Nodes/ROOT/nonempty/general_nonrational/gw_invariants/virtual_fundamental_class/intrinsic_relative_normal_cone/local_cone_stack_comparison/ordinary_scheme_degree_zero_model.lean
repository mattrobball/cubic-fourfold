module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_comparison_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_comparison_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_comparison_uniq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Data.Int.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- On a scheme over an affine base, the ordinary universal derivation identifies
the Zariski differentials with the restriction of degree-zero étale cotangent cohomology. -/
@[blueprint "ordinary_scheme_degree_zero_model"]
theorem ordinarySchemeDegreeZeroModel {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    ∀ [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))],
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let L := dmEtaleCotangentComplex (schemeStackMap s) hX hA
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let F := Sheaf.moduleDirectImage ε
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D := X.relativeDifferentials R
    let B := (sheafDifferentialPair φ.structureMap).1
    let aug := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique
      φ.structureMap).choose
    let γ := (H₀).map aug ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).hom.app B
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∃! b : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ≅
        schemeEtaleZariskiModulePresheaf X ((H₀).obj L),
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
        (F.map γ).val.app J (b.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) = dEt := by
  intro inst
  obtain ⟨f, hf⟩ := ordinarySchemeDegreeZeroComparisonHom eA s
  have hIso : IsIso f := ordinarySchemeDegreeZeroComparisonInv eA s f hf
  refine ⟨asIso f, hf, ?_⟩
  intro y hy
  exact ordinarySchemeDegreeZeroComparisonUniq eA s y (asIso f) hy hf

end HodgeAtoms.Stack
