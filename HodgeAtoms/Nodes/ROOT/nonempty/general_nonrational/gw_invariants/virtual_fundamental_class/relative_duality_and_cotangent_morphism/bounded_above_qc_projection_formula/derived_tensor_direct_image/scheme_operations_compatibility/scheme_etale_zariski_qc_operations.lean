module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_tensor_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_change_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_direct_images
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- The units, derived tensors, change-of-topology pullbacks, and both derived operations along a proper flat finitely presented morphism of quasi-compact quasi-separated schemes preserve quasi-coherent cohomology. Thus the existing derived symmetric tensors, change of topology with its strong symmetric monoidal structure, and the two derived adjunctions restrict to the full quasi-coherent subcategories. -/
@[blueprint "scheme_etale_zariski_qc_operations"]
theorem schemeEtaleZariskiQcOperations {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let Z := fun T : Scheme.{u} => (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
    let E := fun T : Scheme.{u} => structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let QZ := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    let QE := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    (∀ T, QZ T (𝟙_ _) ∧ QE T (𝟙_ _) ∧
      (∀ A B, QZ T A → QZ T B → QZ T (A ⊗ B)) ∧
      (∀ A B, QE T A → QE T B → QE T (A ⊗ B)) ∧
      (∀ A, QZ T A → QE T ((L(etaleZariskiRingedToposMorphism T)).obj A))) ∧
    (∀ K, QZ S K → QZ X (L(fZ).obj K)) ∧
    (∀ K, QE S K → QE X (L(fE).obj K)) ∧
    (∀ A, QZ X A → QZ S ((unboundedTotalDirectImage fZ).obj A)) ∧
    (∀ A, QE X A → QE S ((unboundedTotalDirectImage fE).obj A)) := by
  have hTensor := schemeEtaleZariskiQcTensorOperations
  have hChange := schemeEtaleZariskiQcChangeTopology
  have hPullback := schemeEtaleZariskiQcPullbacks f
  have hDirectImage := schemeEtaleZariskiQcDirectImages f
  refine ⟨?_, hPullback.1, hPullback.2, ?_, ?_⟩
  · intro T
    rcases hTensor T with ⟨hZUnit, hEUnit, hZTensor, hETensor⟩
    exact ⟨hZUnit, hEUnit, hZTensor, hETensor, hChange T⟩
  · intro A hA
    exact DerivedCategory.homologyIn_iff _ |>.mp
      (hDirectImage.1 A (DerivedCategory.homologyIn_iff _ |>.mpr (fun j => hA j)))
  · intro A hA
    exact DerivedCategory.homologyIn_iff _ |>.mp
      (hDirectImage.2 A (DerivedCategory.homologyIn_iff _ |>.mpr (fun j => hA j)))

end HodgeAtoms.SchemeEtaleZariski
