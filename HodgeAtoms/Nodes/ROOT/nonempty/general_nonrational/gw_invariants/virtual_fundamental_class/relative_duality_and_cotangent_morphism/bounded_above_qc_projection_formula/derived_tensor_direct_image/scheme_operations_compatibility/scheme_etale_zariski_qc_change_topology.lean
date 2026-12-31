module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_preserves_qc

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- On every scheme, total left pullback along the canonical change from its universe-lifted
Zariski ringed topos to its étale ringed topos sends complexes with quasi-coherent cohomology
to complexes with quasi-coherent cohomology. -/
@[blueprint "scheme_etale_zariski_qc_change_topology"]
theorem schemeEtaleZariskiQcChangeTopology :
    ∀ T : Scheme.{u},
      let Z := (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
      let E := structureSheafCommRing (schemeStack T).toSchPseudofunctor
      let QZ := fun (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Z))) =>
        ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
          ((DerivedCategory.homologyFunctor _ i).obj K)
      let QE := fun (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf E))) =>
        ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf E)
          ((DerivedCategory.homologyFunctor _ i).obj K)
      ∀ A, QZ A → QE ((L(etaleZariskiRingedToposMorphism T)).obj A) := by
  intro T Z E QZ QE A hA
  let _ : HasDerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} T)) :=
    HasDerivedCategory.standard _
  let _ : HasDerivedCategory (SheafOfModules.{u + 1} (structureSheaf (schemeStack T).toSchPseudofunctor)) :=
    HasDerivedCategory.standard _
  rcases schemeEtaleZariskiDerivedCoefficientTransport T with
    ⟨eZ, eE, _, _, hQZ, hQE, ⟨hComp⟩⟩
  let A0 := eZ.inverse.obj A
  have hA0Z : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
      ((DerivedCategory.homologyFunctor _ i).obj (eZ.functor.obj A0)) := fun i =>
    (SheafOfModules.isQuasicoherent (ringCatSheaf Z)).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (eZ.counitIso.app A)).symm (hA i)
  have hA0 : ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} T)
      ((DerivedCategory.homologyFunctor _ i).obj A0) :=
    (hQZ A0).mpr hA0Z
  have hLA0 := etaleZariskiDerivedUnitPreservesQC T A0 hA0
  have hLA0E : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf E)
      ((DerivedCategory.homologyFunctor _ i).obj
        (eE.functor.obj ((etaleZariskiDerivedAdjunction T).1.obj A0))) :=
    (hQE _).mp hLA0
  let iso : eE.functor.obj ((etaleZariskiDerivedAdjunction T).1.obj A0) ≅
      (L(etaleZariskiRingedToposMorphism T)).obj A :=
    (hComp.app A0) ≪≫ (L(etaleZariskiRingedToposMorphism T)).mapIso (eZ.counitIso.app A)
  intro i
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf E)).prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso iso) (hLA0E i)

end HodgeAtoms.SchemeEtaleZariski
