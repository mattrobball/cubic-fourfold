module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_change_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- Every complex with quasi-coherent cohomology on the small étale site has a
quasi-coherent lift to the lifted Zariski site whose change-of-topology pullback is
isomorphic to it, via the derived counit of `etaleZariskiDerivedCounit` transported
along `schemeEtaleZariskiDerivedCoefficientTransport`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.derived_change_of_topology_reduction.0.HodgeAtoms.SchemeEtaleZariski.exists_qcZariskiLift"]
theorem exists_qcZariskiLift (T : Scheme.{u})
    (M : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))))
    (hM : DerivedCategory.homologyIn
      (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) M) :
    ∃ N : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)),
      DerivedCategory.homologyIn
          (SheafOfModules.isQuasicoherent
            (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) N ∧
        Nonempty ((L(etaleZariskiRingedToposMorphism T)).obj N ≅ M) := by
  let _ : HasDerivedCategory
      (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} T)) :=
    HasDerivedCategory.standard _
  let _ : HasDerivedCategory (SheafOfModules.{u + 1}
      (structureSheaf (schemeStack T).toSchPseudofunctor)) :=
    HasDerivedCategory.standard _
  rcases schemeEtaleZariskiDerivedCoefficientTransport T with
    ⟨eZ, eE, _, _, hQZ, hQE, ⟨hComp⟩⟩
  have hM0 : qcDerivedSubcategory (schemeStack T).toSchPseudofunctor
      (eE.inverse.obj M) := by
    apply (hQE _).mpr
    intro i
    exact (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).prop_of_iso
      (((DerivedCategory.homologyFunctor _ i).mapIso (eE.counitIso.app M)).symm)
      ((DerivedCategory.homologyIn_iff M).mp hM i)
  have hR := (etaleZariskiDerivedCounit T _ hM0).1
  have hc := (etaleZariskiDerivedCounit T _ hM0).2
  refine ⟨eZ.functor.obj ((etaleZariskiDerivedAdjunction T).2.1.obj
      (eE.inverse.obj M)), (DerivedCategory.homologyIn_iff _).mpr ((hQZ _).mp hR), ⟨?_⟩⟩
  letI := hc
  exact (hComp.app _).symm ≪≫
    eE.functor.mapIso (asIso ((etaleZariskiDerivedAdjunction T).2.2.counit.app _)) ≪≫
    eE.counitIso.app M

/-- The derived change-of-topology reduction for `schemeEtaleDirectImagePreservesQc`:
for a quasi-compact quasi-separated morphism of schemes, quasi-coherent cohomology of
the unbounded étale direct image follows from quasi-coherent cohomology of a Zariski
derived direct image at a quasi-coherent Zariski lift and invertibility of the
direct-image comparison mate at that lift. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.derived_change_of_topology_reduction"]
theorem schemeEtaleDirectImagePreservesQc_of_zariski_lift {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] :
    let hY : IsDeligneMumford (schemeStack Y) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let hT : IsDeligneMumford (schemeStack T) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap g) hT hY
    let εY := etaleZariskiRingedToposMorphism Y
    let _εT := etaleZariskiRingedToposMorphism T
    ∀ M : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
      DerivedCategory.homologyIn
          (SheafOfModules.isQuasicoherent
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
      (∀ N : DerivedCategory (SheafOfModules.{u + 1}
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)),
        DerivedCategory.homologyIn
            (SheafOfModules.isQuasicoherent
              (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)) N →
        Nonempty ((L(εY)).obj N ≅ M) →
        DerivedCategory.homologyIn
          (SheafOfModules.isQuasicoherent
            (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
          ((unboundedTotalDirectImage fZ).obj N)) →
      (∀ N : DerivedCategory (SheafOfModules.{u + 1}
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)),
        DerivedCategory.homologyIn
            (SheafOfModules.isQuasicoherent
              (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)) N →
        Nonempty ((L(εY)).obj N ≅ M) →
        IsIso ((schemeEtaleZariskiDerivedDirectImageComparison g).app N)) →
      DerivedCategory.homologyIn
        (SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
        ((unboundedTotalDirectImage fE).obj M) := by
  intro hY hT fZ fE εY _εT M hM hZ hα
  obtain ⟨N, hN, ⟨hLM⟩⟩ := exists_qcZariskiLift Y M hM
  have hε : DerivedCategory.homologyIn
      (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
      ((L(etaleZariskiRingedToposMorphism T)).obj ((unboundedTotalDirectImage fZ).obj N)) :=
    (DerivedCategory.homologyIn_iff _).mpr (schemeEtaleZariskiQcChangeTopology T _
      ((DerivedCategory.homologyIn_iff _).mp (hZ N hN ⟨hLM⟩)))
  have hαN := hα N hN ⟨hLM⟩
  have step1 : DerivedCategory.homologyIn
        (SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
        ((unboundedTotalDirectImage fE).obj ((L(εY)).obj N)) :=
    (DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))).prop_of_iso
      (@asIso _ _ _ _ ((schemeEtaleZariskiDerivedDirectImageComparison g).app N) hαN) hε
  exact (DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))).prop_of_iso
      ((unboundedTotalDirectImage fE).mapIso hLM) step1

end HodgeAtoms.SchemeEtaleZariski
