module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.DerivedSectionsTensorPseudoCoherence
import StacksFrontier.Homology.KFlat.BifunctorTransportEquivalence
import StacksFrontier.Homology.KFlat.BifunctorTransport
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.scheme_tensor_obj_tensor_complex_iso

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The total tensor complex of two flat-term K-flat complexes with quasi-coherent
homology on the universe-lifted Zariski site of a scheme has quasi-coherent homology:
transport along the module equivalence to the lifted scheme and apply
`Stacks.Duality.isQuasicoherent_homology_totalTensorComplex` there. -/
theorem zariskiLiftedQcTensorHomology (T : Scheme.{u})
    [MonoidalPreadditive (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))]
    [∀ (K L : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ),
      HomologicalComplex.HasTensor K L]
    (P Q : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ)
    (hP : P.IsKFlat ∧ ∀ n, Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (P.X n))
    (hQ : Q.IsKFlat ∧ ∀ n, Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (Q.X n))
    (hPqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) (P.homology j))
    (hQqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) (Q.homology j))
    (i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((HomologicalComplex.tensorObj P Q).homology i) := by
  obtain ⟨ε, hε₁, hε₂⟩ := schemeULiftModuleEquiv_sheafTensorComparison T
  have hKfP : Stacks.Duality.KFlatComplex
      (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) :=
    kFlatComplex_schemeULiftModuleEquiv P hP.1 hP.2
  have hKfQ : Stacks.Duality.KFlatComplex
      (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q) :=
    kFlatComplex_schemeULiftModuleEquiv Q hQ.1 hQ.2
  have hQCP : ∀ j : ℤ,
      ((((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology j).IsQuasicoherent := by
    intro j
    obtain ⟨eh⟩ := homology_schemeULiftModuleEquiv T P j
    have h1 : SheafOfModules.isQuasicoherent (schemeULift T).ringCatSheaf
        ((schemeULiftModuleEquiv T).functor.obj (P.homology j)) :=
      (isQuasicoherent_schemeULiftModuleEquiv_iff T (P.homology j)).mp (hPqc j)
    haveI : ((schemeULiftModuleEquiv T).functor.obj (P.homology j)).IsQuasicoherent := h1
    exact (SheafOfModules.isQuasicoherent ((schemeULift T).ringCatSheaf)).prop_of_iso
      eh.symm h1
  have hQCQ : ∀ j : ℤ,
      ((((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Q).homology j).IsQuasicoherent := by
    intro j
    obtain ⟨eh⟩ := homology_schemeULiftModuleEquiv T Q j
    have h1 : SheafOfModules.isQuasicoherent (schemeULift T).ringCatSheaf
        ((schemeULiftModuleEquiv T).functor.obj (Q.homology j)) :=
      (isQuasicoherent_schemeULiftModuleEquiv_iff T (Q.homology j)).mp (hQqc j)
    haveI : ((schemeULiftModuleEquiv T).functor.obj (Q.homology j)).IsQuasicoherent := h1
    exact (SheafOfModules.isQuasicoherent ((schemeULift T).ringCatSheaf)).prop_of_iso
      eh.symm h1
  have hTot := fun K L => @Stacks.CochainComplex.KFlatBifunctor.hasTotal_mapBicomplex_of_equivalence
      _ _ _ _ _ _
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      (Stacks.SheafOfModules.Tensor.sheafTensor_additive _)
      (fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive _ _)
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf)
      (Stacks.SheafOfModules.Tensor.sheafTensor_additive _)
      (fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive _ _)
      (fun K₁ K₂ => inferInstance)
      (schemeULiftModuleEquiv T) (schemeULiftModuleEquiv_functor_additive T)
      ε hε₁ hε₂ K L
  have eTot := @Stacks.CochainComplex.KFlatBifunctor.transportComplexIso
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
    (Stacks.SheafOfModules.Tensor.sheafTensor_additive _)
    (fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive _ _)
    (fun K₁ K₂ => inferInstance)
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift T).sheaf)
    (Stacks.SheafOfModules.Tensor.sheafTensor_additive _)
    (fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive _ _)
    (fun K₁ K₂ => inferInstance)
    (schemeULiftModuleEquiv T).functor (schemeULiftModuleEquiv T).functor
    (schemeULiftModuleEquiv T).functor
    (schemeULiftModuleEquiv_functor_additive T) (schemeULiftModuleEquiv_functor_additive T)
    (schemeULiftModuleEquiv_functor_additive T)
    ε hε₁ hε₂ (fun n => inferInstanceAs (Limits.PreservesColimitsOfShape
      (Discrete ↑((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}))
      (schemeULiftModuleEquiv T).functor)) hTot P Q
  have hLib := Stacks.Duality.isQuasicoherent_homology_totalTensorComplex (schemeULift T)
    (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P)
    (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Q)
    hKfP hKfQ hQCP hQCQ i
  obtain ⟨ehom⟩ := homology_schemeULiftModuleEquiv T _ i
  apply (isQuasicoherent_schemeULiftModuleEquiv_iff T
    ((HomologicalComplex.tensorObj P Q).homology i)).mpr
  obtain ⟨eBridge⟩ := schemeTensorObjTensorComplexIso
    (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 P Q
  exact (SheafOfModules.isQuasicoherent ((schemeULift T).ringCatSheaf)).prop_of_iso
    (((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).mapIso eTot).symm ≪≫ ehom ≪≫
      (schemeULiftModuleEquiv T).functor.mapIso
        ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).mapIso eBridge.symm))
    (by exact hLib)

end HodgeAtoms.SchemeEtaleZariski
