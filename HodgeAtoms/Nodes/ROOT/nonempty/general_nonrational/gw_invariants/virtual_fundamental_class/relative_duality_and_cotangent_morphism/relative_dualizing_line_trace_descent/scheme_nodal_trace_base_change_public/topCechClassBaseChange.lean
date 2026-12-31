module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.cechPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.topCechClassBaseChange.topCechCocyclePullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.topCechClassBaseChange.topCechEqCechPre

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback derivedAdjunction)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open Opposite TopologicalSpace
open CategoryTheory.Limits (IsTerminal isTerminalTop)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor


/-- The top Čech class of projective space pulls back to the top Čech class. -/
theorem projectiveSpaceTopCechClass_baseChange {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M') (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (hψR : ∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n)) :
    (cohomologyFunctor _ n).map (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ)))
        ((Proj.map ψ hψ).cohomologyPullback _ n (projectiveSpaceTopCechClass n b)) =
      projectiveSpaceTopCechClass n b' := by
  classical
  -- the preimage of a basic open is the basic open of the image
  have hup (i : ULift.{u} (Fin (n + 1))) :
      (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M)
          (SymmetricAlgebra.ι R M (b i)) =
        Proj.basicOpen (homogeneousSubmodule R' M')
          (SymmetricAlgebra.ι R' M' (b' i)) := by
    rw [Proj.map_preimage_basicOpen ψ hψ (SymmetricAlgebra.ι R M (b i)), hψb i]
  have hVEq : (fun i => (Proj.map ψ hψ) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) =
      fun i => Proj.basicOpen (homogeneousSubmodule R' M')
        (SymmetricAlgebra.ι R' M' (b' i)) := funext hup
  -- the class is the class of the ordered cocycle; expand both sides
  obtain ⟨hAffine, hcover, z, hz, hzval, heq⟩ :=
    projectiveSpaceTopCechClass_eq_cech_public n b
  obtain ⟨hAffine', hcover', z', hz', hzval', heq'⟩ :=
    projectiveSpaceTopCechClass_eq_cech_pre n b b'
      (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M)
        (SymmetricAlgebra.ι R M (b i))) hVEq
  rw [heq]
  dsimp only
  rw [heq']
  dsimp only
  set θ := Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ)) with hθdef
  rw [← Equiv.symm_apply_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))
      (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))) θ]
  rw [cohomologyPullback_homologyCechComplexIso (Proj.map ψ hψ) _ hAffine hcover hAffine' hcover' _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))
      (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))) θ) n _]
  congr 1
  -- abstract the two lifting cycles: their proof terms are not writable
  generalize hA : HomologicalComplex.liftCycles' _ _ _ _ hz = A
  generalize hA' : HomologicalComplex.liftCycles' _ _ _ _ hz' = A'
  -- LHS: fuse the two outer hom-applications, then rewrite through the homologyπ naturality
  rw [← ConcreteCategory.comp_apply]
  rw [← HomologicalComplex.homologyMap_comp]
  rw [← ConcreteCategory.comp_apply]
  rw [Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality]
  -- RHS: same
  rw [← ConcreteCategory.comp_apply]
  rw [Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality]
  rw [← Category.assoc, ← Category.assoc]
  generalize hC : A ≫ HomologicalComplex.cyclesMap
    (_ : ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor
        (fun i => Proj.basicOpen (homogeneousSubmodule R M) ((SymmetricAlgebra.ι R M) (b i)))).obj
      ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj) ⟶
      ((cechComplexFunctor (fun i => (Opens.map (Proj.map ψ hψ).base).obj
          (Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).obj
      ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj)) n = Cmc
  generalize hC' : A' ≫ HomologicalComplex.cyclesMap
    (_ : ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor
        (fun i => Proj.map ψ hψ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).obj
      ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj) ⟶
      ((cechComplexFunctor (fun i => Proj.map ψ hψ ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).obj
      ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj)) n = Cmc'
  have hCeq : Cmc = Cmc' := by
    rw [← hC, ← hC']
    set L := (cechComplexFunctor (fun i =>
        (Opens.map (Proj.map ψ hψ).base).obj
          (Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).obj
        ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj
          (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj with hLdef
    apply (cancel_mono (L.iCycles n)).mp
    rw [Category.assoc, Category.assoc]
    rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i]
    rw [← Category.assoc, ← Category.assoc]
    rw [← hA, ← hA']
    simp only [HomologicalComplex.liftCycles', HomologicalComplex.liftCycles_i]
    rw [HomologicalComplex.comp_f]
    rw [TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv_inv,
      TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv_inv]
    rw [hθdef]
    exact projectiveSpaceTopCechCocycle_pullback n b b' φ ψ hψ hψb _ hzval _ hzval'
  rw [hCeq]

end HodgeAtoms
