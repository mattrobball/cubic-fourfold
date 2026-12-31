module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.modulePullbackEtaCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Two-cell coherence for the structure sheaf pullback. -/
@[blueprint "HodgeAtoms.etaleStructureSheafPullback_two"]
theorem etaleStructureSheafPullback_two
    {S T : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom T S}
    (α : Cell(T,S;g,g')) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    etaleStructureSheafPullback g hS hT =
      (HodgeAtoms.Stack.dmEtaleDerivedTwoMorphism hS hT α).hom.app
        ((DerivedCategory.singleFunctor (Mod[S]) 0).obj
          (SheafOfModules.unit (ringCatSheaf (Oet[S])))) ≫
        etaleStructureSheafPullback g' hS hT := by
  letI : (modulePullback (Oet[S]) (Oet[T]) E[g,hS,hT]).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T])
      E[g,hS,hT]).choose
  letI : ((modulePullback (Oet[S]) (Oet[T]) E[g,hS,hT]).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T])
      E[g,hS,hT]).choose_spec.2
  letI : (modulePullback (Oet[S]) (Oet[T]) E[g',hS,hT]).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T])
      E[g',hS,hT]).choose
  letI : ((modulePullback (Oet[S]) (Oet[T]) E[g',hS,hT]).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T])
      E[g',hS,hT]).choose_spec.2
  letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[g,hS,hT]
  letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[g',hS,hT]
  have hS2 := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
    (etaleRingedToposTwoCellIso hS hT α) 0
    (SheafOfModules.unit (ringCatSheaf (Oet[S])))
    (Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[T]) E[g',hS,hT]))
  have hEtwo := HodgeAtoms.Stack.modulePullbackTwoIso_eta
    (etaleRingedToposTwoCellIso hS hT α)
  have hEtwo' : Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[T]) E[g,hS,hT]) =
      (CategoryTheory.Sheaf.modulePullbackTwoIso
          (etaleRingedToposTwoCellIso hS hT α)).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[S]))) ≫
        Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[T]) E[g',hS,hT]) :=
    hEtwo.symm
  rw [etaleStructureSheafPullback_def, etaleStructureSheafPullback_def,
    HodgeAtoms.Stack.dmEtaleDerivedTwoMorphism_eq, hEtwo']
  exact hS2.symm

end HodgeAtoms

