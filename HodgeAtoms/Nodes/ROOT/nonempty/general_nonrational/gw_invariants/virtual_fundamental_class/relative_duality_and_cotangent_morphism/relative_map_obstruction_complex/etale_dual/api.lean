module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.etale_single_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.etale_single_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The internal hom into the tensor unit is independent, up to canonical isomorphism, of
the chosen monoidal closed structure. -/
noncomputable def ihomObjUnitIsoOfInstances {C : Type*} [Category C] [MonoidalCategory C]
    (inst₁ inst₂ : MonoidalClosed C) (X : C) :
    (letI := inst₁; (@ihom C _ _ X _).obj (𝟙_ C)) ≅
      (letI := inst₂; (@ihom C _ _ X _).obj (𝟙_ C)) :=
  (@Adjunction.rightAdjointUniq C C _ _ _ _ _
    (@ihom.adjunction C _ _ X (@MonoidalClosed.closed C _ _ inst₁ X))
    (@ihom.adjunction C _ _ X (@MonoidalClosed.closed C _ _ inst₂ X))).app (𝟙_ C)

/-- The étale single-dual comparison identifies the derived direct image of
`F^*Ω ⊗ ω[1]` with the relative map obstruction complex. -/
theorem EtaleSingleDualComparison.nonempty_iso_relativeMapObstructionComplex
    {Y U M : StackInGroupoids.{u}} (F : StackInGroupoids.Hom U Y)
    (π : StackInGroupoids.Hom U M)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (Ω : DifferentialStackModules Y) (H : Der[U])
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj
        (SheafOfModules.unit (ringCatSheaf (Ret[M]))))
    (h : EtaleSingleDualComparison F π hY hU hM Ω H trace) :
    Nonempty (((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj
        (((DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
          ((modulePullback (Ret[Y]) (Ret[U])
            (inducedEtaleRingedToposMorphism F hY hU)).obj Ω)) ⊗ H)) ≅
      relativeMapObstructionComplex F π hY hU hM Ω) := by
  obtain ⟨ha, -, -, -, -, hcomp, -⟩ := h
  letI := derivedSheafMonoidalClosedData (Ret[Y])
  letI := derivedSheafMonoidalClosedData (Ret[U])
  letI := derivedSheafMonoidalClosedData (Ret[M])
  let FE := inducedEtaleRingedToposMorphism F hY hU
  let L := dmStackDerivedPullback F hY hU
  letI : L.Braided := pullback_symmetric_monoidal _ _ FE
  let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω
  let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
    ((modulePullback (Ret[Y]) (Ret[U]) FE).obj Ω)
  let V := L.obj ((ihom Ω₀).obj (𝟙_ Der[Y]))
  let a := ringedToposSinglePullbackComparison FE 0 Ω
  haveI := ha
  let v := monoidalInternalDualComparison L Ω₀ ≫ (MonoidalClosed.pre (@inv _ _ _ _ a ha)).app _
  let b := TauCeti.doubleDualMap A ≫ (MonoidalClosed.pre v).app _
  let δ := etaleNodalTraceDuality π hU hM V H trace
  let Rr := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  let unitComparison := (ihom (Rr.obj V)).map (etaleDerivedTensorUnitIso M).inv
  let comparison := Rr.map (b ▷ H) ≫ δ ≫ unitComparison
  haveI : IsIso comparison := hcomp
  refine ⟨(asIso comparison).trans ?_⟩
  rw [relativeMapObstructionComplex_eq]
  let V' := L.obj ((letI := (derivedSheafMonoidalClosed (Ret[Y])).some;
    (@ihom _ _ _ Ω₀ _).obj (𝟙_ Der[Y])))
  have innerIso := ihomObjUnitIsoOfInstances (derivedSheafMonoidalClosedData (Ret[Y]))
    ((derivedSheafMonoidalClosed (Ret[Y])).some) Ω₀
  have eV : V ≅ V' := L.mapIso innerIso
  have eRV : Rr.obj V ≅ Rr.obj V' := Rr.mapIso eV
  have eOp : Opposite.op (Rr.obj V) ≅ Opposite.op (Rr.obj V') := (Iso.op eRV).symm
  refine ((MonoidalClosed.internalHom.mapIso eOp).app (𝟙_ Der[M])).trans ?_
  exact ihomObjUnitIsoOfInstances (derivedSheafMonoidalClosedData (Ret[M]))
    ((derivedSheafMonoidalClosed (Ret[M])).some) (Rr.obj V')

end HodgeAtoms.Stack
