module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality.cancel
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The ordinary tangent coefficient already has perfect trace pairing.
Cancel the invertible cotangent comparison in the composite pairing. -/
theorem pullbackCotangentTraceDuality_single
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (system : NodalTraceDescentSystem tr)
    {Y S₀ : Scheme.{u}} (pY : Y ⟶ S₀)
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (h : pullbackCotangentTraceDuality π hU hM hc system pY F) :
  let D := (system.descent π hU hM hc).data
  let H := (Shift[U]).obj D.line
  letI := derivedSheafMonoidalClosedData (Ring[U])
  letI := derivedSheafMonoidalClosedData (Ring[M])
  let ΩY : Mod[schemeStack Y] :=
    (sheafDifferentialPair (E[schemeStackMap pY, DM[S₀], DM[Y]]).structureMap).1
  let TY : Mod[schemeStack Y] := (ihom ΩY).obj (𝟙_ (Mod[schemeStack Y]))
  let PF := modulePullback.{u + 1} (Ring[schemeStack Y]) (Ring[U]) E[F, DM[Y], hU]
  let ΩU : Mod[U] := PF.obj ΩY
  let TU : Mod[U] := PF.obj TY
  SheafOfModules.isFiniteLocallyFree (Oet[U]) ΩU ∧
    IsIso (etaleNodalTraceDuality π hU hM ((Single[U]).obj TU) H D.trace) := by
  intro D H ΩY TY PF ΩU TU
  refine ⟨h.1, ?_⟩
  refine h.2.2.elim fun _ ex => ex.elim fun _ he => ?_
  exact isIso_of_map_whiskerRight_comp (R(E[π, hM, hU])) _ H _ he.1 he.2.1

end HodgeAtoms
