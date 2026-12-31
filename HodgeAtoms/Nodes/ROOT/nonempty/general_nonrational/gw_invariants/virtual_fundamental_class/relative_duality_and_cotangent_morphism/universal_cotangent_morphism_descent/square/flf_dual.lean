module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.etale_single_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.etale_single_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.dual_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_iso_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.single_dual
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Der[" X "]" => DerivedCategory (Mod[X])
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

/-- A locally free coefficient of finite rank with locally free pullback
has the required single-degree dual comparison whenever the trace
pairing on the ordinary pulled-back dual is perfect. -/
theorem etaleSingleDualComparison_of_finiteLocallyFree
    {Y U M : StackInGroupoids.{u}} (F : StackInGroupoids.Hom U Y)
    (π : StackInGroupoids.Hom U M)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (Ω : Mod[Y]) (H : Der[U])
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      (Single[M]).obj (SheafOfModules.unit (ringCatSheaf (Ret[M]))))
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hP : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[U]))
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hU)).obj Ω))
    (ha : IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism F hY hU) 0 Ω)) :
    let FE := inducedEtaleRingedToposMorphism F hY hU
    let P := modulePullback (Ret[Y]) (Ret[U]) FE
    letI := TauCeti.SheafOfModules.monoidalClosed (Ret[Y])
    let tangent := (ihom Ω).obj (SheafOfModules.unit (ringCatSheaf (Ret[Y])))
    IsIso (etaleNodalTraceDuality π hU hM ((Single[U]).obj (P.obj tangent)) H trace) →
      EtaleSingleDualComparison F π hY hU hM Ω H trace := by
  intro FE P tangent hTrace
  let := TauCeti.SheafOfModules.monoidalClosed (Ret[Y])
  let L := dmStackDerivedPullback F hY hU
  let := derivedSheafMonoidalClosedData (Ret[Y])
  let := derivedSheafMonoidalClosedData (Ret[U])
  let : L.Braided := pullback_symmetric_monoidal _ _ FE
  let := TauCeti.SheafOfModules.monoidalClosed (Ret[U])
  let Ω₀ := (Single[Y]).obj Ω
  let A := (Single[U]).obj (P.obj Ω)
  let V := L.obj ((ihom Ω₀).obj (𝟙_ Der[Y]))
  let T := (ihom (P.obj Ω)).obj (SheafOfModules.unit (ringCatSheaf (Ret[U])))
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hT : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) tangent := by
    have := hΩ.1
    have := hΩ.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit Ω
  have ht := singlePullbackIsIsoOfFiniteLocallyFree
    (Ret[Y]) (Ret[U]) FE tangent hT
  obtain ⟨e⟩ := ringedSiteSingleDualIso (Ret[Y]) Ω hΩ
  let eV : V ≅ (Single[U]).obj (P.obj tangent) :=
    L.mapIso e ≪≫ asIso (ringedToposSinglePullbackComparison FE 0 tangent)
  obtain ⟨pY⟩ := ringedSiteSingleExactPairing (Ret[Y]) Ω hΩ
  obtain ⟨pU⟩ := ringedSiteSingleExactPairing (Ret[U]) (P.obj Ω) hP
  have : ExactPairing ((Single[Y]).obj tangent) Ω₀ := pY
  have : ExactPairing ((Single[U]).obj T) A := pU
  obtain ⟨hv, hb⟩ := cotangentDualComparisons_isIso L Ω₀ ((Single[Y]).obj tangent)
    A ((Single[U]).obj T) (ringedToposSinglePullbackComparison FE 0 Ω)
  exact etaleSingleDualComparison_mk F π hY hU hM Ω H trace ha ⟨eV⟩ hv hb
    (etaleNodalTraceDuality_isIso_of_iso π hU hM eV H trace hTrace)

end HodgeAtoms.Stack
