module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison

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

/-- The canonical source comparison for the trace pairing, using the bidual map of the
pulled-back differential coefficient and the monoidal pullback comparison for duals. -/
@[blueprint "etale_single_dual_comparison"]
def EtaleSingleDualComparison
    {Y U M : StackInGroupoids.{u}} (F : StackInGroupoids.Hom U Y)
    (π : StackInGroupoids.Hom U M)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (Ω : Mod[Y]) (H : Der[U])
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      (Single[M]).obj (SheafOfModules.unit (ringCatSheaf (Ret[M]))))
    (onMap : Option (∀ E E' : Der[M], (E ⟶ E') → Prop) := none) : Prop :=
  let FE := inducedEtaleRingedToposMorphism F hY hU
  let P := modulePullback (Ret[Y]) (Ret[U]) FE
  let L : Der[Y] ⥤ Der[U] := dmStackDerivedPullback F hY hU
  let R : Der[U] ⥤ Der[M] := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  letI := derivedSheafMonoidalClosedData (Ret[Y])
  letI := derivedSheafMonoidalClosedData (Ret[U])
  letI := derivedSheafMonoidalClosedData (Ret[M])
  letI : L.Braided := pullback_symmetric_monoidal _ _ FE
  let Ω₀ := (Single[Y]).obj Ω
  let A := (Single[U]).obj (P.obj Ω)
  let V := L.obj ((ihom Ω₀).obj (𝟙_ Der[Y]))
  letI := TauCeti.SheafOfModules.monoidalClosed (Ret[Y])
  let tangent := (ihom Ω).obj (SheafOfModules.unit (ringCatSheaf (Ret[Y])))
  let a := ringedToposSinglePullbackComparison FE 0 Ω
  ∃ ha : IsIso a,
    let v : V ⟶ (ihom A).obj (𝟙_ Der[U]) :=
      monoidalInternalDualComparison L Ω₀ ≫ (MonoidalClosed.pre (@inv _ _ _ _ a ha)).app _
    let b : A ⟶ (ihom V).obj (𝟙_ Der[U]) :=
      TauCeti.doubleDualMap A ≫ (MonoidalClosed.pre v).app _
    let δ := etaleNodalTraceDuality π hU hM V H trace
    let unitComparison := (ihom (R.obj V)).map (etaleDerivedTensorUnitIso M).inv
    let comparison := R.map (b ▷ H) ≫ δ ≫ unitComparison
    Nonempty (V ≅ (Single[U]).obj (P.obj tangent)) ∧
      IsIso v ∧ IsIso b ∧ IsIso δ ∧ IsIso comparison ∧
        match onMap with
        | none => True
        | some property => property _ _ comparison

end HodgeAtoms.Stack
