module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction
public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.absolute_right_derived_of_k_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open CategoryTheory.Functor (whiskerLeft whiskerRight)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

/-- The right-derivation comparison along the native-to-lifted Zariski coefficient functor. -/
@[blueprint "native_zariski_derived_pushforward_comparison"]
noncomputable def nativeZariskiDerivedPushforwardComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
    R[f] ⋙ nativeZariskiDerivedLift S ⟶
      nativeZariskiDerivedLift X ⋙ unboundedTotalDirectImage φ := by
  intro φ
  let RX := ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1
  let RS := ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1
  letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} RX) := zariskiHasDerivedCategory X
  letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} RS) := zariskiHasDerivedCategory S
  let FX := nativeZariskiModuleLift X
  let FS := nativeZariskiModuleLift S
  let hX := private_decl% (nativeZariskiModuleLift_exact X)
  let hS := private_decl% (nativeZariskiModuleLift_exact S)
  letI := hX.1
  letI := hX.2.1
  letI := hX.2.2
  letI := hS.1
  letI := hS.2.1
  letI := hS.2.2
  let G := moduleDirectImage φ
  let hG := hasRightDerived_of_kInjectiveReplacement φ
    (fun K => unbounded_k_injective_replacement _ _ RX K)
  letI : G.Additive := hG.choose
  letI := hG.choose_spec
  let C := ComplexShape.up ℤ
  let W := HomologicalComplex.quasiIso X.Modules C
  let W' := HomologicalComplex.quasiIso (SheafOfModules.{u+1} RX) C
  let qX := DerivedCategory.Q (C := X.Modules)
  let qS := DerivedCategory.Q (C := S.Modules)
  let qX' := DerivedCategory.Q (C := SheafOfModules.{u+1} RX)
  let qS' := DerivedCategory.Q (C := SheafOfModules.{u+1} RS)
  let JX := nativeZariskiDerivedLift X
  let JS := nativeZariskiDerivedLift S
  let N := (Scheme.Modules.pushforward f).mapHomologicalComplex C
  let R := unboundedTotalDirectImage φ
  let ε := (G.mapHomologicalComplex C ⋙ qS').totalRightDerivedUnit qX' W'
  let β : Scheme.Modules.pushforward f ⋙ FS ≅ FX ⋙ G :=
    (nativeZariskiModuleLift_pushforward f).choose
  let β₀ := Functor.mapHomologicalComplexCompIso β C
  let βc := β₀ ≪≫ (Functor.mapHomologicalComplexCompIso (Iso.refl (FX ⋙ G)) C).symm
  let a := whiskerRight β[f] JS ≫ (Functor.associator qX _ JS).hom
  letI : (R[f] ⋙ JS).IsRightDerivedFunctor a W :=
    Scheme.Modules.rightDerivedPushforward_comp_isRightDerivedFunctor f JS
  exact (R[f] ⋙ JS).rightDerivedDesc a W (JX ⋙ R)
    ((Functor.associator N qS JS).hom ≫ whiskerLeft N FS.mapDerivedCategoryFactors.hom ≫
      (Functor.associator N _ qS').inv ≫ whiskerRight βc.hom qS' ≫
      (Functor.associator _ _ qS').hom ≫ whiskerLeft _ ε ≫
      (Functor.associator _ qX' R).inv ≫ whiskerRight FX.mapDerivedCategoryFactors.inv R ≫
      (Functor.associator qX JX R).hom)

end HodgeAtoms.SchemeEtaleZariski
