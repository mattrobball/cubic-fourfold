module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pairing_left
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pairing_right
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.coevaluation_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_coevaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pairing_naturality
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
open Functor.LaxMonoidal Functor.OplaxMonoidal
@[blueprint "HodgeAtoms.Stack.dmTraceKernel_pairing_square"]
theorem dmTraceKernel_pairing_square
    {Y U P P₁ : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (F : StackInGroupoids.Hom U Y)
    (r : StackInGroupoids.Hom P U) (r₁ : StackInGroupoids.Hom P₁ U)
    (v : StackInGroupoids.Hom P₁ P) (er : Cell(P₁, U; v.vcomp r, r₁))
    (Ω TY : DifferentialStackModules Y)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) TY)
    [pair : ExactPairing ((S₀[Y]).obj TY) ((S₀[Y]).obj Ω)] :
    let f := r.vcomp F
    let f₁ := r₁.vcomp F
    let ef := (Pseudofunctor.StrongTrans.associator v r F).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er F
    let V := (S₀[P]).obj (dmModulePullbackObj hY hP f TY)
    let V₁ := (S₀[P₁]).obj (dmModulePullbackObj hY hP₁ f₁ TY)
    let A := (S₀[U]).obj (dmModulePullbackObj hY hU F Ω)
    let D := (dmStackDerivedPullback r hU hP).obj A
    let D₁ := (dmStackDerivedPullback r₁ hU hP₁).obj A
    let L := dmStackDerivedPullback v hP hP₁
    let φ := inducedEtaleRingedToposMorphism v hP hP₁
    letI : L.Braided := pullback_symmetric_monoidal _ _ φ
    let α := (etaleModuleCompIso f v hY hP hP₁).inv.app TY ≫
      (etaleModuleTwoIso ef hY hP₁).hom.app TY
    let m := ringedToposSinglePullbackComparison φ 0 (dmModulePullbackObj hY hP f TY) ≫
      (S₀[P₁]).map α
    let d := (dmDerivedPullbackCompIso r v hU hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hU hP₁ er
    @ExactPairing.coevaluation _ _ _ V₁ D₁
        (@traceKernel_test_pairing Y U P₁ F r₁ hY hU hP₁ Ω TY hΩ hTY pair).choose =
      ε L ≫ L.map (@ExactPairing.coevaluation _ _ _ V D
        (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pair).choose) ≫
        δ L V D ≫ (m ⊗ₘ d.hom.app A) :=
  @dmTraceKernel_pairing_naturality Y P P₁ hY hP hP₁ (r.vcomp F) (r₁.vcomp F) v
    ((Pseudofunctor.StrongTrans.associator v r F).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er F)
    TY ((S₀[Y]).obj Ω) pair _ _
    (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pair).choose
    (@traceKernel_test_pairing Y U P₁ F r₁ hY hU hP₁ Ω TY hΩ hTY pair).choose _ _ _
    (dmTraceKernel_pairing_right hY hU hP hP₁ F r r₁ v er ((S₀[Y]).obj Ω)
      ((S₀[U]).obj (dmModulePullbackObj hY hU F Ω))
      (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hU) 0 Ω))
    (@dmTraceKernel_test_coevaluation Y U P F r hY hU hP Ω TY hΩ hTY pair)
    (@dmTraceKernel_test_coevaluation Y U P₁ F r₁ hY hU hP₁ Ω TY hΩ hTY pair)

end HodgeAtoms.Stack
