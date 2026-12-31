module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.exact_pairing_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The pulled derived tangent in the trace construction admits a left dual. -/
theorem traceKernel_tangent_pairing
    (Y : SmoothProjectiveComplexVariety)
    {U : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom U (schemeStack Y.scheme)) :
    let Y' := schemeStack Y.scheme
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hS hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := derivedSheafMonoidalClosedData (Ret[Y'])
    let V := (dmStackDerivedPullback F hY hU).obj ((ihom Ω₀).obj (𝟙_ Der[Y']))
    ∃ B : Der[U], Nonempty (ExactPairing B V) := by
  intro Y' Ω Ω₀ V
  have sm : Smooth Y.structureMap := Y.smooth
  obtain ⟨⟨e⟩, hTY⟩ := smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap hY hS
  let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
  let T := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY
  let closedY := derivedSheafMonoidalClosedData (Ret[Y'])
  let B := (ihom T).obj (𝟙_ Der[Y'])
  let ad := ihom.adjunction Ω₀
  let ad' := letI := (derivedSheafMonoidalClosed (Ret[Y'])).some; ihom.adjunction Ω₀
  let t := (Adjunction.rightAdjointUniq ad ad').app (𝟙_ Der[Y'])
  let L := dmStackDerivedPullback F hY hU
  let br : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism F hY hU)
  let pair : ExactPairing B T := exactPairingSingleFiniteLocallyFree TY hTY
  let p := L.mapExactPairing B T
  let v : V ≅ L.obj T := L.mapIso (t ≪≫ e.symm)
  exact ⟨L.obj B, ⟨exactPairingCongr (Iso.refl (L.obj B)) v⟩⟩

end HodgeAtoms.Stack
