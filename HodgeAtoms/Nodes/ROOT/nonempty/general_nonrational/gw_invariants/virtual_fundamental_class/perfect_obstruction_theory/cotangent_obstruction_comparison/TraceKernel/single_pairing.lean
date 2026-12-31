module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_single_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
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

/-- For finite locally free differentials and their ordinary dual, the two
degree-zero complexes pair by the canonical derived evaluation. -/
theorem traceKernel_single_pairing {X : StackInGroupoids.{0}}
    (Ω : DifferentialStackModules X)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[X])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[X]))
      ((ihom Ω).obj (𝟙_ (DifferentialStackModules X)))) :
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules X))
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj Ω
    let T := (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj TY
    letI := derivedSheafMonoidalClosedData (Ret[X])
    let m := ringedSiteDerivedSingleDual (Ret[X]) Ω
      (isFiniteLocallyFree_flat.{1} (Ret[X]) Ω hΩ) (isFiniteLocallyFree_flat.{1} (Ret[X]) TY hTY)
    ∃ p : ExactPairing T B, @ExactPairing.evaluation _ _ _ T B p =
      MonoidalClosed.uncurry m := by
  intro TY B T m
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  have : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      HasSheafify ((etaleTopology X.toSchPseudofunctor).over V) AddCommGrpCat.{1} :=
    fun _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (W : Over V),
      HasSheafify (((etaleTopology X.toSchPseudofunctor).over V).over W) AddCommGrpCat.{1} :=
    fun _ _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let closed : MonoidalClosed Der[X] := derivedSheafMonoidalClosedData (Ret[X])
  let D := (ihom B).obj (𝟙_ Der[X])
  have hm : IsIso m := ringedSiteDerivedSingleDual_isIso (Ret[X]) Ω hΩ
    (isFiniteLocallyFree_flat.{1} (Ret[X]) Ω hΩ) (isFiniteLocallyFree_flat.{1} (Ret[X]) TY hTY)
  have hd : IsIso (TauCeti.dualTensorIhom B) := by
    let p : ExactPairing D B := exactPairingSingleFiniteLocallyFree Ω hΩ
    exact TauCeti.isIso_dualTensorIhom_of_exactPairing D
  let p : ExactPairing D B := TauCeti.exactPairingOfIsIsoDualTensorIhom
  refine ⟨exactPairingCongr (asIso m) (Iso.refl B), ?_⟩
  rw [TauCeti.exactPairingCongr_evaluation, Iso.refl_hom, id_whiskerRight,
    Category.id_comp, asIso_hom, MonoidalClosed.uncurry_eq]
  exact congrArg (fun a => B ◁ m ≫ a) TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation

end HodgeAtoms.Stack
