module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import StacksFrontier.CategoryTheory.Monoidal.RigidProjectionFormula
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- Every finite locally free small étale module on a Deligne–Mumford stack admits a dual object
with exact pairings on both sides. -/
theorem exists_exactPairings {X : StackInGroupoids.{0}}
    (N : ModEt[X]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[X]) N) :
    ∃ N' : ModEt[X], Nonempty (ExactPairing N' N) ∧ Nonempty (ExactPairing N N') := by
  have : IsIso (TauCeti.dualTensorIhom N) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree (RingEt[X]) N hN
  have : IsIso ((TauCeti.dualTensorIhom N).app N) := inferInstance
  let p1 : ExactPairing (N ⟶[ModEt[X]] 𝟙_ (ModEt[X])) N :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := N)
  exact ⟨N ⟶[ModEt[X]] 𝟙_ (ModEt[X]), ⟨p1⟩, ⟨BraidedCategory.exactPairing_swap _ _⟩⟩

/-- Tensoring on the right with an object having exact pairings on both sides preserves short
exact sequences. -/
theorem tensorRight_shortExact {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {E E' : C} [ExactPairing E E'] [ExactPairing E' E]
    {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map (MonoidalCategory.tensorRight E)).ShortExact := by
  have : PreservesLimitsOfSize.{0, 0} (MonoidalCategory.tensorRight E) :=
    (tensorRightAdjunction E' E).rightAdjoint_preservesLimits
  have : PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight E) :=
    (tensorRightAdjunction E E').leftAdjoint_preservesColimits
  exact hS.map_of_exact (MonoidalCategory.tensorRight E)

/-- Projection formula at the structure sheaf for a finite locally free small étale module on a
Deligne–Mumford stack: `g_* 𝒪_{X'} ⊗ N ≅ g_* (g^* N)`. -/
theorem projection_unit {X X' : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (N : ModEt[X]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[X]) N) :
    Nonempty ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
        (𝟙_ (ModEt[X'])) ⊗ N ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
        ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).obj N)) := by
  obtain ⟨N', ⟨p1⟩, -⟩ := exists_exactPairings N hN
  let : ExactPairing N' N := p1
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let : (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) φ).Monoidal :=
    Sheaf.modulePullbackMonoidal (RingEt[X]) (RingEt[X']) φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X']) φ
  exact ⟨((Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso adj N N').app
      (𝟙_ (ModEt[X']))).symm ≪≫
    (Sheaf.moduleDirectImage φ).mapIso
      (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) φ).obj N))⟩

end HodgeAtoms.Stack
