module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import StacksFrontier.CategoryTheory.Abelian.SerreClass.AdjunctionEssentialImage
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.BoundedBelowSplitting
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback


local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- An acyclic vector bundle at the left of a short exact sequence
suffices to preserve exactness under ordinary direct image. -/
theorem qrrFlowGRRAcyclicSequence {C M : StackOver (Spec (.of ℂ))}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (data : StackAcyclicPushforwardData π hC hM)
    (N : ModEt[C.X]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) N)
    (hac : StackFibreAcyclic π hC hM N)
    (S : ShortComplex (ModEt[C.X])) (hs : S.ShortExact) (e : S.X₁ ≅ N) :
    (S.map (moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC))).ShortExact := by
  let φ := inducedEtaleRingedToposMorphism π.left hM hC
  let P := moduleDirectImage φ
  have : P.IsRightAdjoint := (modulePullbackDirectImageAdjunction _ _ φ).isRightAdjoint
  have : EnoughInjectives (ModEt[C.X]) := inferInstance
  apply Stacks.CategoryTheory.Functor.shortExact_map_of_isZero_rightDerived_one P hs
  obtain ⟨i⟩ := homologyUnboundedTotalDirectImageSingle φ N 1
  have hz := Stacks.DerivedCategory.isZero_homologyFunctor_obj_singleFunctor_obj
    (P.obj N) (show (0 : ℤ) ≠ (↑(1 : ℕ) : ℤ) by decide)
  exact hz.of_iso ((P.rightDerived 1).mapIso e ≪≫ i.symm ≪≫
    (DerivedCategory.homologyFunctor _ (↑(1 : ℕ) : ℤ)).mapIso (data.iDeg0 N hN hac).symm)

/-- On a glued family the direct image of an acyclic bundle is the kernel
of a surjection from the two branch direct images to the node term. -/
theorem qrrFlowGRRAcyclicNormalization {C M : StackOver (Spec (.of ℂ))}
    {L R : StackInGroupoids.{0}}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (data : StackAcyclicPushforwardData π hC hM)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R)
    (l : StackInGroupoids.Hom L C.X) (r : StackInGroupoids.Hom R C.X)
    (σ : StackInGroupoids.Hom M.X C.X)
    (N : ModEt[C.X]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) N)
    (hac : StackFibreAcyclic π hC hM N) :
    let A := inducedEtaleRingedToposMorphism l hC hL
    let B := inducedEtaleRingedToposMorphism r hC hR
    let Z := inducedEtaleRingedToposMorphism σ hC hM
    let left := (Sheaf.moduleDirectImage A).obj (𝟙_ (ModEt[L]))
    let right := (Sheaf.moduleDirectImage B).obj (𝟙_ (ModEt[R]))
    let node := (Sheaf.moduleDirectImage Z).obj (𝟙_ (ModEt[M.X]))
    let branchL := (Sheaf.moduleDirectImage A).obj
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[L]) A).obj N)
    let branchR := (Sheaf.moduleDirectImage B).obj
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[R]) B).obj N)
    let value := (Sheaf.moduleDirectImage Z).obj
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[M.X]) Z).obj N)
    let P := moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)
    ∀ {a : 𝟙_ (ModEt[C.X]) ⟶ left} {b : 𝟙_ (ModEt[C.X]) ⟶ right}
      {f : left ⟶ node} {g : right ⟶ node} (sq : IsPullback a b f g) [Epi f],
      ∃ (i : P.obj N ⟶ P.obj branchL ⊞ P.obj branchR)
        (p : P.obj branchL ⊞ P.obj branchR ⟶ P.obj value)
        (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact := by
  intro A B Z left right node branchL branchR value P a b f g sq hf
  obtain ⟨S, _, e₁, e₂, e₃, _, hs, _⟩ := bigJFixed_derived hC hM hL hR π.left l r σ N hN sq
  have he := qrrFlowGRRAcyclicSequence π hC hM data N hN hac S hs e₁
  have := preservesBinaryBiproducts_of_preservesBiproducts P
  exact exists_shortExact_of_iso he (P.mapIso e₁.symm)
    ((P.mapBiprod branchL branchR).symm ≪≫ P.mapIso e₂.symm) (P.mapIso e₃.symm)

end HodgeAtoms
