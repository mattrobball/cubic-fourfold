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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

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

/-- Ordinary base change over an arbitrary Deligne-Mumford stack for an
acyclic bundle on a nodal family. Degree zero on the new family needs
no additional vanishing hypothesis. -/
theorem qrrFlowGRRDerivedComparison {C M : StackOver (Spec (.of ℂ))}
    {Y T : StackInGroupoids.{0}}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (data : StackAcyclicPushforwardData π hC hM)
    (hf : IsRepresentableWith (fun _ _ _ => True) π.left)
    (U : NodalSchemeChart π.left)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {g : StackInGroupoids.Hom T M.X} {k : StackInGroupoids.Hom Y C.X}
    {q : StackInGroupoids.Hom Y T}
    (sq : TwoCartesianSquareAt (Y := Y.toSchPseudofunctor) π.left g k q)
    (N : ModEt[C.X]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) N)
    (hac : StackFibreAcyclic π hC hM N) :
    let P := moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)
    let Q := moduleDirectImage (inducedEtaleRingedToposMorphism q hT hY)
    let G := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism g hM hT)
    let K := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism k hC hY)
    Nonempty (G.obj (P.obj N) ≅ Q.obj (K.obj N)) := by
  intro P Q G K
  let φ := inducedEtaleRingedToposMorphism g hM hT
  let ψ := inducedEtaleRingedToposMorphism k hC hY
  let δ := inducedEtaleRingedToposMorphism q hT hY
  have : Q.IsRightAdjoint := (modulePullbackDirectImageAdjunction _ _ δ).isRightAdjoint
  have : EnoughInjectives (ModEt[Y]) := inferInstance
  have := singlePullbackIsIsoOfFiniteLocallyFree _ _ φ (P.obj N) (data.finite N hN hac)
  have := singlePullbackIsIsoOfFiniteLocallyFree _ _ ψ N hN
  have hbc := nodalCartesianDerivedComparison_isIso_single sq hC hM hY hT hf U het hsurj N hN 0
  let e := (asIso (ringedToposSinglePullbackComparison φ 0 (P.obj N))).symm ≪≫
    (ringedToposTotalLeftPullback _ _ φ).mapIso (data.iDeg0 N hN hac) ≪≫
    (@asIso _ _ _ _ _ hbc) ≪≫
    (unboundedTotalDirectImage δ).mapIso (asIso (ringedToposSinglePullbackComparison ψ 0 N))
  obtain ⟨i⟩ := homologyUnboundedTotalDirectImageSingle δ (K.obj N) 0
  exact ⟨((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModEt[T]) 0).app
    (G.obj (P.obj N))).symm ≪≫ (DerivedCategory.homologyFunctor (ModEt[T]) 0).mapIso e ≪≫
    i ≪≫ Q.rightDerivedZeroIsoSelf.app (K.obj N)⟩

end HodgeAtoms
