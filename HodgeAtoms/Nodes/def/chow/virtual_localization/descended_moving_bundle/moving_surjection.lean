module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restricted_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.moving_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.degree_zero.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cohomology.api


public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
seal DerivedCategory.Q in
/-- The compatible map to a module in degree zero induces an equivariant surjection onto its moving part. -/
theorem movingSurjectionOfSquare {k : Type u} [Field k]
    {F : FppfSliceStack Pt[k]} {hf : IsSeparatedDMFiniteType (OnBase F)}
    {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (R : MovingTwoTermPresentation F hf K) :
    let T := splitTorusOver Pt[k] (ULift.{u} (Fin 1))
    let hF := hf.1
    let hP := groupSchemeActionProduct_isDeligneMumford T (OnBase F) hF
    let hT := groupSchemeActionTriple_isDeligneMumford T (OnBase F) hF
    let act := trivialDmStackGroupAction T F
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X := groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
    let O := ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)
    ∀ {M N : DifferentialStackModules (OnBase F).X}
      (m : DmStackModuleLinearization Pt[k] T.X hF act hP hT M)
      (n : DmStackModuleLinearization Pt[k] T.X hF act hP hT N)
      (qn : SheafOfModules.isQuasicoherent O N)
      (d : M ⟶ N) (u : M ≅ moduleMovingSubsheaf 1 F hF N qn n),
      u.hom ≫ moduleMovingSubsheafInclusion 1 F hF N qn n = d →
      IsEquivariantModuleHom 1 F hF m n d →
      ∀ (φ : K ⟶ dmDegreeZero N),
        IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules (OnBase F).X) 0).map φ) →
        let β := (dmModulePullback p hF hP).map (eqToHom (rfl : N = N).symm) ≫ n.lin.hom ≫
          (dmModulePullback act.smul hF hP).map (eqToHom (rfl : N = N))
        (dmStackDerivedPullback p hF hP).map φ ≫ dmDegreeZeroPullback p hF hP N ≫
          (DerivedCategory.singleFunctor _ 0).map β =
          R.descent.descentIso.hom ≫ (dmStackDerivedPullback act.smul hF hP).map φ ≫
            dmDegreeZeroPullback act.smul hF hP N →
        ∃ q : R.bundles.complex.X 0 ⟶ M, Epi q ∧ IsEquivariantModuleHom 1 F hF (R.bundles.lin 0) m q ∧
          DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (q ≫ d)) =
            R.degreeZeroToComplex ≫ φ := by
  intro T hF hP hT act p O M N m n qn d u hu hd φ hφ β hs
  refine (DerivedWeightCohomologyCompat.movingCokernel 1 F hF (K := K) R.descent
    R.weights R.movingDescent R.bundles R.movingIncl_equivariant R.twoTerm
    (derivedWeight_cohomology 1 F hF R.descent) m n qn d u hu hd rfl φ hφ hs).elim
      fun j h => h.elim fun q h => h.elim fun _ h => ?_
  refine ⟨q, h.2.2.2.2.1, h.2.2.1, ?_⟩
  have hQ := h.2.1
  rw [R.degreeZeroToComplex_eq j h.1, Category.assoc, Category.assoc]
  rw [eqToHom_refl, Category.comp_id] at hQ
  exact hQ.symm


end HodgeAtoms
