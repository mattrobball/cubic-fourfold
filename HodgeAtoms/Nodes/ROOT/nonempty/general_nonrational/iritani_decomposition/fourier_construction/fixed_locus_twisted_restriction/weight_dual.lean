module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import StacksFrontier.CategoryTheory.Monoidal.Rigid
import StacksFrontier.Algebra.Homology.ShortComplex.ShortExactMkOfIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- Dualize a single exact sequence, using the ordinary realizations
of the first two duals and the specified dual description of the quotient. -/
theorem bigJFixed_weight_dual (Z : StackInGroupoids.{0}) (hZ : IsDeligneMumford Z)
    (A E B : StackFiniteLocallyFreeModule Z)
    (U V M : DifferentialStackModules Z)
    (hu : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Z.toSchPseudofunctor)) U)
    (hv : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Z.toSchPseudofunctor)) V)
    (hi : Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ U.dual))
    (hj : Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ V.dual))
    (hk : Nonempty (M ≅ ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale A)).dual))
    (hs : ∃ (f : U ⟶ V) (g : V ⟶ M) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact) :
    ∃ (f : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale E)
      (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale B)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  classical
  haveI := HodgeAtoms.Stack.etaleSite_hasPullbacks Z.toSchPseudofunctor
  haveI : ∀ X : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
      HasSheafify ((etaleTopology Z.toSchPseudofunctor).over X) AddCommGrpCat.{1} :=
    fun X => by infer_instance
  haveI : ∀ X : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
      ((etaleTopology Z.toSchPseudofunctor).over X).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun X => by infer_instance
  haveI : ∀ (X : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (W : Over X),
      HasSheafify (((etaleTopology Z.toSchPseudofunctor).over X).over W)
        AddCommGrpCat.{1} :=
    fun X W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (X : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (W : Over X),
      (((etaleTopology Z.toSchPseudofunctor).over X).over W).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun X W => by infer_instance
  -- Step 1: `J(A)` is finite locally free.
  obtain ⟨qA, hqA1, hqA2⟩ :=
    HodgeAtoms.Stack.stackFiniteLocallyFree_toEtale_finiteLocalFrames hZ A
  haveI : qA.IsLocallyFreeData := hqA1
  haveI : qA.IsFiniteType := hqA2
  have hAet : SheafOfModules.isFiniteLocallyFree (structureSheaf Z.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale A) :=
    ⟨qA.isLocallyFree, qA.isFinitePresentation⟩
  have hJA : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A)) :=
    HodgeAtoms.Stack.restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison Z) _ hAet
  obtain ⟨f₀, g₀, w₀, h₀⟩ := hs
  obtain ⟨eB⟩ := hi
  obtain ⟨eE⟩ := hj
  obtain ⟨eM⟩ := hk
  -- Step 2: `M` is finite locally free, so dualize `hs`.
  haveI : ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale A)).IsLocallyFree := hJA.1
  haveI : ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale A)).IsFinitePresentation := hJA.2
  have hdualJA : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))
      (((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A)).dual) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A))
  have hM : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M :=
    (SheafOfModules.isFiniteLocallyFree _).prop_of_iso eM.symm hdualJA
  haveI : M.IsLocallyFree := hM.1
  haveI : M.IsFinitePresentation := hM.2
  obtain ⟨hz0, hsex⟩ := HodgeAtoms.shortExactDualOfLocallyFree f₀ g₀ w₀ h₀
  -- Step 3: identify `M.dual` with `J(A)` and transport the dual sequence.
  have hIsoDT : IsIso (TauCeti.dualTensorIhom
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A))) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree
      (R := structureSheafCommRing Z.toSchPseudofunctor) _ hJA
  haveI := hIsoDT
  haveI : ExactPairing
      (((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A)).dual)
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A)) :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom
  have eDouble : (((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A)).dual).dual ≅
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale A)) :=
    (Stacks.CategoryTheory.rightDualIsoIhomUnit _ _).symm
  have eMdual : M.dual ≅ ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale A)) :=
    (SheafOfModules.dualIso (R := structureSheafCommRing Z.toSchPseudofunctor) eM) ≪≫ eDouble
  obtain ⟨f₁, g₁, w₁, h₁⟩ := HodgeAtoms.exists_shortExact_of_iso hsex eMdual.symm eE eB
  -- Step 4: preimages under `J` give the sequence over the étale ring sheaf.
  obtain ⟨w₂, h₂⟩ := Stacks.CategoryTheory.ShortComplex.exists_shortExact_mk_of_map
    (SheafOfModules.restrictScalars (structureSheafComparison Z).hom)
    ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).preimage f₁)
    ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).preimage g₁)
    ⟨by simpa only [Functor.map_preimage] using w₁,
     by simpa only [Functor.map_preimage] using h₁⟩
  exact ⟨_, _, w₂, h₂⟩

end HodgeAtoms
