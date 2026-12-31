module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- Global sections at the identity étale object are fully faithful on finite locally
free modules over an affine scheme: a morphism of finite locally free étale modules
is determined by its map on global sections, and every linear map between the
global sections comes from a unique morphism. -/
@[blueprint "affine_etale_gamma_bijective"]
theorem affineEtaleGamma_bijective
    (W : Scheme.{u}) [IsAffine W]
    {F G : SheafOfModules.{u + 1} (EtaleRing(W))}
    (hF : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) F)
    (hG : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) G) :
    let U := ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object
    let Γ := SheafOfModules.evaluation (EtaleRing(W)) (op U)
    Function.Bijective (fun φ : F ⟶ G => Γ.map φ) := by
  classical
  let T := schemeEtaleObj W (𝟙 W)
  let O := structureSheaf (schemeStack W).toSchPseudofunctor
  have hX : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ hX
  haveI : HasSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ X : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor,
      HasSheafify ((etaleTopology (schemeStack W).toSchPseudofunctor).over X)
        AddCommGrpCat.{u + 1} :=
    fun X => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let E := SheafOfModules.restrictScalars (structureSheafComparison (schemeStack W)).inv
  haveI : E.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars _
  have hfree : SheafOfModules.isFiniteLocallyFree O (E.obj F) :=
    restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison (schemeStack W)).symm F hF
  haveI : (E.obj F).IsLocallyFree := hfree.1
  have hqc : (E.obj F).IsQuasicoherent := inferInstance
  have hb : Function.Bijective (fun f : E.obj F ⟶ E.obj G =>
      (SheafOfModules.evaluation O (op T)).map f) :=
    affineEtaleTerminal_evaluation_bijective W inferInstance (E.obj F) (E.obj G) hqc
  let e := (((sheafToPresheaf _ _).mapIso (structureSheafComparison (schemeStack W)).symm).app
    (op T)).ringCatIsoToRingEquiv
  let K := ModuleCat.restrictScalars e.toRingHom
  haveI : K.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  have hE : Function.Bijective (fun f : F ⟶ G => E.map f) :=
    (Functor.FullyFaithful.ofFullyFaithful E).map_bijective F G
  have hK := (Functor.FullyFaithful.ofFullyFaithful K).map_bijective
    ((SheafOfModules.evaluation (EtaleRing(W)) (op T)).obj F)
    ((SheafOfModules.evaluation (EtaleRing(W)) (op T)).obj G)
  have hcomp : ∀ f : F ⟶ G,
      K.map ((SheafOfModules.evaluation (EtaleRing(W)) (op T)).map f) =
        (SheafOfModules.evaluation O (op T)).map (E.map f) := by
    intro f
    rfl
  change Function.Bijective (fun f : F ⟶ G =>
    (SheafOfModules.evaluation (EtaleRing(W)) (op T)).map f)
  constructor
  · intro f g h
    apply hE.injective
    apply hb.injective
    change (SheafOfModules.evaluation O (op T)).map (E.map f) =
      (SheafOfModules.evaluation O (op T)).map (E.map g)
    change (SheafOfModules.evaluation (EtaleRing(W)) (op T)).map f =
      (SheafOfModules.evaluation (EtaleRing(W)) (op T)).map g at h
    exact (hcomp f).symm.trans ((congrArg K.map h).trans (hcomp g))
  · intro g
    obtain ⟨f', hf'⟩ := hb.surjective (K.map g)
    obtain ⟨f, rfl⟩ := hE.surjective f'
    refine ⟨f, hK.injective ?_⟩
    change (SheafOfModules.evaluation O (op T)).map (E.map f) = K.map g
    exact hf'

end HodgeAtoms
