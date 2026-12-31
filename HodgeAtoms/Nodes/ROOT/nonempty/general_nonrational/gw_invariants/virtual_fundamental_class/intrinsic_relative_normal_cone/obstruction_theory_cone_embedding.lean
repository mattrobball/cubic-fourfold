module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.obstructionConeEmbeddingData
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.map_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_homogeneous_presentation
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site


/-- Local finite type of a stack over a base scheme does not depend on the choice
of structure morphism among isomorphic ones: two structure morphisms to a scheme
stack that are isomorphic are equal, since the fibres of a scheme stack are
discrete. -/
private theorem coneEmbedding_finiteType_of_toBaseIso {B : Scheme.{0}}
    {Xstr : StackInGroupoids.{0}}
    {φ ψ : StackInGroupoids.Hom Xstr (schemeStack B)}
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Xstr.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor)) φ ψ)
    (h : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack ⟨Xstr, φ⟩) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack ⟨Xstr, ψ⟩ := by
  have hEq : φ = ψ := hom_schemeStack_eq_of_iso e
  subst hEq
  exact h

set_option cleanup.letToHave false in
/-- The intrinsic cone inclusion from cone descent, followed by the stack morphism
realizing the Picard map of the derived dual of the obstruction theory, is a closed
immersion respecting the descended cone action and the scalar action on the
vector-bundle stack of the obstruction complex. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding"]
theorem obstructionTheoryConeEmbedding.{u₁, u₂} {Base : Scheme.{0}} [IsLocallyNoetherian Base]
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (h0 : IsIso
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))) 0).map φ))
    (hm1 : Epi
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))) (-1)).map φ)) :
    Nonempty (ObstructionTheoryConeEmbeddingData.{u₁, u₂} S hS smoothS finiteS F hF hStk site
      p pOver relativeDM finiteX joint a hX A E hE φ
      (Classical.choice (intrinsicConeDescentData_nonempty.{u₁, u₂} F hF hStk site S hS smoothS finiteS
        p pOver relativeDM finiteX joint a hX A))) := by
  let X := StackOver.ofSlice F hF hStk
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let L := A.cotangentObject hX hS
  let ambPic := dmStackDualPicard F hF hStk site hX v L
  let tgtPic := dmStackDualPicard F hF hStk site hX v E
  let Ecal := obstructionTargetEcal F hF hStk site hX E hE
  let targetModel : Ecal.toSchPseudofunctor.CoGrothendieck ⥤ tgtPic.CoGrothendieck :=
    sliceExtensionTotalComparison (obstructionTargetG F hF hStk site hX E hE) ⋙
      (obstructionTargetModel F hF hStk site hX E hE).functor
  let d := Classical.choice (intrinsicConeDescentData_nonempty.{u₁, u₂} F hF hStk site S hS smoothS finiteS
    p pOver relativeDM finiteX joint a hX A)
  let m := Classical.choice (obstructionTheoryConeEmbeddingMapData S hS smoothS finiteS
    F hF hStk site p pOver relativeDM finiteX joint hX a A E hE φ h0 hm1 d)
  let coneData := d.coneWitness.coneWithAction.1
  let coneAction := d.coneWitness.coneWithAction.2
  let trunc :=
    (goodTruncationArrow (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))).obj
      ((DerivedCategory.Q (C := SheafOfModules.{1}
        (ringCatSheaf (FlatRing(site))))).objPreimage
        ((DmStackDualComplex F hF hStk site hX v
          (HodgeAtoms.derivedSheafMonoidalClosedData
            (site.structureSheafAsSmall.{0, 1, 1}))).obj (op E)))
  let A_pred : (Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck) → Prop :=
    fun model => model.functor = targetModel
  let B_pred : (ambPic ⟶ tgtPic) → Prop :=
    fun picardMap => IsDerivedDualPicardMap F hF hStk site hX v E L φ picardMap
  let C_pred : (Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck) →
      (ambPic ⟶ tgtPic) → StackInGroupoids.Hom coneData.ambient Ecal → Prop :=
    fun model picardMap dualMap => Nonempty
      (coneData.ambientComparison ⋙ Pseudofunctor.CoGrothendieck.map picardMap ≅
        Pseudofunctor.CoGrothendieck.map dualMap ⋙ targetModel)
  let P_pred : (π : Ecal.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) →
      HodgeAtoms.Cones.PointedContractingA1Action X.X Ecal π X.toBase →
      (Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck) → Prop :=
    fun π action model => ComparesDerivedPicardScalarAction F hF hStk site trunc
      (V := Ecal) (π := π) action tgtPic
          (dmStackDualPicardZero F hF hStk site hX v E) model
  refine (obstructionTheoryConeEmbeddingImageAssembly F hF hStk hX ambPic tgtPic
    coneData coneAction (A := A_pred) (B := B_pred) (C := C_pred) (P := P_pred)
    (R := fun _ _ _ _ _ _ => True)
    m.core.model m.core.picardMap m.core.dualMap m.core.π m.core.action m.core.embedding
    m.core.modelEq m.core.derived m.core.ambientSquare m.core.embeddingEq m.core.closed m.core.projectionIso m.core.scalarComp
    trivial
    (fun model π action hScalar D hD =>
      dualPicardInvariantSubstackHomogeneousPresentation F hF hStk site hX
        (coneEmbedding_finiteType_of_toBaseIso
          (Xstr := (StackOver.ofSlice F hF hStk).X) pOver finiteX)
        v (HodgeAtoms.Stack.isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos
          F hF hStk site hX)
        E hE π action model hScalar D hD)).elim ?_
  rintro image ⟨e, h⟩
  let imageCore : ObstructionTheoryConeEmbeddingImageCore.{u₁, u₂} S hS smoothS finiteS F hF hStk
      site p pOver relativeDM finiteX joint a hX A E hE φ d m := {
    image := image
    e := e
    embeddingImage := h.2.2.2.1
    imageProjectionIso := h.2.2.2.2.2.1
  }
  let imageAux : ObstructionTheoryConeEmbeddingImageAux.{u₁, u₂} S hS smoothS finiteS F hF hStk
      site p pOver relativeDM finiteX joint a hX A E hE φ d m imageCore := {
    eInclIso := h.2.2.2.2.2.2.1
    eProjIso := h.2.2.2.2.2.2.2.1
    imageScalarComp := h.2.2.2.2.2.2.2.2
  }
  exact ⟨{
    descentData := d
    descentDataEq := rfl
    mapData := m
    imageCore := imageCore
    imageAux := imageAux
  }⟩
end HodgeAtoms
