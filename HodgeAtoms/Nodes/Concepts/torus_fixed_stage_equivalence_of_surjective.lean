module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.stackification.fppf_local
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit.legs_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.faithful
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.refinement_ess_surj
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.lift
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A stage meeting every point of the colimit represents the colimit stack. -/
@[blueprint "torus_fixed_stage_equivalence_of_surjective"]
theorem torusFixedStage_equivalence_of_surjective
    {S : Scheme.{u}} {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLfp :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩))))
    (i : TorusReparametrizations T) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X A,
    let f := Classical.choose (Stack.points_map_continuous (R.stageToColimitOver i).left)
    Function.Surjective f →
      ∀ U : (Over S)ᵒᵖ,
        (((stackUnderlying (Scheme.fppfTopology.over S)).map
          (R.colimit.cocone.leg i)).app ⟨U⟩).toFunctor.IsEquivalence := by
  intro R f hsurj U
  have : IsFiltered (TorusReparametrizations T) := (torusReparametrizations_isFiltered hT).1
  obtain ⟨powers, _, hcof, _⟩ := (torusReparametrizations_isFiltered hT).2
  let D := R.stages.diagram
  let P := R.colimit
  let L := P.stackification.stack
  let J := Scheme.fppfTopology.over S
  have htfull (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S) :
      ((D.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.Full :=
    torusFixedRefinement_sliceFull X A R.stages a (op V)
  have htfaith (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S) :
      ((D.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.Faithful :=
    torusFixedRefinement_faithful R.stages V a
  have hpw (V : Over S) := P.leg_app_fullyFaithful powers hcof V
    (fun k m a => htfull k m a V) (fun k m a => htfaith k m a V)
  have hl (k : TorusReparametrizations T) :
      (P.cocone.leg k).hom = P.pointwiseCocone.leg k ≫ P.stackification.η :=
    P.isBicolimit.1 k
  have hℓ (k : TorusReparametrizations T) (V : Over S) :
      ((P.cocone.leg k).hom.app ⟨op V⟩).toFunctor.Full ∧
        ((P.cocone.leg k).hom.app ⟨op V⟩).toFunctor.Faithful := by
    have : ((D.comp (stackUnderlying J)).obj ⟨k⟩).IsStack J := (D.obj ⟨k⟩).property.2
    rw [hl k]
    exact Stackification.fppf_comp_fullyFaithful (P.pointwiseCocone.leg k)
      (fun a => ((hpw a.as.unop).1 k).1) (fun a => ((hpw a.as.unop).1 k).2) P.stackification V
  have hcompare (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S)
      (x : (D.obj ⟨k⟩).val.obj ⟨op V⟩) :
      Nonempty (((P.cocone.leg m).hom.app ⟨op V⟩).toFunctor.obj
          (((D.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.obj x) ≅
        ((P.cocone.leg k).hom.app ⟨op V⟩).toFunctor.obj x) := by
    have θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
      (⟨op V⟩ : LocallyDiscrete (Over S)ᵒᵖ)).toPrelaxFunctor.map₂Iso
      ((stackUnderlying J).toPrelaxFunctor.map₂Iso (P.cocone.compare a))
    exact ⟨(Cat.Hom.toNatIso θ).app x⟩
  have hess (m : TorusReparametrizations T) (a : i ⟶ m) (W : Over S) :
      ((D.map ⟨a⟩).hom.app ⟨op W⟩).toFunctor.EssSurj :=
    torusFixedRefinement_essSurj_of_points X A hDM hQS hLfp R.stages a
      (fun W z w => torusFixedStage_exists_lift_of_surjective R a (fun V => hℓ m V) hsurj W z w) W
  have hloc : (P.cocone.leg i).hom.IsLocallyEssSurj J := by
    have := P.stackification.fppf_isLocallyEssSurj
    refine (P.cocone.leg i).hom.isLocallyEssSurj_iff_localImageSieve_mem.2 fun {V} y => ?_
    refine J.superset_covering ?_ (P.stackification.η.localImageSieve_mem (J := J) y)
    intro W g hg
    obtain ⟨q, ⟨c⟩⟩ := (P.stackification.η.mem_localImageSieve_iff y g).1 hg
    obtain ⟨j, x, ⟨d⟩⟩ := (hpw W).2 q
    have c' : ((P.cocone.leg j).hom.app ⟨op W⟩).toFunctor.obj x ≅
        (L.val.map g.op.toLoc).toFunctor.obj y := by
      rw [hl j]
      exact (P.stackification.η.app ⟨op W⟩).toFunctor.mapIso d ≪≫ c
    let m := IsFiltered.max i j
    let a : i ⟶ m := IsFiltered.leftToMax i j
    let b : j ⟶ m := IsFiltered.rightToMax i j
    have := hess m a W
    let x' := ((D.map ⟨a⟩).hom.app ⟨op W⟩).toFunctor.objPreimage
      (((D.map ⟨b⟩).hom.app ⟨op W⟩).toFunctor.obj x)
    have e' := ((D.map ⟨a⟩).hom.app ⟨op W⟩).toFunctor.objObjPreimageIso
      (((D.map ⟨b⟩).hom.app ⟨op W⟩).toFunctor.obj x)
    obtain ⟨ca⟩ := hcompare i m a W x'
    obtain ⟨cb⟩ := hcompare j m b W x
    refine ((P.cocone.leg i).hom.mem_localImageSieve_iff y g).2 ⟨x', ⟨?_⟩⟩
    exact ca.symm ≪≫ ((P.cocone.leg m).hom.app ⟨op W⟩).toFunctor.mapIso e' ≪≫ cb ≪≫ c'
  obtain ⟨V⟩ := U
  have : (D.obj ⟨i⟩).val.IsStack J := (D.obj ⟨i⟩).property.2
  have : L.val.IsStack J := L.property.2
  have := hloc
  exact CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj
    (P.cocone.leg i).hom (J := J)
    (fun V' => by
      have := (hℓ i V').1
      have := (hℓ i V').2
      exact Functor.FullyFaithful.ofFullyFaithful _) V

end HodgeAtoms
