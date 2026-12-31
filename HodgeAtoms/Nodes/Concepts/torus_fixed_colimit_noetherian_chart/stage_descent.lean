module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map
import HodgeAtoms.Nodes.«def».stack_layer.stackification.fppf_local
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit.legs_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.faithful
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms


/-- A colimit object comes from stage i if its representatives at refinements of i
locally lift through the transition out of i. -/
theorem torusFixedStage_descent
    {S : Scheme.{u}} {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    [IsFiltered (TorusReparametrizations T)] (R : ReparametrizedHomotopyFixedData X A)
    (i : TorusReparametrizations T) :
    (∀ V : Over S, ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor.Full ∧
      ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor.Faithful) ∧
    ∀ (V : Over S) (y : R.colimit.stackification.stack.val.obj ⟨op V⟩),
      (∀ (W : Over S) (g : W ⟶ V) (m : TorusReparametrizations T) (a : i ⟶ m)
        (z : (R.stages.diagram.obj ⟨m⟩).val.obj ⟨op W⟩),
        Nonempty (((R.colimit.cocone.leg m).hom.app ⟨op W⟩).toFunctor.obj z ≅
          (R.colimit.stackification.stack.val.map g.op.toLoc).toFunctor.obj y) →
        ((R.stages.diagram.map ⟨a⟩).hom.app ⟨op W⟩).toFunctor.essImage z) →
      ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor.essImage y := by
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
  refine ⟨hℓ i, ?_⟩
  intro V y hLift
  have : (D.obj ⟨i⟩).val.IsStack J := (D.obj ⟨i⟩).property.2
  have : L.val.IsStack J := L.property.2
  have : L.val.IsPrestack J := inferInstance
  have hloc : (P.cocone.leg i).hom.localImageSieve y ∈ J V := by
    have := P.stackification.fppf_isLocallyEssSurj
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

    obtain ⟨cb⟩ := hcompare j m b W x
    obtain ⟨x', ⟨e'⟩⟩ := hLift W g m a
      (((D.map ⟨b⟩).hom.app ⟨op W⟩).toFunctor.obj x) ⟨cb ≪≫ c'⟩
    obtain ⟨ca⟩ := hcompare i m a W x'
    refine ((P.cocone.leg i).hom.mem_localImageSieve_iff y g).2 ⟨x', ⟨?_⟩⟩
    exact ca.symm ≪≫ ((P.cocone.leg m).hom.app ⟨op W⟩).toFunctor.mapIso e' ≪≫ cb ≪≫ c'
  let B := (P.cocone.leg i).hom.localImageSieve y
  have := ((D.obj ⟨i⟩).val.isStackFor' B hloc).essSurj
  exact (P.cocone.leg i).hom.mem_essImage_of_toDescentData _
    (fun W => by
      have := (hℓ i W).1
      have := (hℓ i W).2
      exact Functor.FullyFaithful.ofFullyFaithful _)
    (L.val.isPrestackFor' B hloc).fullyFaithful y
    (fun j => ((P.cocone.leg i).hom.mem_localImageSieve_iff y _).1 j.property)

end HodgeAtoms
