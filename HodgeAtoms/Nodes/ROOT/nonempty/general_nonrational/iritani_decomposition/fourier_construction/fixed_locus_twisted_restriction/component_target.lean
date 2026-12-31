module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A map from a nonempty connected stack landing in a smooth closed subscheme
of the target lands in a single smooth projective component, on arbitrary families. -/
theorem bigJFixed_component_target {G : StackInGroupoids.{0}}
    (hG : IsPreconnected (Set.univ : Set (StackPoints G))) (p : StackPoints G)
    {Y : SmoothProjectiveComplexVariety} (ev : StackInGroupoids.Hom G (schemeStack Y.scheme))
    {Q : Over S} [Smooth Q.hom] (i : Q ⟶ Y.over) [IsClosedImmersion i.left]
    (h : ∀ (W : Scheme.{0}) (v : G.toSchPseudofunctor.obj ⟨op W⟩),
      ∃ l : W ⟶ Q.left, l ≫ i.left = ((ev.app ⟨op W⟩).toFunctor.obj v).down.as) :
    ∃ (Z : SmoothProjectiveComplexVariety) (k : Z.over ⟶ Q), IsClosedImmersion k.left ∧
      ∀ (W : Scheme.{0}) (v : G.toSchPseudofunctor.obj ⟨op W⟩),
        ∃ l : W ⟶ Z.scheme, l ≫ k.left ≫ i.left = ((ev.app ⟨op W⟩).toFunctor.obj v).down.as := by
  let j : Q.left ⟶ Y.scheme := i.left
  have hj : IsClosedImmersion j := ‹IsClosedImmersion i.left›
  let f : StackPoints G → Y.scheme := schemeStackPoint ∘ stackPointsMap ev
  have hc : Continuous f := schemeStackPoint_continuous.comp (Stack.stackPointsMap_continuous ev)
  have he (W : Scheme.{0}) (w : G.toSchPseudofunctor.obj ⟨op W⟩) (x : W) :
      f (StackPoints.ofObj w x) = (show W ⟶ Y.scheme from ((ev.app ⟨op W⟩).toFunctor.obj w).down.as) x := by
    change schemeStackPoint (stackPointsMap ev (StackPoints.ofObj w x)) = _
    rw [stackPointsMap_ofObj_eq, schemeStackPoint_ofObj]
    rfl
  have hr : Set.range f ⊆ Set.range j := by
    rintro _ ⟨p,rfl⟩
    induction p using Quot.ind with
    | mk a =>
      obtain ⟨W,hW,w⟩ := a
      obtain ⟨b,hb⟩ := h W w
      obtain ⟨K,hK,⟨e⟩⟩ := hW
      let := hK.toField
      let x : W := e.inv ⟨⊥,Ideal.isPrime_bot⟩
      have hh : IsSpecOfField W := ⟨K,hK,⟨e⟩⟩
      refine ⟨b x, ?_⟩
      exact (congrArg (fun a : W ⟶ Y.scheme => a x) hb).trans
        ((he W w x).symm.trans (congrArg f (stackPoints_ofObj_eq_mk hh w x)))
  have ht : _root_.IsPreconnected (j ⁻¹' Set.range f) := by
    apply j.isClosedEmbedding.isEmbedding.isInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq_of_subset hr, ← Set.image_univ]
    exact hG.image f hc.continuousOn
  obtain ⟨x,hx⟩ := hr (Set.mem_range_self p)
  have hn : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  let A : Q.left.Opens := ⟨connectedComponent x,
    Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian _⟩
  have hcA : IsClosedImmersion A.ι := A.isClosedImmersion_ι_iff.mpr isClosed_connectedComponent
  have ha : ConnectedSpace A.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := x))
  have hint := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (A.ι ≫ Q.hom)
  have hproj : IsProjective (A.ι ≫ Q.hom) := by
    rw [← Over.w i,← Category.assoc]
    obtain ⟨P⟩ := Y.projective.nonempty_presentation
    have := P.isClosedImmersion
    refine ⟨⟨⟨P.ambientDimension, (A.ι ≫ i.left) ≫ P.immersion, ?_⟩⟩⟩
    rw [Category.assoc _ P.immersion, P.immersion_toBase]
    rfl
  let Z : SmoothProjectiveComplexVariety := { scheme := A.toScheme, structureMap := A.ι ≫ Q.hom }
  let k : Z.over ⟶ Q := Over.homMk A.ι rfl
  refine ⟨Z,k,hcA,?_⟩
  intro W v
  obtain ⟨b,hb⟩ := h W v
  have sub : Set.range b ⊆ Set.range A.ι := by
    rw [A.range_ι]
    rintro _ ⟨z,rfl⟩
    apply ht.subset_connectedComponent (show x ∈ j ⁻¹' Set.range f from ⟨p,hx.symm⟩)
    exact ⟨StackPoints.ofObj v z,(he W v z).trans (congrArg (fun a : W ⟶ Y.scheme => a z) hb.symm)⟩
  refine ⟨IsOpenImmersion.lift A.ι b sub,?_⟩
  change _ ≫ A.ι ≫ i.left = _
  rw [← Category.assoc,IsOpenImmersion.lift_fac,hb]
end HodgeAtoms
