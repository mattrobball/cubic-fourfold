module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.nonsep.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
import TauCeti.AlgebraicGeometry.Morphisms.Separated
public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open CategoryTheory.Limits

theorem stableMapFixed_factor_connected {G : StackInGroupoids.{0}} {Y F Q : Scheme.{0}}
    (hG : IsPreconnected (Set.univ : Set (StackPoints G)))
    (ev : StackInGroupoids.Hom G (schemeStack Y))
    (j : Q ⟶ Y) [IsClosedImmersion j] (k : F ⟶ Q)
    [IsOpenImmersion k] [IsClosedImmersion k]
    (h : ∀ (Z : Scheme.{0}) (v : G.toSchPseudofunctor.obj ⟨op Z⟩),
      ∃ l : Z ⟶ Q, l ≫ j = ((ev.app ⟨op Z⟩).toFunctor.obj v).down.as)
    (u : G.toSchPseudofunctor.obj ⟨op S⟩)
    (hu : ∃ l : S ⟶ F, l ≫ k ≫ j = ((ev.app ⟨op S⟩).toFunctor.obj u).down.as)
    (Z : Scheme.{0}) (v : G.toSchPseudofunctor.obj ⟨op Z⟩) :
    ∃ l : Z ⟶ F, l ≫ k ≫ j = ((ev.app ⟨op Z⟩).toFunctor.obj v).down.as := by
  let f : StackPoints G → Y := schemeStackPoint ∘ stackPointsMap ev
  have hc : Continuous f := schemeStackPoint_continuous.comp (Stack.stackPointsMap_continuous ev)
  have he (W : Scheme.{0}) (w : G.toSchPseudofunctor.obj ⟨op W⟩) (x : W) :
      f (StackPoints.ofObj w x) = (show W ⟶ Y from ((ev.app ⟨op W⟩).toFunctor.obj w).down.as) x := by
    unfold f
    rw [Function.comp_apply, stackPointsMap_ofObj_eq, schemeStackPoint_ofObj]
    rfl
  have hr : Set.range f ⊆ Set.range j := by
    rintro _ ⟨p,rfl⟩
    induction p using Quot.ind with
    | mk a =>
      obtain ⟨W,hW,w⟩ := a
      obtain ⟨b,hb⟩ := h W w
      obtain ⟨K,hK,⟨e⟩⟩ := hW
      letI := hK.toField
      let x : W := e.inv ⟨⊥,Ideal.isPrime_bot⟩
      have hh : IsSpecOfField W := ⟨K,hK,⟨e⟩⟩
      refine ⟨b x, ?_⟩
      exact (congrArg (fun a : W ⟶ Y => a x) hb).trans
        ((he W w x).symm.trans (congrArg f (stackPoints_ofObj_eq_mk hh w x)))
  have ht : _root_.IsPreconnected (j ⁻¹' Set.range f) := by
    apply j.isClosedEmbedding.isEmbedding.isInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq_of_subset hr, ← Set.image_univ]
    exact hG.image f hc.continuousOn
  obtain ⟨l,hl⟩ := hu
  let x := IsLocalRing.closedPoint ℂ
  have hk := ht.subset_isClopen (show IsClopen (Set.range k) from
    ⟨k.isClosedEmbedding.isClosed_range,k.isOpenEmbedding.isOpen_range⟩)
    ⟨k (l x), ⟨StackPoints.ofObj u x, (he S u x).trans
      (congrArg (fun a : S ⟶ Y => a x) hl.symm)⟩, l x,rfl⟩
  obtain ⟨b,hb⟩ := h Z v
  have hbk : Set.range b ⊆ Set.range k := by
    rintro _ ⟨z,rfl⟩
    exact hk ⟨StackPoints.ofObj v z,(he Z v z).trans (congrArg (fun a : Z ⟶ Y => a z) hb.symm)⟩
  refine ⟨IsOpenImmersion.lift k b hbk, ?_⟩
  rw [← Category.assoc, IsOpenImmersion.lift_fac, hb]

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (hT : IsSplitTorusOver T)
  (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))

/-- If one point of a component of the fixed stack of stable maps has its marked value in a closed
subvariety whose conormal sheaf is moved by the torus, then the marked value of every family in this
component factors through the subvariety. -/
@[blueprint "HodgeAtoms.stableMapFixed_evaluation_factors"]
theorem stableMapFixed_evaluation_factors (m : Fin n) {L : StackOver S}
    (p : StackOver.Hom L (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver)
    {c : ConnectedComponents (StackPoints L.X)}
    (D : FixedComponentLocalizationInclusion
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) p c)
    (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (motion : (∃ t : 𝟙_ (Over S) ⟶ (T).X,
      let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
      ∃ (ca : i.left ≫ a = 𝟙 _ ≫ i.left) (cb : i.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i.left),
        let M : F.scheme.Modules := i.left.conormal.obj
        let A : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap ca
        let B : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap cb
        Epi (A - B))) :
    let ev := D.component.left.vcomp (p.left.vcomp
      (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m).left)
    ∀ u : (StackOver.ofSlice D.stack.val D.stack.property.1 D.stack.property.2).X.toSchPseudofunctor.obj ⟨op S⟩,
      (∃ l : S ⟶ F.scheme, l ≫ i.left = ((ev.app ⟨op S⟩).toFunctor.obj u).down.as) →
    ∀ (Z : Scheme.{0}) (v : (StackOver.ofSlice D.stack.val D.stack.property.1 D.stack.property.2).X.toSchPseudofunctor.obj ⟨op Z⟩),
      ∃ l : Z ⟶ F.scheme, l ≫ i.left = ((ev.app ⟨op Z⟩).toFunctor.obj v).down.as := by
  intro ev u hu Z v
  obtain ⟨t,ca,cb,hd⟩ := motion
  let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
  let j := equalizer.ι a (𝟙 Y.scheme)
  have hj : IsClosedImmersion j := isClosedImmersion_equalizer_ι Y.structureMap
    (by exact (Over.w _).trans (Category.id_comp _).symm)
  let k := equalizer.lift i.left (show i.left ≫ a = i.left ≫ 𝟙 Y.scheme from ca.trans cb.symm)
  have hk : k ≫ j = i.left := equalizer.lift_ι _ _
  have hkj : IsClosedImmersion (k ≫ j) := hk.symm ▸ ‹IsClosedImmersion i.left›
  have hkc : IsClosedImmersion k := IsClosedImmersion.of_comp_isClosedImmersion k j
  have hn : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  have hnY : IsLocallyNoetherian Y.over.left := hn
  have hq : IsLocallyNoetherian (equalizer a (𝟙 Y.scheme)) := LocallyOfFiniteType.isLocallyNoetherian j
  have hko : IsOpenImmersion k := bigJFixed_conormal_open k
    (bigJFixed_conormal_vanish (hk.trans (Category.id_comp _).symm) ca cb
      (equalizer.condition a (𝟙 Y.scheme)) hd)
  have hfac := stableMapFixed_factor_connected (fixedComponent_preconnected D.isComponent)
    ev j k (by
      intro W w
      have hw := stableMapFixed_evaluation_fixed Y hT n β m p D W w t
      let b := ((ev.app ⟨op W⟩).toFunctor.obj w).down.as
      have hb : b ≫ a = b ≫ 𝟙 Y.scheme := hw.trans (Category.comp_id b).symm
      exact ⟨equalizer.lift b hb, equalizer.lift_ι _ _⟩)
    u (by rw [hk]; exact hu) Z v
  rw [hk] at hfac
  exact hfac

end HodgeAtoms
