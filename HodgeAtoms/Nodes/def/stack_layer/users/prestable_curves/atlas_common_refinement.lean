module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.space_rep_point_fibre_pullback

/-!
# Common smooth refinements of two smooth atlases through a geometric point

For an algebraic stack `X` over all schemes, two smooth atlases `A : h_U ⟶ X`, `A' : h_{U'} ⟶ X`
and a geometric point `x : h_{Spec K} ⟶ X` with lifts `u : Spec K ⟶ U`, `u' : Spec K ⟶ U'`, an
étale chart `W` of the algebraic space representing `h_U ×_X h_{U'}` is smooth over both atlases,
contains a point over `(u, u')`, and its fibres over `x` give étale presentations of the algebraic
spaces representing `h_U ×_X h_{Spec K}` and `h_{U'} ×_X h_{Spec K}`.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Swapping the two legs of a represented 2-fibre product `h_S ×_G h_T` gives a representation
of `h_T ×_G h_S` on the same algebraic space, with the two pointwise projections exchanged. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.swapped_representation"]
theorem atlas_pair_common_smooth_refinement_chart_projection_swapped_representation
    {S T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    (f : (schemeStack S).toSchPseudofunctor.StrongTrans G)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (O : SpaceRep f t) :
    ∃ O' : SpaceRep t f, ∃ hspace : O'.space = O.space,
      ∀ (b : Scheme.{u}ᵒᵖ) (x : O'.space.obj b),
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b
          ((O.equiv b).obj (ULift.up (Discrete.mk (hspace ▸ x)))).fst =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b
          ((O'.equiv b).obj (ULift.up (Discrete.mk x))).snd := by
  classical
  obtain ⟨s, -, eF, -⟩ := (twoFibreProduct_rebracket.{u, u + 1} f t f).2
  have hs (b : Scheme.{u}ᵒᵖ) : (s.hom.app ⟨b⟩).toFunctor.IsEquivalence := by
    have η : 𝟭 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj ⟨b⟩) ≅
        (s.hom.app ⟨b⟩).toFunctor ⋙ (s.inv.app ⟨b⟩).toFunctor :=
      { hom := (s.unit.hom.as.app ⟨b⟩).toNatTrans
        inv := (s.unit.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun Γ => (Γ.as.app ⟨b⟩).toNatTrans) s.unit.hom_inv_id
        inv_hom_id := congrArg (fun Γ => (Γ.as.app ⟨b⟩).toNatTrans) s.unit.inv_hom_id }
    have ε : (s.inv.app ⟨b⟩).toFunctor ⋙ (s.hom.app ⟨b⟩).toFunctor ≅
        𝟭 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} t f).obj ⟨b⟩) :=
      { hom := (s.counit.hom.as.app ⟨b⟩).toNatTrans
        inv := (s.counit.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun Γ => (Γ.as.app ⟨b⟩).toNatTrans) s.counit.hom_inv_id
        inv_hom_id := congrArg (fun Γ => (Γ.as.app ⟨b⟩).toNatTrans) s.counit.inv_hom_id }
    exact Functor.IsEquivalence.mk' (s.inv.app ⟨b⟩).toFunctor η ε
  let O' : SpaceRep t f :=
    { space := O.space
      isAlgebraicSpace := O.isAlgebraicSpace
      equiv := fun b => O.equiv b ⋙ (s.hom.app ⟨b⟩).toFunctor
      isEquivalence := fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (O.equiv b)
          (s.hom.app ⟨b⟩).toFunctor (O.isEquivalence b) (hs b)
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (O.naturality u) (s.hom.app ⟨b'⟩).toFunctor ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (O.equiv b) (Cat.Hom.toNatIso (s.hom.naturality u.toLoc)) ≪≫
          (Functor.associator _ _ _).symm }
  refine ⟨O', rfl, ?_⟩
  intro b x
  exact (Pseudofunctor.ofPresheaf.eq_of_hom (X := b)
    ((eF.hom.as.app ⟨b⟩).toNatTrans.app ((O.equiv b).obj (ULift.up (Discrete.mk x))))).symm

/-- An étale scheme presentation of the represented overlap `h_U ×_X h_{U'}` of two smooth
atlases, with its universal object `(p, p', e_W)`, has smooth projections `p` and `p'`. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.projection_smoothness"]
theorem atlas_pair_common_smooth_refinement_chart_projection_smoothness
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (A A' : SmoothAtlas X.toSchPseudofunctor)
    (O : SpaceRep A.map A'.map) (piO : EtalePresentation O.space)
    (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
    (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
      (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p')))
    (hcomma : (O.equiv (op piO.U)).obj
      (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
        ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩) :
    Smooth p ∧ Smooth p' := by
  have _ := hX
  constructor
  · cases O with
    | mk Ospace OisAlgebraicSpace Oequiv OisEquivalence Onaturality =>
      obtain ⟨O', hspace, hswap⟩ :=
        atlas_pair_common_smooth_refinement_chart_projection_swapped_representation
          A.map A'.map ⟨Ospace, OisAlgebraicSpace, Oequiv, OisEquivalence, Onaturality⟩
      cases O' with
      | mk O'space O'isAlgebraicSpace O'equiv O'isEquivalence O'naturality =>
        cases hspace
        let Oreversed : SpaceRep A'.map A.map :=
          ⟨Ospace, O'isAlgebraicSpace, O'equiv, O'isEquivalence, O'naturality⟩
        obtain ⟨-, -, hrep⟩ := A'.isSmooth
        obtain ⟨R, hR⟩ := hrep A.U A.map
        have hO : HoldsViaSome @Smooth Oreversed.toBase :=
          (representation_invariance (Or.inl rfl) R Oreversed).mp hR
        have hEvery : HoldsViaEvery @Smooth Oreversed.toBase :=
          (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
            Oreversed.isAlgebraicSpace Oreversed.toBase).mp hO
        have hpi := hEvery piO
        have hmap : piO.a ≫ Oreversed.toBase = yoneda.map p := by
          apply yonedaEquiv.injective
          have h1 := hswap (op piO.U) (piO.a.app (op piO.U) (𝟙 piO.U))
          rw [hcomma] at h1
          change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op piO.U)
            ((O'equiv (op piO.U)).obj
            (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U))))).snd = 𝟙 piO.U ≫ p
          rw [← h1]
          exact (Category.id_comp p).symm
        rw [hmap, Functor.preimage_map] at hpi
        exact hpi
  · obtain ⟨-, -, hrep⟩ := A.isSmooth
    obtain ⟨R, hR⟩ := hrep A'.U A'.map
    have hO : HoldsViaSome @Smooth O.toBase :=
      (representation_invariance (Or.inl rfl) R O).mp hR
    have hEvery : HoldsViaEvery @Smooth O.toBase :=
      (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
        O.isAlgebraicSpace O.toBase).mp hO
    have hpi := hEvery piO
    have hmap : piO.a ≫ O.toBase = yoneda.map p' := by
      apply yonedaEquiv.injective
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A'.U) (op piO.U)
        ((O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U))))).snd = 𝟙 piO.U ≫ p'
      rw [hcomma]
      exact (Category.id_comp p').symm
    rw [hmap, Functor.preimage_map] at hpi
    exact hpi

/-- An étale scheme presentation of the represented overlap of two smooth atlases has smooth
projections to both atlases, and its universal represented object is the object of the 2-fibre
product given by those projections. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.chart_smoothness"]
theorem atlas_pair_common_smooth_refinement_chart_smoothness
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (A A' : SmoothAtlas X.toSchPseudofunctor)
    (O : SpaceRep A.map A'.map) (piO : EtalePresentation O.space) :
    ∃ (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
      (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
        (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
      (O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩ ∧
      Smooth p ∧ Smooth p' := by
  obtain ⟨c, hc⟩ : ∃ c, (O.equiv (op piO.U)).obj
    (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) = c := ⟨_, rfl⟩
  obtain ⟨⟨⟨p⟩⟩, ⟨⟨p'⟩⟩, eW⟩ := c
  have hproj := atlas_pair_common_smooth_refinement_chart_projection_smoothness hX A A' O piO
    p p' eW hc
  exact ⟨p, p', eW, hc, hproj.1, hproj.2⟩

/-- Every point of an algebraic space with values in an algebraically closed field lifts to a point
of any étale presentation. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.etale_point_lift"]
theorem algebraicallyClosedEtalePresentationPoint
    {X : SchemePresheaf.{u}} (K : Type u) [Field K] [IsAlgClosed K]
    (pi : EtalePresentation X) (y : X.obj (op (Spec (CommRingCat.of K)))) :
    ∃ w : Spec (CommRingCat.of K) ⟶ pi.U, pi.a.app (op (Spec (CommRingCat.of K))) w = y := by
  let g : yoneda.obj (Spec (CommRingCat.of K)) ⟶ X := yonedaEquiv.symm y
  have hrep := pi.isEtaleAtlas.relativelyRepresentable
  let V := hrep.pullback g
  let s : V ⟶ Spec (CommRingCat.of K) := hrep.snd g
  let f' : V ⟶ pi.U := hrep.fst' g
  have hpb : IsPullback (yoneda.map f') (yoneda.map s) pi.a g := hrep.isPullback' g
  have hs : Surjective s := pi.isEtaleAtlas.surjective_snd g
  have he : Etale s := pi.isEtaleAtlas.etale_snd g
  have : LocallyOfFiniteType s := inferInstance
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨v, -⟩ := hs.surj (IsLocalRing.closedPoint K)
  obtain ⟨v, -, hv⟩ := nonempty_inter_closedPoints (X := V) (Z := Set.univ)
    ⟨v, trivial⟩ isClosed_univ.isLocallyClosed
  let k : Spec (CommRingCat.of K) ⟶ V := pointOfClosedPoint s v hv
  have hk : k ≫ s = 𝟙 _ := pointOfClosedPoint_comp s v hv
  refine ⟨k ≫ f', ?_⟩
  have hmap : yoneda.map (k ≫ f') ≫ pi.a = g := by
    rw [Functor.map_comp, Category.assoc, hpb.w, ← Category.assoc, ← Functor.map_comp, hk,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have := congrArg yonedaEquiv hmap
  simpa [g, yonedaEquiv] using this

/-- Naturality of a represented overlap identifies the two chart projections and the comparison
isomorphism for any chosen lift of the represented geometric point. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.represented_point_exactness"]
theorem representedOverlapPointExactness
    {X : StackInGroupoids.{u}} (x : GeometricPoint X) (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (O : SpaceRep A.map A'.map) (piO : EtalePresentation O.space)
    (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
    (hchart : ∃ (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
      (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
      (O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩)
    (e : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')))
    (he : e.hom ≫ phi'.hom = phi.hom)
    (y : O.space.obj (op (Spec (CommRingCat.of x.K))))
    (i : (O.equiv (op (Spec (CommRingCat.of x.K)))).obj (ULift.up (Discrete.mk y)) ≅
      ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩)
    (w : Spec (CommRingCat.of x.K) ⟶ piO.U)
    (hw : O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U)) = y) :
    w ≫ p = u ∧ w ≫ p' = u' ∧
      (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
        (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
        ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩ := by
  obtain ⟨eW, hc⟩ := hchart
  have h3 : (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
      (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
        ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩ := by
    rw [hw]
    generalize (O.equiv (op (Spec (CommRingCat.of x.K)))).obj (ULift.up (Discrete.mk y)) = c at i
    obtain ⟨⟨⟨cl⟩⟩, ⟨⟨cr⟩⟩, ciso⟩ := c
    have hl : cl = u := Pseudofunctor.ofPresheaf.eq_of_hom
      (X := op (Spec (CommRingCat.of x.K))) i.hom.fst
    have hr : cr = u' := Pseudofunctor.ofPresheaf.eq_of_hom
      (X := op (Spec (CommRingCat.of x.K))) i.hom.snd
    subst hl hr
    have hwi := i.hom.w
    have hil : i.hom.fst = 𝟙 _ := rfl
    have hir : i.hom.snd = 𝟙 _ := rfl
    rw [hil, hir] at hwi
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id] at hwi
    have hhom : e = ciso := Iso.ext hwi
    subst hhom
    rfl
  let N := (O.naturality w.op).hom.app (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U))))
  have hl := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U)
    (X := op (Spec (CommRingCat.of x.K))) N.fst
  have hr := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A'.U)
    (X := op (Spec (CommRingCat.of x.K))) N.snd
  erw [h3] at hl hr
  have hcl := congrArg (fun c => Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U)
    (op (Spec (CommRingCat.of x.K)))
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A'.map w.op).obj c).fst) hc
  have hcr := congrArg (fun c => Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A'.U)
    (op (Spec (CommRingCat.of x.K)))
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A'.map w.op).obj c).snd) hc
  exact ⟨(hl.trans hcl).symm, (hr.trans hcr).symm, h3⟩

/-- A compatible object of the represented overlap over an algebraically closed geometric point
is realized by a point of any chosen étale scheme presentation of its algebraic-space
representation. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.selected_point_lift"]
theorem atlas_pair_common_smooth_refinement_selected_point_lift
    {X : StackInGroupoids.{u}} (x : GeometricPoint X) (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (O : SpaceRep A.map A'.map) (piO : EtalePresentation O.space)
    (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
    (hchart : ∃ (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
      (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
      (O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩)
    (e : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')))
    (he : e.hom ≫ phi'.hom = phi.hom) :
    ∃ (w : Spec (CommRingCat.of x.K) ⟶ piO.U),
      w ≫ p = u ∧ w ≫ p' = u' ∧
        (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
          (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
          ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩ := by
  let c : CategoricalPullback (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
      (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩
  have := O.isEquivalence (op (Spec (CommRingCat.of x.K)))
  obtain ⟨z, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := O.equiv (op (Spec (CommRingCat.of x.K)))) c
  let y : O.space.obj (op (Spec (CommRingCat.of x.K))) :=
    Pseudofunctor.ofPresheaf.objEquiv (P := O.space) (op (Spec (CommRingCat.of x.K))) z
  have hi : (O.equiv (op (Spec (CommRingCat.of x.K)))).obj (ULift.up (Discrete.mk y)) ≅ c := i
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint x.K piO y
  have hw' : O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U)) = y := by
    rw [← NatTrans.naturality_apply]
    simpa using hw
  exact ⟨w, representedOverlapPointExactness x A A' u phi u' phi' O piO p p'
    hchart e he y hi w hw'⟩

/-- The represented overlap of two smooth atlases of an algebraic stack has an étale scheme chart
containing every specified compatible geometric point, and that chart is smooth over both
atlases. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.atlas_pair_common_smooth_refinement"]
theorem atlas_pair_common_smooth_refinement
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (x : GeometricPoint X)
    (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    ∃ (O : SpaceRep A.map A'.map),
      ∃ (piO : EtalePresentation O.space) (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U),
      (∃ (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
          (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
          (O.equiv (op piO.U)).obj
          (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩) ∧
      Smooth p ∧ Smooth p' ∧
      ∃ (w : Spec (CommRingCat.of x.K) ⟶ piO.U), w ≫ p = u ∧ w ≫ p' = u' ∧
        ∃ (e : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk u)) ≅
          (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk u'))),
          e.hom ≫ phi'.hom = phi.hom ∧
          (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
            (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
            ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩ := by
  obtain ⟨O, -⟩ := (hX.diagonal A.U A.map).2.2 A'.U A'.map
  obtain ⟨U, a, ha⟩ := O.isAlgebraicSpace.exists_etaleAtlas
  let piO : EtalePresentation O.space := ⟨U, a, ha⟩
  obtain ⟨p, p', eW, hcomma, hp, hp'⟩ :=
    atlas_pair_common_smooth_refinement_chart_smoothness hX A A' O piO
  let e := phi ≪≫ phi'.symm
  have he : e.hom ≫ phi'.hom = phi.hom := by simp [e]
  obtain ⟨w, hwp, hwp', hpoint⟩ :=
    atlas_pair_common_smooth_refinement_selected_point_lift x A A' u phi u' phi'
      O piO p p' ⟨eW, hcomma⟩ e he
  exact ⟨O, piO, p, p', ⟨eW, hcomma⟩, hp, hp', w, hwp, hwp', e, he, hpoint⟩

/-- For the selected étale chart `W` of the represented overlap, the two base changes of `W` to the
geometric point (along `p'` and `u'`, and along `p` and `u`) admit étale presentations of the
algebraic spaces representing `h_U ×_X h_{Spec K}` and `h_{U'} ×_X h_{Spec K}`, whose universal
objects are the expected ones (atlas projection through `W`, point projection `s`, comparison
isomorphism composed from the overlap object and the restriction of `(u', id, φ')`), and whose
points over `w` are the specified points `(u, id, φ)` and `(u', id, φ')`. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.fibre_presentation_left"]
private theorem atlas_common_refinement_fibre_presentation_left
    {X : StackInGroupoids.{u}} (_hX : IsAlgebraicStack X) (x : GeometricPoint X)
    (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (R : SpaceRep A.map x.point) (O : SpaceRep A.map A'.map)
    (piO : EtalePresentation O.space) (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
    (hchart : ∃ (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
      (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
      (O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩)
    (w : Spec (CommRingCat.of x.K) ⟶ piO.U) (hwp : w ≫ p = u) (hwp' : w ≫ p' = u')
    (e : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')))
    (he : e.hom ≫ phi'.hom = phi.hom)
    (hpoint : (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
      (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
      ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩)
    (_hp : Smooth p) (_hp' : Smooth p') :
    ∃ (pi : EtalePresentation R.space) (q : pi.U ⟶ piO.U) (s : pi.U ⟶ Spec (CommRingCat.of x.K)),
      IsPullback q s p' u' ∧
      ((R.equiv (op pi.U)).obj
        (ULift.up (Discrete.mk (pi.a.app (op pi.U) (𝟙 pi.U))))).fst =
          ULift.up (Discrete.mk (q ≫ p)) ∧
      ((R.equiv (op pi.U)).obj
        (ULift.up (Discrete.mk (pi.a.app (op pi.U) (𝟙 pi.U))))).snd = ULift.up (Discrete.mk s) ∧
      (let c := (R.equiv (op pi.U)).obj (ULift.up (Discrete.mk (pi.a.app (op pi.U) (𝟙 pi.U))))
       let d := (O.equiv (op pi.U)).obj (ULift.up (Discrete.mk (piO.a.app (op pi.U) q)))
       let b := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A'.map x.point s.op).obj
          (⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi'⟩ :
            CategoricalPullback (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
              (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor)
       ∃ (hl : c.fst = d.fst) (hm : d.snd = b.fst) (hr : b.snd = c.snd),
         (A.map.app ⟨op pi.U⟩).toFunctor.map (eqToHom hl) ≫ d.iso.hom ≫
           (A'.map.app ⟨op pi.U⟩).toFunctor.map (eqToHom hm) ≫ b.iso.hom ≫
           (x.point.app ⟨op pi.U⟩).toFunctor.map (eqToHom hr) = c.iso.hom) ∧
      (∀ (v : Spec (CommRingCat.of x.K) ⟶ pi.U), v ≫ q = w → v ≫ s = 𝟙 (Spec (CommRingCat.of x.K)) →
        Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj
          (ULift.up (Discrete.mk (pi.a.app (op (Spec (CommRingCat.of x.K))) v))) ≅
          ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi⟩)) := by
  let K := Spec (CommRingCat.of x.K)
  let b₀ : CategoricalPullback (A'.map.app ⟨op K⟩).toFunctor
      (x.point.app ⟨op K⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 K)), phi'⟩
  obtain ⟨τ, hR, hcompare⟩ :=
    spaceRep_pointFibrePullback A.map A'.map x.point u' b₀ rfl rfl R O
  obtain ⟨eW, hW⟩ := hchart
  have hmap : piO.a ≫ O.toBase = yoneda.map p' := by
    apply yonedaEquiv.injective
    change O.toBase.app (op piO.U) (piO.a.app (op piO.U) (𝟙 piO.U)) = 𝟙 piO.U ≫ p'
    rw [SpaceRep.toBase_app, SpaceRep.objOf_eq, hW]
    exact (Category.id_comp p').symm
  let V := pullback p' u'
  let q : V ⟶ piO.U := pullback.fst p' u'
  let s : V ⟶ K := pullback.snd p' u'
  have hV : IsPullback q s p' u' := IsPullback.of_hasPullback p' u'
  have hYoneda := hV.map yoneda
  have hSquare : (yoneda.map q ≫ piO.a) ≫ O.toBase = yoneda.map s ≫ yoneda.map u' := by
    rw [Category.assoc, hmap, hYoneda.w]
  let a : yoneda.obj V ⟶ R.space := hR.lift _ _ hSquare
  have haτ : a ≫ τ = yoneda.map q ≫ piO.a := hR.lift_fst _ _ hSquare
  have has : a ≫ R.toBase = yoneda.map s := hR.lift_snd _ _ hSquare
  have hAtlas : IsPullback (yoneda.map q) a piO.a τ := by
    apply IsPullback.flip
    apply IsPullback.of_right _ haτ hR.flip
    rw [has, hmap]
    exact hYoneda.flip
  have hEtale := etaleAtlas_baseChange hAtlas piO.isEtaleAtlas
  have haτ_app (B : Scheme.{u}) (v : B ⟶ V) :
      τ.app (op B) (a.app (op B) v) = piO.a.app (op B) (v ≫ q) :=
    congrArg (fun α : yoneda.obj V ⟶ O.space => α.app (op B) v) haτ
  have has_app (B : Scheme.{u}) (v : B ⟶ V) :
      R.toBase.app (op B) (a.app (op B) v) = v ≫ s :=
    congrArg (fun α : yoneda.obj V ⟶ yoneda.obj K => α.app (op B) v) has
  let c := (R.equiv (op V)).obj (ULift.up (Discrete.mk (a.app (op V) (𝟙 V))))
  let d := (O.equiv (op V)).obj (ULift.up (Discrete.mk (piO.a.app (op V) q)))
  let b := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A'.map x.point s.op).obj b₀
  have hcompareV := hcompare V (a.app (op V) (𝟙 V)) s
    (by simpa only [Category.id_comp] using has_app V (𝟙 V)) b ⟨Iso.refl _⟩
  dsimp only at hcompareV
  rw [haτ_app, Category.id_comp] at hcompareV
  obtain ⟨hm, ⟨i⟩⟩ := hcompareV
  have hl : c.fst = d.fst := congrArg (fun v => ULift.up (Discrete.mk v))
    (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U) (X := op V) i.hom.fst)
  have hr : b.snd = c.snd := congrArg (fun v => ULift.up (Discrete.mk v))
    (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj K) (X := op V) i.inv.snd)
  have hcLeft : c.fst = ULift.up (Discrete.mk (q ≫ p)) := by
    rw [hl]
    have hq : O.space.map q.op (piO.a.app (op piO.U) (𝟙 piO.U)) = piO.a.app (op V) q := by
      rw [← NatTrans.naturality_apply]
      change piO.a.app (op V) (q ≫ 𝟙 piO.U) = _
      rw [Category.comp_id]
    have n := (O.naturality q.op).hom.app
      (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U))))
    have hn := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U) (X := op V) n.fst
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op V)
      ((O.equiv (op V)).obj (ULift.up (Discrete.mk
        (O.space.map q.op (piO.a.app (op piO.U) (𝟙 piO.U)))))).fst = _ at hn
    rw [hq] at hn
    have hproj := congrArg (fun z => Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj A.U) (op V)
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A'.map q.op).obj z).fst) hW
    exact congrArg (fun v => ULift.up (Discrete.mk v)) (hn.trans hproj)
  have hcRight : c.snd = ULift.up (Discrete.mk s) := by
    have h := has_app V (𝟙 V)
    rw [SpaceRep.toBase_app, SpaceRep.objOf_eq, Category.id_comp] at h
    exact congrArg (fun v => ULift.up (Discrete.mk v)) h
  refine ⟨⟨V, a, hEtale⟩, q, s, hV, hcLeft, hcRight, ⟨hl, hm, hr, ?_⟩, ?_⟩
  · change (A.map.app ⟨op V⟩).toFunctor.map (eqToHom hl) ≫ d.iso.hom ≫
        (A'.map.app ⟨op V⟩).toFunctor.map (eqToHom hm) ≫ b.iso.hom ≫
        (x.point.app ⟨op V⟩).toFunctor.map (eqToHom hr) = c.iso.hom
    have hleft : i.hom.fst = eqToHom hl := Discrete.hom_eq
    have hright : i.inv.snd = eqToHom hr := Discrete.hom_eq
    have hcancel : i.hom.snd ≫ i.inv.snd = 𝟙 c.snd := Discrete.hom_eq
    rw [← hleft, ← hright]
    calc
      _ = ((A.map.app ⟨op V⟩).toFunctor.map i.hom.fst ≫
          (d.iso ≪≫ (A'.map.app ⟨op V⟩).toFunctor.mapIso (eqToIso hm) ≪≫ b.iso).hom) ≫
          (x.point.app ⟨op V⟩).toFunctor.map i.inv.snd := by simp [Category.assoc]
      _ = _ := by
        rw [i.hom.w, Category.assoc, ← CategoryTheory.Functor.map_comp, hcancel, CategoryTheory.Functor.map_id,
          Category.comp_id]
  · intro v hvq hvs
    have hbId : Nonempty
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A'.map x.point (𝟙 K).op).obj b₀) ≅ b₀) :=
      ⟨(TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} A'.map x.point (op K)).app b₀⟩
    have hcompareK := hcompare K (a.app (op K) v) (𝟙 K) ((has_app K v).trans hvs) b₀ hbId
    dsimp only at hcompareK
    rw [haτ_app, hvq] at hcompareK
    have hw : O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U)) = piO.a.app (op K) w := by
      rw [← NatTrans.naturality_apply]
      change piO.a.app (op K) (w ≫ 𝟙 piO.U) = _
      rw [Category.comp_id]
    rw [← hw, hpoint] at hcompareK
    obtain ⟨hmid, ⟨ipoint⟩⟩ := hcompareK
    have hmid' : hmid = (rfl : ULift.up (Discrete.mk u') = b₀.fst) :=
      Subsingleton.elim _ _
    have hphi : e ≪≫ (A'.map.app ⟨op K⟩).toFunctor.mapIso (eqToIso hmid) ≪≫ phi' = phi := by
      rw [hmid']
      apply Iso.ext
      change e.hom ≫ (A'.map.app ⟨op K⟩).toFunctor.map (𝟙 _) ≫ phi'.hom = phi.hom
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact he
    refine ⟨ipoint ≪≫ eqToIso ?_⟩
    change (⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 K)), _⟩ :
      CategoricalPullback (A.map.app ⟨op K⟩).toFunctor (x.point.app ⟨op K⟩).toFunctor) = _
    rw [hphi]

@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.fibre_presentation_right"]
private theorem atlas_common_refinement_fibre_presentation_right
    {X : StackInGroupoids.{u}} (_hX : IsAlgebraicStack X) (x : GeometricPoint X)
    (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (R' : SpaceRep A'.map x.point) (O : SpaceRep A.map A'.map)
    (piO : EtalePresentation O.space) (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
    (hchart : ∃ (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
      (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
      (O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩)
    (w : Spec (CommRingCat.of x.K) ⟶ piO.U) (hwp : w ≫ p = u) (hwp' : w ≫ p' = u')
    (e : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')))
    (he : e.hom ≫ phi'.hom = phi.hom)
    (hpoint : (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
      (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
      ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩)
    (_hp : Smooth p) (_hp' : Smooth p') :
    ∃ (pi' : EtalePresentation R'.space) (q' : pi'.U ⟶ piO.U) (s' : pi'.U ⟶ Spec (CommRingCat.of x.K)),
      IsPullback q' s' p u ∧
      ((R'.equiv (op pi'.U)).obj
        (ULift.up (Discrete.mk (pi'.a.app (op pi'.U) (𝟙 pi'.U))))).fst =
          ULift.up (Discrete.mk (q' ≫ p')) ∧
      ((R'.equiv (op pi'.U)).obj
        (ULift.up (Discrete.mk (pi'.a.app (op pi'.U) (𝟙 pi'.U))))).snd = ULift.up (Discrete.mk s') ∧
      (let c := (R'.equiv (op pi'.U)).obj
            (ULift.up (Discrete.mk (pi'.a.app (op pi'.U) (𝟙 pi'.U))))
       let d := (O.equiv (op pi'.U)).obj (ULift.up (Discrete.mk (piO.a.app (op pi'.U) q')))
       let b := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map x.point s'.op).obj
          (⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi⟩ :
            CategoricalPullback (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
              (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor)
       ∃ (hl : c.fst = d.snd) (hm : d.fst = b.fst) (hr : b.snd = c.snd),
         (A'.map.app ⟨op pi'.U⟩).toFunctor.map (eqToHom hl) ≫ d.iso.inv ≫
           (A.map.app ⟨op pi'.U⟩).toFunctor.map (eqToHom hm) ≫ b.iso.hom ≫
           (x.point.app ⟨op pi'.U⟩).toFunctor.map (eqToHom hr) = c.iso.hom) ∧
      (∀ (v' : Spec (CommRingCat.of x.K) ⟶ pi'.U), v' ≫ q' = w → v' ≫ s' = 𝟙 (Spec (CommRingCat.of x.K)) →
        Nonempty ((R'.equiv (op (Spec (CommRingCat.of x.K)))).obj
          (ULift.up (Discrete.mk (pi'.a.app (op (Spec (CommRingCat.of x.K))) v'))) ≅
          ⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi'⟩)) := by
  let sw := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} A.map A'.map
  let O' : SpaceRep A'.map A.map :=
    { space := O.space
      isAlgebraicSpace := O.isAlgebraicSpace
      equiv := fun b => O.equiv b ⋙ (sw.app ⟨b⟩).toFunctor
      isEquivalence := fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (O.equiv b) (sw.app ⟨b⟩).toFunctor
          (O.isEquivalence b)
          (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} A.map A'.map ⟨b⟩)
      naturality := fun {b b'} v =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (O.naturality v) (sw.app ⟨b'⟩).toFunctor ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (O.equiv b) (Cat.Hom.toNatIso (sw.naturality v.toLoc)) ≪≫
          (Functor.associator _ _ _).symm }
  obtain ⟨eW, hW⟩ := hchart
  have hchart' :
      ∃ eW' :
        (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p')) ≅
          (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)),
        (O'.equiv (op piO.U)).obj
            (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p'), ULift.up (Discrete.mk p), eW'⟩ :=
    ⟨eW.symm, congrArg ((sw.app ⟨op piO.U⟩).toFunctor.obj) hW⟩
  have he' : e.symm.hom ≫ phi.hom = phi'.hom := (Iso.inv_comp_eq e).mpr he.symm
  have hpoint' :
      (O'.equiv (op (Spec (CommRingCat.of x.K)))).obj
          (ULift.up (Discrete.mk
            (O'.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
        ⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk u), e.symm⟩ :=
    congrArg ((sw.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj) hpoint
  exact atlas_common_refinement_fibre_presentation_left _hX x A' A u' phi' u phi R' O' piO
    p' p hchart' w hwp' hwp e.symm he' hpoint' _hp' _hp

@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.atlas_common_refinement_fibre_presentations"]
theorem atlas_common_refinement_fibre_presentations
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (x : GeometricPoint X)
    (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (R : SpaceRep A.map x.point) (R' : SpaceRep A'.map x.point)
    (O : SpaceRep A.map A'.map) (piO : EtalePresentation O.space)
    (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
    (hchart : ∃ (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
      (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
      (O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩)
    (w : Spec (CommRingCat.of x.K) ⟶ piO.U) (hwp : w ≫ p = u) (hwp' : w ≫ p' = u')
    (e : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')))
    (he : e.hom ≫ phi'.hom = phi.hom)
    (hpoint : (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
      (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
      ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩)
    (hp : Smooth p) (hp' : Smooth p') :
    ∃ (pi : EtalePresentation R.space) (q : pi.U ⟶ piO.U) (s : pi.U ⟶ Spec (CommRingCat.of x.K)),
      IsPullback q s p' u' ∧
      ((R.equiv (op pi.U)).obj
        (ULift.up (Discrete.mk (pi.a.app (op pi.U) (𝟙 pi.U))))).fst =
          ULift.up (Discrete.mk (q ≫ p)) ∧
      ((R.equiv (op pi.U)).obj
        (ULift.up (Discrete.mk (pi.a.app (op pi.U) (𝟙 pi.U))))).snd = ULift.up (Discrete.mk s) ∧
      (let c := (R.equiv (op pi.U)).obj (ULift.up (Discrete.mk (pi.a.app (op pi.U) (𝟙 pi.U))))
       let d := (O.equiv (op pi.U)).obj (ULift.up (Discrete.mk (piO.a.app (op pi.U) q)))
       let b := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A'.map x.point s.op).obj
          (⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi'⟩ :
            CategoricalPullback (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
              (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor)
       ∃ (hl : c.fst = d.fst) (hm : d.snd = b.fst) (hr : b.snd = c.snd),
         (A.map.app ⟨op pi.U⟩).toFunctor.map (eqToHom hl) ≫ d.iso.hom ≫
           (A'.map.app ⟨op pi.U⟩).toFunctor.map (eqToHom hm) ≫ b.iso.hom ≫
           (x.point.app ⟨op pi.U⟩).toFunctor.map (eqToHom hr) = c.iso.hom) ∧
      (∀ (v : Spec (CommRingCat.of x.K) ⟶ pi.U), v ≫ q = w → v ≫ s = 𝟙 (Spec (CommRingCat.of x.K)) →
        Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj
          (ULift.up (Discrete.mk (pi.a.app (op (Spec (CommRingCat.of x.K))) v))) ≅
          ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi⟩)) ∧
      ∃ (pi' : EtalePresentation R'.space) (q' : pi'.U ⟶ piO.U) (s' : pi'.U ⟶ Spec (CommRingCat.of x.K)),
        IsPullback q' s' p u ∧
        ((R'.equiv (op pi'.U)).obj
          (ULift.up (Discrete.mk (pi'.a.app (op pi'.U) (𝟙 pi'.U))))).fst =
            ULift.up (Discrete.mk (q' ≫ p')) ∧
        ((R'.equiv (op pi'.U)).obj
          (ULift.up (Discrete.mk (pi'.a.app (op pi'.U) (𝟙 pi'.U))))).snd =
            ULift.up (Discrete.mk s') ∧
        (let c := (R'.equiv (op pi'.U)).obj
            (ULift.up (Discrete.mk (pi'.a.app (op pi'.U) (𝟙 pi'.U))))
         let d := (O.equiv (op pi'.U)).obj (ULift.up (Discrete.mk (piO.a.app (op pi'.U) q')))
         let b := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map x.point s'.op).obj
            (⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi⟩ :
              CategoricalPullback (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
                (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor)
         ∃ (hl : c.fst = d.snd) (hm : d.fst = b.fst) (hr : b.snd = c.snd),
           (A'.map.app ⟨op pi'.U⟩).toFunctor.map (eqToHom hl) ≫ d.iso.inv ≫
             (A.map.app ⟨op pi'.U⟩).toFunctor.map (eqToHom hm) ≫ b.iso.hom ≫
             (x.point.app ⟨op pi'.U⟩).toFunctor.map (eqToHom hr) = c.iso.hom) ∧
      (∀ (v' : Spec (CommRingCat.of x.K) ⟶ pi'.U), v' ≫ q' = w → v' ≫ s' = 𝟙 (Spec (CommRingCat.of x.K)) →
          Nonempty ((R'.equiv (op (Spec (CommRingCat.of x.K)))).obj
            (ULift.up (Discrete.mk (pi'.a.app (op (Spec (CommRingCat.of x.K))) v'))) ≅
            ⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi'⟩)) := by
  obtain ⟨pi, q, s, hpb, hfst, hsnd, hcmp, hv⟩ :=
    atlas_common_refinement_fibre_presentation_left hX x A A' u phi u' phi' R O piO
      p p' hchart w hwp hwp' e he hpoint hp hp'
  refine ⟨pi, q, s, hpb, hfst, hsnd, hcmp, hv, ?_⟩
  exact atlas_common_refinement_fibre_presentation_right hX x A A' u phi u' phi' R' O piO
    p p' hchart w hwp hwp' e he hpoint hp hp'

/-- The chosen points in the étale presentations of the two represented fibres can be taken over
the same point of the common refinement, and they represent the specified algebraic-space points
`ξ`, `ξ'`. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement.atlas_common_refinement_selected_point_compatibility"]
theorem atlas_common_refinement_selected_point_compatibility
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (x : GeometricPoint X)
    (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (R : SpaceRep A.map x.point)
    (xi : R.space.obj (op (Spec (CommRingCat.of x.K))))
    (hxi : Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj (ULift.up (Discrete.mk xi)) ≅
      ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi⟩))
    (R' : SpaceRep A'.map x.point)
    (xi' : R'.space.obj (op (Spec (CommRingCat.of x.K))))
    (hxi' : Nonempty ((R'.equiv (op (Spec (CommRingCat.of x.K)))).obj (ULift.up (Discrete.mk xi')) ≅
      ⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi'⟩))
    (O : SpaceRep A.map A'.map) (piO : EtalePresentation O.space)
    (p : piO.U ⟶ A.U) (p' : piO.U ⟶ A'.U)
    (hchart : ∃ (eW : (A.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
      (A'.map.app ⟨op piO.U⟩).toFunctor.obj (ULift.up (Discrete.mk p'))),
      (O.equiv (op piO.U)).obj
        (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) =
          ⟨ULift.up (Discrete.mk p), ULift.up (Discrete.mk p'), eW⟩)
    (w : Spec (CommRingCat.of x.K) ⟶ piO.U) (hwp : w ≫ p = u) (hwp' : w ≫ p' = u')
    (e : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')))
    (he : e.hom ≫ phi'.hom = phi.hom)
    (hpoint : (O.equiv (op (Spec (CommRingCat.of x.K)))).obj
      (ULift.up (Discrete.mk (O.space.map w.op (piO.a.app (op piO.U) (𝟙 piO.U))))) =
      ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk u'), e⟩)
    (hp : Smooth p) (hp' : Smooth p')
    (pi : EtalePresentation R.space) (q : pi.U ⟶ piO.U) (s : pi.U ⟶ Spec (CommRingCat.of x.K))
    (hpb : IsPullback q s p' u')
    (pi' : EtalePresentation R'.space) (q' : pi'.U ⟶ piO.U) (s' : pi'.U ⟶ Spec (CommRingCat.of x.K))
    (hpb' : IsPullback q' s' p u)
    (hpi_point : ∀ (v : Spec (CommRingCat.of x.K) ⟶ pi.U), v ≫ q = w → v ≫ s = 𝟙 (Spec (CommRingCat.of x.K)) →
      Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj
        (ULift.up (Discrete.mk (pi.a.app (op (Spec (CommRingCat.of x.K))) v))) ≅
        ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi⟩))
    (hpi'_point : ∀ (v' : Spec (CommRingCat.of x.K) ⟶ pi'.U), v' ≫ q' = w → v' ≫ s' = 𝟙 (Spec (CommRingCat.of x.K)) →
      Nonempty ((R'.equiv (op (Spec (CommRingCat.of x.K)))).obj
        (ULift.up (Discrete.mk (pi'.a.app (op (Spec (CommRingCat.of x.K))) v'))) ≅
        ⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi'⟩)) :
    ∃ (v : Spec (CommRingCat.of x.K) ⟶ pi.U) (v' : Spec (CommRingCat.of x.K) ⟶ pi'.U),
      q (v (IsLocalRing.closedPoint x.K)) = q' (v' (IsLocalRing.closedPoint x.K)) ∧
      Points.map pi.a (schemePoint pi.U (v (IsLocalRing.closedPoint x.K))) =
          Points.mk ⟨Spec (CommRingCat.of x.K),
            ⟨CommRingCat.of x.K, Field.toIsField x.K, ⟨Iso.refl _⟩⟩, xi⟩ ∧
      Points.map pi'.a (schemePoint pi'.U (v' (IsLocalRing.closedPoint x.K))) =
          Points.mk ⟨Spec (CommRingCat.of x.K),
            ⟨CommRingCat.of x.K, Field.toIsField x.K, ⟨Iso.refl _⟩⟩, xi'⟩ ∧
      pi.a.app (op (Spec (CommRingCat.of x.K))) v = xi ∧
      pi'.a.app (op (Spec (CommRingCat.of x.K))) v' = xi' := by
  classical
  have _ := hX
  obtain ⟨v, hvq, hvs⟩ : ∃ v : Spec (CommRingCat.of x.K) ⟶ pi.U, v ≫ q = w ∧ v ≫ s = 𝟙 _ :=
    ⟨hpb.lift w (𝟙 _) (by rw [hwp', Category.id_comp]), hpb.lift_fst _ _ _,
      hpb.lift_snd _ _ _⟩
  obtain ⟨v', hvq', hvs'⟩ : ∃ v' : Spec (CommRingCat.of x.K) ⟶ pi'.U, v' ≫ q' = w ∧ v' ≫ s' = 𝟙 _ :=
    ⟨hpb'.lift w (𝟙 _) (by rw [hwp, Category.id_comp]), hpb'.lift_fst _ _ _,
      hpb'.lift_snd _ _ _⟩
  obtain ⟨ev⟩ := hpi_point v hvq hvs
  obtain ⟨exi⟩ := hxi
  have := R.isEquivalence (op (Spec (CommRingCat.of x.K)))
  have hval : pi.a.app (op (Spec (CommRingCat.of x.K))) v = xi :=
    Pseudofunctor.ofPresheaf.eq_of_hom (X := op (Spec (CommRingCat.of x.K)))
      ((R.equiv (op (Spec (CommRingCat.of x.K)))).preimageIso (ev ≪≫ exi.symm)).hom
  obtain ⟨ev'⟩ := hpi'_point v' hvq' hvs'
  obtain ⟨exi'⟩ := hxi'
  have := R'.isEquivalence (op (Spec (CommRingCat.of x.K)))
  have hval' : pi'.a.app (op (Spec (CommRingCat.of x.K))) v' = xi' :=
    Pseudofunctor.ofPresheaf.eq_of_hom (X := op (Spec (CommRingCat.of x.K)))
      ((R'.equiv (op (Spec (CommRingCat.of x.K)))).preimageIso (ev' ≪≫ exi'.symm)).hom
  have fieldClass : ∀ {Z : SchemePresheaf.{u}} {Y : Scheme.{u}} (a : yoneda.obj Y ⟶ Z)
      (t : Spec (CommRingCat.of x.K) ⟶ Y),
      Points.map a (schemePoint Y (t (IsLocalRing.closedPoint x.K))) =
        Points.mk ⟨Spec (CommRingCat.of x.K), ⟨CommRingCat.of x.K, Field.toIsField x.K, ⟨Iso.refl _⟩⟩,
          a.app (op (Spec (CommRingCat.of x.K))) t⟩ := by
    intro Z Y a t
    let z := t (IsLocalRing.closedPoint x.K)
    have : IsLocalHom (Scheme.stalkClosedPointTo (R := CommRingCat.of x.K) t).hom :=
      Scheme.isLocalHom_stalkClosedPointTo' (R := x.K) t
    let k : Spec (CommRingCat.of x.K) ⟶ Spec (Y.residueField z) :=
      Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (R := CommRingCat.of x.K) t))
    have hk : k ≫ Y.fromSpecResidueField z = t :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField x.K Y t
    simp only [schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (CommRingCat.of x.K), ⟨CommRingCat.of x.K, Field.toIsField x.K, ⟨Iso.refl _⟩⟩, k, 𝟙 _, ?_⟩
    change Z.map k.op (a.app _ (Y.fromSpecResidueField z)) = Z.map (𝟙 (op (Spec (CommRingCat.of x.K)))) (a.app _ t)
    rw [← NatTrans.naturality_apply, Z.map_id]
    exact congrArg (a.app _) hk
  refine ⟨v, v', ?_, ?_, ?_, hval, hval'⟩
  · have hq := congrArg (fun a : Spec (CommRingCat.of x.K) ⟶ piO.U => a (IsLocalRing.closedPoint x.K))
      (hvq.trans hvq'.symm)
    exact hq
  · rw [fieldClass pi.a v, hval]
  · rw [fieldClass pi'.a v', hval']

/-- Any two smooth atlases of an algebraic stack through a geometric point admit a common smooth
refinement `W`, whose two fibres over that point give étale presentations of the represented
fibres, with points over a common point of `W` representing the specified points `ξ`, `ξ'`. -/
@[blueprint "def.stack_layer.users.prestable_curves.atlas_common_refinement"]
theorem atlas_common_refinement
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (x : GeometricPoint X)
    (A A' : SmoothAtlas X.toSchPseudofunctor)
    (u : Spec (CommRingCat.of x.K) ⟶ A.U)
    (phi : (A.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (u' : Spec (CommRingCat.of x.K) ⟶ A'.U)
    (phi' : (A'.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk u')) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (R : SpaceRep A.map x.point)
    (xi : R.space.obj (op (Spec (CommRingCat.of x.K))))
    (hxi : Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj (ULift.up (Discrete.mk xi)) ≅
      ⟨ULift.up (Discrete.mk u), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi⟩))
    (R' : SpaceRep A'.map x.point)
    (xi' : R'.space.obj (op (Spec (CommRingCat.of x.K))))
    (hxi' : Nonempty ((R'.equiv (op (Spec (CommRingCat.of x.K)))).obj (ULift.up (Discrete.mk xi')) ≅
      ⟨ULift.up (Discrete.mk u'), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))), phi'⟩)) :
    ∃ (W : Scheme.{u}) (p : W ⟶ A.U) (p' : W ⟶ A'.U),
      Nonempty ((A.map.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
        (A'.map.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk p'))) ∧
      Smooth p ∧ Smooth p' ∧
      ∃ (pi : EtalePresentation R.space) (q : pi.U ⟶ W) (s : pi.U ⟶ Spec (CommRingCat.of x.K)),
        IsPullback q s p' u' ∧
        ∃ (pi' : EtalePresentation R'.space) (q' : pi'.U ⟶ W) (s' : pi'.U ⟶ Spec (CommRingCat.of x.K)),
          IsPullback q' s' p u ∧
          ∃ (v : Spec (CommRingCat.of x.K) ⟶ pi.U) (v' : Spec (CommRingCat.of x.K) ⟶ pi'.U),
            q (v (IsLocalRing.closedPoint x.K)) = q' (v' (IsLocalRing.closedPoint x.K)) ∧
            Points.map pi.a (schemePoint pi.U (v (IsLocalRing.closedPoint x.K))) =
                Points.mk ⟨Spec (CommRingCat.of x.K),
            ⟨CommRingCat.of x.K, Field.toIsField x.K, ⟨Iso.refl _⟩⟩, xi⟩ ∧
            Points.map pi'.a (schemePoint pi'.U (v' (IsLocalRing.closedPoint x.K))) =
                Points.mk ⟨Spec (CommRingCat.of x.K),
            ⟨CommRingCat.of x.K, Field.toIsField x.K, ⟨Iso.refl _⟩⟩, xi'⟩ := by
  obtain ⟨O, piO, p, p', ⟨eW, hchartEq⟩, hp, hp', w, hwp, hwp', e, he, hpoint⟩ :=
    atlas_pair_common_smooth_refinement hX x A A' u phi u' phi'
  obtain ⟨pi, q, s, hpb, -, -, -, hpi_point, pi', q', s', hpb', -, -, -, hpi'_point⟩ :=
    atlas_common_refinement_fibre_presentations hX x A A' u phi u' phi' R R'
      O piO p p' ⟨eW, hchartEq⟩ w hwp hwp' e he hpoint hp hp'
  obtain ⟨v, v', h1, h2, h3, -, -⟩ :=
    atlas_common_refinement_selected_point_compatibility hX x A A' u phi u' phi'
      R xi hxi R' xi' hxi' O piO p p' ⟨eW, hchartEq⟩ w hwp hwp' e he hpoint hp hp'
      pi q s hpb pi' q' s' hpb' hpi_point hpi'_point
  exact ⟨piO.U, p, p', ⟨eW⟩, hp, hp', pi, q, s, hpb, pi', q', s', hpb', v, v', h1, h2, h3⟩

end HodgeAtoms.Stack
