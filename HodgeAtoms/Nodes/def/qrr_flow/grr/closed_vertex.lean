module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_connected
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.AlgebraicGeometry.Group.Cartier

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.labelled_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_sieve_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».qrr_flow.grr.closed_spans
import HodgeAtoms.Nodes.«def».qrr_flow.grr.closed_restriction
import HodgeAtoms.Nodes.«def».qrr_flow.grr.closed_frame
public noncomputable section
open CategoryTheory.Limits

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A test object admits a largest closed subscheme where its restriction lifts through a given closed immersion of stacks. -/
theorem qrrClosedSieve {X Y : StackInGroupoids.{0}} (i : StackInGroupoids.Hom X Y)
    (hi : Stack.IsClosedImmersion i) (A : Y.toSchPseudofunctor.CoGrothendieck) :
    ∃ (V : Scheme.{0}) (j : V ⟶ A.base), AlgebraicGeometry.IsClosedImmersion j ∧
      ∀ (T : Scheme.{0}) (u : T ⟶ A.base),
        (i.app ⟨op T⟩).toFunctor.essImage
          ((Y.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj A.fiber) ↔
        ∃ v : T ⟶ V, v ≫ j = u := by
  let w := pointTrans Y.toSchPseudofunctor A.base A.fiber
  obtain ⟨R,hR⟩ := hi.exists_spaceRep A.base w
  obtain ⟨V,j,e,hj,he⟩ := exists_scheme_of_presheaf_closedImmersion hR
  refine ⟨V,j,hj,?_⟩
  intro T u
  have eq (v : T ⟶ V) : R.toBase.app (op T) (e.hom.app (op T) v) = v ≫ j :=
    ConcreteCategory.congr_hom (NatTrans.congr_app he (op T)) v
  constructor
  · rintro ⟨x,⟨a⟩⟩
    let c : CategoricalPullback (i.app ⟨op T⟩).toFunctor (w.app ⟨op T⟩).toFunctor :=
      ⟨x,⟨⟨u⟩⟩,a⟩
    refine ⟨e.inv.app (op T) (R.pointOf c),?_⟩
    rw [← eq, Iso.inv_hom_id_app_apply, R.toBase_pointOf]
    rfl
  · rintro ⟨v,rfl⟩
    let c := R.objOf (e.hom.app (op T) v)
    have h : c.snd = ⟨⟨v ≫ j⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.base) (op T)).injective
      exact (R.toBase_app _ _).symm.trans (eq v)
    refine ⟨c.fst,⟨c.iso ≪≫ ?_⟩⟩
    rw [h]
    exact Iso.refl _

/-- A monomorphism representing the restriction sieve supplies a universal arrow in the total category. -/
theorem qrrClosedVertex {X Y : StackInGroupoids.{0}} (i : StackInGroupoids.Hom X Y)
    [(map i).Full] [(map i).Faithful] (A : Y.toSchPseudofunctor.CoGrothendieck)
    {V : Scheme.{0}} (j : V ⟶ A.base) [Mono j]
    (hj : ∀ (T : Scheme.{0}) (u : T ⟶ A.base),
        (i.app ⟨op T⟩).toFunctor.essImage
          ((Y.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj A.fiber) ↔
        ∃ v : T ⟶ V, v ≫ j = u) :
    ∃ (a : X.toSchPseudofunctor.CoGrothendieck) (b : (map i).obj a ⟶ A),
      ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (f : (map i).obj x ⟶ A),
        ∃! g : x ⟶ a, (map i).map g ≫ b = f := by
  obtain ⟨a,⟨e⟩⟩ := (hj V j).mpr ⟨𝟙 V,Category.id_comp _⟩
  let y : X.toSchPseudofunctor.CoGrothendieck := ⟨V,a⟩
  let b : (map i).obj y ⟶ A := ⟨j,e.hom⟩
  refine ⟨y,b,?_⟩
  intro x f
  obtain ⟨v,hv⟩ := (hj x.base f.base).mp
    ((coGrothendieck_image_sieve i Y.isGroupoid A x.base f.base).mpr
      ⟨x,f,𝟙 _,Category.id_comp _⟩)
  have fac : ∃ k : (map i).obj x ⟶ (map i).obj y, k ≫ b = f := by
    rcases f with ⟨u,l⟩
    change v ≫ j = u at hv
    subst u
    let F := Y.toSchPseudofunctor
    let t := (F.map v.op.toLoc).toFunctor.mapIso e ≪≫
      ((Cat.Hom.toNatIso (F.mapComp j.op.toLoc v.op.toLoc)).app A.fiber).symm
    refine ⟨⟨v,l ≫ t.inv⟩,Hom.ext _ _ rfl ?_⟩
    rw [eqToHom_refl, Category.comp_id]
    exact (Category.assoc l t.inv t.hom).trans (by rw [Iso.inv_hom_id,Category.comp_id])
  obtain ⟨k,hk⟩ := fac
  refine ⟨(map i).preimage k,by change (map i).map ((map i).preimage k) ≫ b = f; rw [Functor.map_preimage,hk],?_⟩
  intro g hg
  apply (map i).map_injective
  rw [Functor.map_preimage]
  have hh := hg.trans hk.symm
  refine coGrothendieck_cancel (fun T => Y.isGroupoid T.unop) _ _ b ?_ hh
  apply (cancel_mono j).mp
  exact congrArg (fun z => z.base) hh

/-- Pointwise comparison on a closed substack of a stack admitting compatible spans from connected covers. -/
theorem qrrClosedPointIso {X Y : StackInGroupoids.{0}} (i : StackInGroupoids.Hom X Y)
    (hi : Stack.IsClosedImmersion i)
    (A : Y.toSchPseudofunctor.CoGrothendieck)
    (d : Y.toSchPseudofunctor.CoGrothendieck → Y.toSchPseudofunctor.CoGrothendieck)
    (p : ∀ x, d x ⟶ x) (r : ∀ x, d x ⟶ A)
    (lift : ∀ {x y} (f : x ⟶ y), ∃ m : d x ⟶ d y, m ≫ p y = p x ≫ f ∧ m ≫ r y = r x)
    (cov : ∀ x, GeometricallyConnected (p x).base ∧ Flat (p x).base ∧
      LocallyOfFinitePresentation (p x).base)
    {Z : StackOver Base} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (f g : X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (point : ∀ x, ∃ e : (map f).obj x ≅ (map g).obj x, e.hom.base = 𝟙 x.base) :
    Nonempty (f ≅ g) := by
  have ff := isClosedImmersion_fibrewise_fullyFaithful i hi
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.full_map i
    (fun T => (ff T.as.unop).2) (fun T => (ff T.as.unop).1)
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map i
    (fun T => (ff T.as.unop).1)
  obtain ⟨V,j,hj,he⟩ := qrrClosedSieve i hi A
  obtain ⟨a,b,ha⟩ := qrrClosedVertex i A j he
  let P : MorphismProperty Y.toSchPseudofunctor.CoGrothendieck := fun _ _ u =>
    GeometricallyConnected u.base ∧ Flat u.base ∧ LocallyOfFinitePresentation u.base
  have res : ∀ x, ∃ (y : X.toSchPseudofunctor.CoGrothendieck)
      (e : (map i).obj y ≅ d ((map i).obj x)), P (e.hom ≫ p ((map i).obj x)) := by
    intro x
    obtain ⟨y,e,⟨u⟩⟩ := qrrClosedRestriction i x _ (p ((map i).obj x))
    obtain ⟨hc,hf,hl⟩ := cov ((map i).obj x)
    exact ⟨y,e,(MorphismProperty.arrow_mk_iso_iff (@GeometricallyConnected) u).mp hc,
      (MorphismProperty.arrow_mk_iso_iff (@Flat) u).mp hf,
      (MorphismProperty.arrow_mk_iso_iff (@LocallyOfFinitePresentation) u).mp hl⟩
  obtain ⟨t,q,s,hq,ht⟩ := qrrClosedSpans (map i) P A d p r lift res a b ha
  have hs (x : X.toSchPseudofunctor.CoGrothendieck) :
      Z.str ((map f).obj x).fiber = Z.str
        ((Z.X.toSchPseudofunctor.map (𝟙 x.base).op.toLoc).toFunctor.obj ((map g).obj x).fiber) := by
    obtain ⟨i, hi⟩ := point x
    rw [← hi]
    exact hom_eq (yoneda.obj _) (T := x.base) ((Z.toBase.app ⟨op x.base⟩).toFunctor.map i.hom.fiber)
  obtain ⟨i, hi⟩ := point a
  obtain ⟨l, h⟩ := exists_natIso_of_connected_spans hDM hSep (map f) (map g)
    (Iso.refl (forget X.toSchPseudofunctor)) hs a t q s ht hq i hi
  exact strongTransIso_of_mapIso f g l h

/-- Pointwise comparison of maps from a closed substack of stable maps into a separated Deligne-Mumford stack gives an isomorphism. -/
theorem qrrStableClosedIso (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {P : StackInGroupoids.{0}} (p : StackInGroupoids.Hom P (stableMapDMRealization Y n β).X)
    (hp : Stack.IsClosedImmersion p)
    {Z : StackOver Base} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (f g : P.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (h : ∀ T : Scheme.{0}, ∀ x : P.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((f.app ⟨op T⟩).toFunctor.obj x ≅ (g.app ⟨op T⟩).toFunctor.obj x)) :
    Nonempty (f ≅ g) := by
  have point : ∀ x, ∃ i : (map f).obj x ≅ (map g).obj x, i.hom.base = 𝟙 x.base := by
    intro x
    obtain ⟨i⟩ := h x.base x.fiber
    exact ⟨(Pseudofunctor.CoGrothendieck.ι Z.X.toSchPseudofunctor x.base).mapIso i, rfl⟩
  rcases qrrStableSpans Y n β with he | ⟨a,d,q,t,hl,hc⟩
  · have empty (x : P.toSchPseudofunctor.CoGrothendieck) : IsEmpty x.base := he ((map p).obj x)
    choose i hi using point
    refine strongTransIso_of_mapIso f g (NatIso.ofComponents i ?_) hi
    intro x y m
    refine Hom.ext _ _ ?_ ?_
    · change m.base ≫ (i y).hom.base = (i x).hom.base ≫ m.base
      calc m.base ≫ (i y).hom.base
          = m.base ≫ 𝟙 y.base := by rw [hi y]
        _ = m.base := Category.comp_id m.base
        _ = 𝟙 x.base ≫ m.base := (Category.id_comp m.base).symm
        _ = (i x).hom.base ≫ m.base := by rw [hi x]
    · exact (empty_fiber_iso_and_subsingleton Z.X (empty x) _ _).2.elim _ _
  · exact qrrClosedPointIso p hp a d q t hl hc hDM hSep f g point

end HodgeAtoms
