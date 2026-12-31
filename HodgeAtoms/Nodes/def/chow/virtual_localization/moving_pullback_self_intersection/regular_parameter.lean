module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_regular
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open IntegralSubstack

/-- A section cutting out a closed locus on a chart is regular on the chart
of an integral substack that meets the complement. -/
theorem IntegralSubstack.IntegralClosedSubstack.chart_parameter_regular
    {B : Scheme.{u}} {X : StackOver B} (L : IntegralClosedSubstack X)
    (Z : ClosedSubstack X.X) (hn : ¬ L.W ≤ Z)
    {A P : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack A) X.X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (p : P ⟶ A) (j : StackInGroupoids.Hom (schemeStack P) L.W.toStack)
    (hj : IsTwoCartesian j (schemeStackMap p) (L.W.inclusionOver X).left a)
    (t : Γ(P, ⊤)) (ht : ∀ {S : Scheme.{u}} (r : S ⟶ P), r.appTop t = 0 →
      Z.objects.prop ⟨op S⟩ ((a.app ⟨op S⟩).toFunctor.obj (schemePt (r ≫ p)))) :
    t ∈ nonZeroDivisors Γ(P, ⊤) := by
  have hje := isRepresentableWith_fst_of_isTwoCartesian hj he
  have hjs := isRepresentableWith_fst_of_isTwoCartesian hj hs
  have : IsReduced P := L.etaleAtlases_reduced P j hje hjs
  refine IntegralClosedSubstack.regular_of_open_chart L Z hn (StackPoints.ofScheme j) (etaleChart_isOpenMap j hje) t ?_
  intro x hx
  let S := Spec (P.residueField x)
  let r := P.fromSpecResidueField x
  have hr : r.appTop t = 0 := by
    apply (basicOpen_eq_bot_iff _).mp
    change S.basicOpen (r.app ⊤ t) = ⊥
    rw [← Scheme.preimage_basicOpen]
    apply bot_unique
    intro y hy
    change r y ∈ P.basicOpen t at hy
    exact (hx (P.fromSpecResidueField_apply x y ▸ hy)).elim
  let v := (j.app ⟨op P⟩).toFunctor.obj ⟨⟨𝟙 P⟩⟩
  let u := (L.W.toStack.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj v
  have hu : Z.objects.prop ⟨op S⟩ u.obj := by
    obtain ⟨e⟩ := hj.twoCell
    have hc : Nonempty (((j.app ⟨op S⟩).toFunctor.obj (schemePt r)).obj ≅
        (a.app ⟨op S⟩).toFunctor.obj (schemePt (r ≫ p))) := by
      rw [← schemeStackMap_obj_schemePt p (op S) r]
      exact ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op S⟩)).app (schemePt r)⟩
    have hjr : Nonempty ((j.app ⟨op S⟩).toFunctor.obj (schemePt r) ≅ u) := by
      have h : ((schemeStack P).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ⟨⟨𝟙 P⟩⟩ = schemePt r := by
        rw [← schemePt_eq_mk (𝟙 P), schemePt_map, Category.comp_id]
        rfl
      refine ⟨(j.app ⟨op S⟩).toFunctor.mapIso (eqToIso h.symm) ≪≫ ?_⟩
      exact (Cat.Hom.toNatIso (j.naturality r.op.toLoc)).app ⟨⟨𝟙 P⟩⟩
    have := Z.isClosedUnderIsomorphisms
    exact (Z.objects.prop _).prop_of_iso
      (hc.some.symm ≪≫ ((L.W.inclusionOver X).left.app ⟨op S⟩).toFunctor.mapIso hjr.some) (ht r hr)
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
  exact ⟨Quot.mk _ ⟨S, ⟨P.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, ⟨u.obj, hu⟩⟩, rfl⟩

end HodgeAtoms.Stack
