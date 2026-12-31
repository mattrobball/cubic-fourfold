module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Let `g : Y' → Y` be a morphism of separated finite-type Deligne–Mumford
stacks over a field `K`, `V` an integral closed substack of `Y`, `T` an
integral closed substack of `Y'`, and `pA : A → Y' ×_Y V` a representable
étale chart with `rA` isomorphic to `pA` followed by the first projection.
If every point of `A` is a specialization of `a` and `a` maps to the
generic point of `T`, then `a` is the only point of `A` mapping to the
generic point of `T`. Step of `flatProperAtlasPullbackAChart`. -/
@[blueprint "stack_flat_proper_atlas_pullback_a_chart_unique"]
theorem flatProperAtlasPullbackAChartUnique {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y)
    (V : IntegralClosedSubstack Y) (T : IntegralClosedSubstack Y')
    (A : Scheme.{u}) (a : A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (_hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (_hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (hspec : ∀ a' : A, a ⤳ a')
    (haT : IsSubstackGenericPointImage Y'.X T.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (a' : A)
    (ha'T : IsSubstackGenericPointImage Y'.X T.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a')) : a' = a := by
  classical
  -- The 2-fibre product over `Spec K`, its first projection, and `pA` as a chart of it.
  set Zover : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.twoFibreProduct g (V.W.inclusionOver Y) with hZoverdef
  set fstHom : StackInGroupoids.Hom Zover.X Y'.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left with hfstdef
  set pA' : StackInGroupoids.Hom (schemeStack A) Zover.X := pA with hpA'def
  have hpA'ét : IsRepresentableWith (HoldsViaSome @Etale) pA' := _hpA
  -- `Zover` is separated, finite type and Deligne-Mumford over `Spec K`.
  have hVprops := closedSubstack_inherits_stack_properties Y V
  have hZover : IsDeligneMumford Zover.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Zover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Zover := by
    have hsepDM := product_separated_dm_stack g (V.W.inclusionOver Y)
      hY'.2.2 hY.2.2 hVprops.2.2 hY'.2.1 hY.2.1 hVprops.2.1 hY'.1 hY.1 hVprops.1
    exact ⟨hsepDM.2, hsepDM.1,
      twoFibreProduct_finiteType g (V.W.inclusionOver Y)
        hY'.1 hY.1 hVprops.1 hY'.2.1 hY.2.1 hVprops.2.1 hY'.2.2 hY.2.2 hVprops.2.2⟩
  -- Both `a` and `a'` have the same point in `|Y'|`: the generic point of `T`.
  obtain ⟨S₁, t₁, x₁, hg₁, he₁⟩ := haT
  obtain ⟨S₂, t₂, x₂, hg₂, he₂⟩ := ha'T
  have hg₁' : IsGenericPoint (StackPoints.ofScheme t₁ x₁) Set.univ := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact hg₁
  have hg₂' : IsGenericPoint (StackPoints.ofScheme t₂ x₂) Set.univ := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact hg₂
  have hgenEq : StackPoints.ofScheme t₁ x₁ = StackPoints.ofScheme t₂ x₂ :=
    integralSubstack_genericPoint_eq Y' T t₁ x₁ hg₁' t₂ x₂ hg₂'
  have hY'eq : StackPoints.ofScheme rA a = StackPoints.ofScheme rA a' := by
    have h1 : StackPoints.ofScheme rA a =
        StackPoints.ofScheme (t₁.vcomp (T.W.inclusionOver Y').left) x₁ := by
      rw [← dmFiniteTypeProperStacks_pointOfScheme]
      exact he₁.symm
    have h2 : StackPoints.ofScheme rA a' =
        StackPoints.ofScheme (t₂.vcomp (T.W.inclusionOver Y').left) x₂ := by
      rw [← dmFiniteTypeProperStacks_pointOfScheme]
      exact he₂.symm
    have hpt_incl : ∀ {U : Scheme.{u}}
        (t : StackInGroupoids.Hom (schemeStack U) T.W.toStack) (s : U),
        ClosedSubstack.pointsMap T.W (StackPoints.ofScheme t s) =
          StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver Y' T.W).left) s := by
      intro U t s
      refine Quot.sound ⟨Spec (U.residueField s),
        ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
          (Y'.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso
          ((ClosedSubstack.inclusionOver Y' T.W).left.naturality
            (U.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso
          (Y'.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField s)))))).symm.app _
    have c1 := congrArg T.W.pointsMap hgenEq
    rw [hpt_incl, hpt_incl] at c1
    rw [h1, h2]
    exact c1
  -- Isomorphic fibre objects give the same point.
  have hofObj_iso : ∀ {Yst : StackInGroupoids.{u}} {Tsch : Scheme.{u}}
      {x y : Yst.toSchPseudofunctor.obj (.mk (op Tsch))} (e : x ≅ y) (s : Tsch),
      StackPoints.ofObj x s = StackPoints.ofObj y s := by
    intro Yst Tsch x y e s
    exact coarseGenericPoint_eq_of_iso x y e s
  -- Through `fst`, the chart point of `pA'` is the point of `rA`, by `_hrAiso`.
  obtain ⟨eiso⟩ := _hrAiso
  have hof_fst : ∀ s : A, stackPointsMap fstHom (StackPoints.ofScheme pA' s) =
      StackPoints.ofScheme rA s := by
    intro s
    rw [stackPointsMap_ofScheme_comp, StackPoints.ofScheme_eq_ofObj,
      StackPoints.ofScheme_eq_ofObj]
    apply hofObj_iso
    exact (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp eiso.symm (.mk (op A)))).app _
  -- The first projection is injective on points: it is base change of a closed
  -- immersion, hence fibrewise fully faithful.
  have hfst_inj : Function.Injective (stackPointsMap fstHom) := by
    apply stackPointsMap_injective_of_fullyFaithful
    intro U
    have hβ : ((V.W.inclusionOver Y).left.app ⟨op U⟩).toFunctor.FullyFaithful :=
      (V.W.objects.prop ⟨op U⟩).fullyFaithfulι
    show ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
      (V.W.inclusionOver Y).left).app ⟨op U⟩).toFunctor.FullyFaithful
    have hπ := twoFiberProduct_pi1_fullyFaithful
      (g.left.app ⟨op U⟩).toFunctor
      ((V.W.inclusionOver Y).left.app ⟨op U⟩).toFunctor hβ
    haveI := hπ.1
    haveI := hπ.2
    rw [TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    exact Functor.FullyFaithful.ofFullyFaithful
      (Limits.CategoricalPullback.π₁ (g.left.app ⟨op U⟩).toFunctor
        ((V.W.inclusionOver Y).left.app ⟨op U⟩).toFunctor)
  -- Hence `a` and `a'` have the same image in the fibre product.
  have hprod : StackPoints.ofScheme pA' a = StackPoints.ofScheme pA' a' := by
    apply hfst_inj
    rw [hof_fst a, hof_fst a']
    exact hY'eq
  -- A comparable pair in an etale chart with the same image is equal.
  exact (etaleChart_eq_of_specializes_of_map_eq Zover hZover pA' hpA'ét a a'
    (hspec a') hprod).symm

end HodgeAtoms.Stack
