module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen

import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_equiv_coarse_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_equiv_whole_normal_equiv

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace

import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange

import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Local common chart for order proportionality at a divisor `V₁` of the coarse space
`M`: in the coarse package for `S = W~` with coarse moduli space `(M, π)`, given a
comparison isomorphism `e` of function fields (`π` factors through the whole substack
of `M` by `π₀` with `ν* ∘ e⁻¹` the pullback along `π₀`), a `k`-dimensional divisor `D`
of `S` and a `k`-dimensional divisor `D'` of the normalization source `M~` of the whole
substack of `M`, both having the same reduced image `V₁` in `M` (in the sense of
`cyclePushforward_single_spec`, with coarse degrees `d` and `d'`), the factorisation
`π₀` and its chart `U₀` for the pullback equation exist, and there is one integral
locally Noetherian scheme `Wc` with a point `w` lying over the generic points of `D`
and of `D'` and morphisms `q : h_Wc ⟶ S`, `q' : h_Wc ⟶ M~` such that `q` is representable
étale and the composites of `q` and `q'` to `M` agree up to modification. No surjectivity
is claimed for `q`, and no étale, surjectivity or dominance property is claimed for `q'`:
`q'` can ramify over `M` (for instance for `S = [P¹/μ₂]` and `M~ = P¹`, `Wc = P¹` gives a
representable étale atlas map `q` while `q'` is the quotient map `z ↦ z²`, ramified of
index 2 over the coarse divisor). -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_local_identity.order_proportionality_common_chart"]
theorem coarseLocalIdentity_order_proportionality_common_chart {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (hstab : genericStabilizerOrder X W =
      genericStabilizerOrder ν.source ν.sourceWhole)
    (e : substackFunctionField X W ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole)
    (he : ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e.symm.toRingHom)) :
    ∀ (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r : StackOver.Hom (i.1.W.toStackOver ν.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d : ℕ)
      (r' : StackOver.Hom (j.1.W.toStackOver νM.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d' : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r ∧
        Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i.1 V₁ r d) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r' ∧
        Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r'.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j.1 V₂ r' d') →
      V₁ = V₂ →
      ∃ (π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)))
        (U₀ : Scheme.{u})
        (i₀ : U₀ ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
        (j₀ : U₀ ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.1)
        (Wc : Scheme.{u}) (_hWcInt : AlgebraicGeometry.IsIntegral Wc) (_hWcLN : IsLocallyNoetherian Wc)
        (q : StackInGroupoids.Hom (schemeStack Wc) ν.source.X)
        (q' : StackInGroupoids.Hom (schemeStack Wc) νM.source.X)
        (w : Wc),
        IsRepresentableWith (HoldsViaSome @Etale) q ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
          π.left) ∧
        IsOpenImmersion i₀ ∧ DenseRange i₀ ∧ AlgebraicGeometry.IsIntegral U₀ ∧
        IsDominant i₀ ∧ IsDominant j₀ ∧
        (∀ [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1]
          [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.1]
          [AlgebraicGeometry.IsIntegral U₀] [IsDominant i₀] [IsDominant j₀]
          (x : substackFunctionField (StackOver.ofAlgSpace M) MWhole),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₀)
            ((ν.fieldIso.toRingHom.comp e.symm.toRingHom) x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap j₀) x) ∧
        (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) i.1.W.toStack) (x : T),
          @IsGenericPoint (dmFiniteTypeProperStacks.points i.1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology i.1.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme i.1.W.toStack T t x) Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme ν.source.X Wc q w =
            dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
              (Pseudofunctor.StrongTrans.vcomp t
                (show StackInGroupoids.Hom i.1.W.toStack ν.source.X from
                  (ClosedSubstack.inclusionOver ν.source i.1.W).left)) x) ∧
        (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) j.1.W.toStack) (x : T),
          @IsGenericPoint (dmFiniteTypeProperStacks.points j.1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology j.1.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme j.1.W.toStack T t x) Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme νM.source.X Wc q' w =
            dmFiniteTypeProperStacks.pointOfScheme νM.source.X T
              (Pseudofunctor.StrongTrans.vcomp t
                (show StackInGroupoids.Hom j.1.W.toStack νM.source.X from
                  (ClosedSubstack.inclusionOver νM.source j.1.W).left)) x) ∧
        Nonempty (((show (schemeStack Wc).toSchPseudofunctor ⟶
            MWhole.W.toStack.toSchPseudofunctor from (q.vcomp π₀.left)) ≫
            (show MWhole.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ≅
          ((show (schemeStack Wc).toSchPseudofunctor ⟶
            MWhole.W.toStack.toSchPseudofunctor from (q'.vcomp νM.nu.left)) ≫
            (show MWhole.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left))) := by
  classical
  intro i j V₁ V₂ r d r' d' hr hr' hV
  obtain ⟨π₀, hπ₀, hfield⟩ := he
  rw [stackFunctionFieldPullback_eq_substack] at hfield
  obtain ⟨c, U₀, i₀, j₀, hc, hcchart, hi, hdense, hUint, hiDom, hjDom, hfun⟩ :=
    (substackFunctionFieldPullback_def _ _ _ _ _ _).mp hfield
  obtain ⟨chart⟩ := sectionOrderChartEtale_exists X W ν i.1
  have hNormal : IsNormalDMStack (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
    coarseDivisor_coarse_normal ν.source
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ ν.normal M π hM hCoarse
  obtain ⟨ē, hequiv, hνequiv, hcomp, hproper⟩ :=
    coarseDivisor_whole_normal_equiv hM MWhole hMtop νM hNormal
  let q' : StackInGroupoids.Hom (schemeStack chart.U) νM.source.X :=
    chart.p.vcomp (π.left.vcomp ē.left)
  refine ⟨π₀, U₀, i₀, j₀, chart.U, chart.hIntegral, chart.hLocallyNoetherian,
    chart.p, q', chart.u, chart.hp, hπ₀, hi, hdense, hUint, hiDom, hjDom, ?_,
    chart.hGeneric, ?_, ?_⟩
  · intro _ _ _ _ _ x
    exact hfun x
  · subst V₂
    obtain ⟨Ti, ti, xi, hgi, heqi⟩ := chart.hGeneric
    obtain ⟨chartj⟩ := sectionOrderChartEtale_exists (StackOver.ofAlgSpace M) MWhole νM j.1
    obtain ⟨Tj, tj, xj, hgj, heqj⟩ := chartj.hGeneric
    have hGenericMap : ∀ {A B : StackInGroupoids.{u}}
        (f : StackInGroupoids.Hom A B)
        (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology B)
          {y | ∃ a : StackFieldPoint A.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points B from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (f.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
        (x : dmFiniteTypeProperStacks.points A),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology A) x Set.univ →
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap f x) Set.univ := by
      intro A B f hd x hx
      obtain ⟨g, hg, hform⟩ := stackPoints_map_continuous f
      have hgEq : g = stackPointsMap f := by
        funext z
        obtain ⟨a, rfl⟩ := StackPoints.exists_rep z
        exact (hform a).trans (stackPointsMap_mk f a.S a.isSpecOfField a.x).symm
      have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
          (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap f) := hgEq ▸ hg
      have hrange : Set.range (stackPointsMap f) =
          {y | ∃ a : StackFieldPoint A.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points B from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (f.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          obtain ⟨a, rfl⟩ := StackPoints.exists_rep z
          exact ⟨a, stackPointsMap_mk f a.S a.isSpecOfField a.x⟩
        · rintro ⟨a, rfl⟩
          exact ⟨Quot.mk _ a, stackPointsMap_mk f a.S a.isSpecOfField a.x⟩
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points A) := dmFiniteTypeProperStacks.pointsTopology A
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points B) := dmFiniteTypeProperStacks.pointsTopology B
      apply isGenericPoint_map_of_denseRange hcont _ hx
      change @Dense _ (dmFiniteTypeProperStacks.pointsTopology B) (Set.range (stackPointsMap f))
      rw [hrange]
      exact hd
    have hgiV := hGenericMap r.left hr.2.2.1 _ hgi
    have hgjV := hGenericMap r'.left hr'.2.2.1 _ hgj
    have hsame : stackPointsMap r.left (dmFiniteTypeProperStacks.pointOfScheme i.1.W.toStack Ti ti xi) =
        stackPointsMap r'.left (dmFiniteTypeProperStacks.pointOfScheme j.1.W.toStack Tj tj xj) := by
      exact stackPoints_generic_eq_qs_base (V₁.W.toStackOver (StackOver.ofAlgSpace M))
        (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) _ _ hgiV hgjV
    let n : StackInGroupoids.Hom νM.source.X (StackOver.ofAlgSpace M).X :=
      (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
        νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left
    have hninj : Function.Injective (stackPointsMap n) := by
      apply stackPointsMap_injective_of_fullyFaithful
      intro T
      letI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff n).mp hνequiv T
      exact Functor.FullyFaithful.ofFullyFaithful _
    refine ⟨Tj, tj, xj, hgj, ?_⟩
    apply hninj
    have hpoint : stackPointsMap n (dmFiniteTypeProperStacks.pointOfScheme νM.source.X chart.U q' chart.u) =
        stackPointsMap n (dmFiniteTypeProperStacks.pointOfScheme νM.source.X Tj
          (tj.vcomp (ClosedSubstack.inclusionOver νM.source j.1.W).left) xj) := by
      have hfirst : stackPointsMap n
          (dmFiniteTypeProperStacks.pointOfScheme νM.source.X chart.U q' chart.u) =
          stackPointsMap π.left (dmFiniteTypeProperStacks.pointOfScheme ν.source.X chart.U chart.p chart.u) := by
        have hcompPts := congrFun (stackPointsMap_comp_of_iso ē.left n
          (Pseudofunctor.StrongTrans.id (StackOver.ofAlgSpace M).X.toSchPseudofunctor)
          hcomp.some) (stackPointsMap π.left
            (dmFiniteTypeProperStacks.pointOfScheme ν.source.X chart.U chart.p chart.u))
        have hπe := congrFun (stackPointsMap_comp_of_iso π.left ē.left
          (π.left.vcomp ē.left) (Iso.refl _))
          (dmFiniteTypeProperStacks.pointOfScheme ν.source.X chart.U chart.p chart.u)
        change stackPointsMap n (stackPointsMap ē.left (stackPointsMap π.left
          (dmFiniteTypeProperStacks.pointOfScheme ν.source.X chart.U chart.p chart.u))) = _ at hcompPts
        have hid := congrFun (stackPointsMap_id (StackOver.ofAlgSpace M).X)
          (stackPointsMap π.left (dmFiniteTypeProperStacks.pointOfScheme ν.source.X chart.U chart.p chart.u))
        change stackPointsMap ē.left (stackPointsMap π.left
          (dmFiniteTypeProperStacks.pointOfScheme ν.source.X chart.U chart.p chart.u)) = _ at hπe
        change stackPointsMap n (StackPoints.ofScheme (chart.p.vcomp (π.left.vcomp ē.left)) chart.u) = _
        exact (congrArg (stackPointsMap n)
          (stackPointsMap_ofScheme_comp chart.p (π.left.vcomp ē.left) chart.u).symm).trans
          ((congrArg (stackPointsMap n) hπe.symm).trans (hcompPts.trans hid))
      have hsecond : stackPointsMap π.left
          (dmFiniteTypeProperStacks.pointOfScheme ν.source.X chart.U chart.p chart.u) =
          stackPointsMap (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) V₁.W).left
            (stackPointsMap r.left (dmFiniteTypeProperStacks.pointOfScheme i.1.W.toStack Ti ti xi)) := by
        have hp := congrFun (stackPointsMap_comp_of_iso r.left
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) V₁.W).left
          ((ClosedSubstack.inclusionOver ν.source i.1.W).left.vcomp π.left) hr.2.1.some)
          (dmFiniteTypeProperStacks.pointOfScheme i.1.W.toStack Ti ti xi)
        change stackPointsMap (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) V₁.W).left
          (stackPointsMap r.left (StackPoints.ofScheme ti xi)) = _ at hp
        have hp' := congrFun (stackPointsMap_comp_of_iso
          (ClosedSubstack.inclusionOver ν.source i.1.W).left π.left
          ((ClosedSubstack.inclusionOver ν.source i.1.W).left.vcomp π.left) (Iso.refl _))
          (StackPoints.ofScheme ti xi)
        change stackPointsMap π.left (stackPointsMap
          (ClosedSubstack.inclusionOver ν.source i.1.W).left (StackPoints.ofScheme ti xi)) = _ at hp'
        have hz := (stackPointsMap_ofScheme_comp ti
          (ClosedSubstack.inclusionOver ν.source i.1.W).left xi).trans heqi.symm
        exact (congrArg (stackPointsMap π.left) hz).symm.trans (hp'.trans hp.symm)
      have hthird : stackPointsMap (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) V₁.W).left
            (stackPointsMap r'.left (dmFiniteTypeProperStacks.pointOfScheme j.1.W.toStack Tj tj xj)) =
          stackPointsMap n (dmFiniteTypeProperStacks.pointOfScheme νM.source.X Tj
            (tj.vcomp (ClosedSubstack.inclusionOver νM.source j.1.W).left) xj) := by
        have hp := congrFun (stackPointsMap_comp_of_iso r'.left
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) V₁.W).left
          ((ClosedSubstack.inclusionOver νM.source j.1.W).left.vcomp n) hr'.2.1.some)
          (dmFiniteTypeProperStacks.pointOfScheme j.1.W.toStack Tj tj xj)
        have hp' := congrFun (stackPointsMap_comp_of_iso
          (ClosedSubstack.inclusionOver νM.source j.1.W).left n
          ((ClosedSubstack.inclusionOver νM.source j.1.W).left.vcomp n) (Iso.refl _))
          (StackPoints.ofScheme tj xj)
        change stackPointsMap (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) V₁.W).left
          (stackPointsMap r'.left (StackPoints.ofScheme tj xj)) = _ at hp
        change stackPointsMap n (stackPointsMap
          (ClosedSubstack.inclusionOver νM.source j.1.W).left (StackPoints.ofScheme tj xj)) = _ at hp'
        exact hp.trans (hp'.symm.trans (congrArg (stackPointsMap n)
          (stackPointsMap_ofScheme_comp tj (ClosedSubstack.inclusionOver νM.source j.1.W).left xj)))
      exact hfirst.trans (hsecond.trans ((congrArg _ hsame).trans hthird))
    exact hpoint
  · have hπeq := strongTrans_eq_of_modification_ofAlgSpace hπ₀
    have hne : ē.left.vcomp (νM.nu.left.vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left) =
        Pseudofunctor.StrongTrans.id (StackOver.ofAlgSpace M).X.toSchPseudofunctor := by
      apply strongTrans_eq_of_modification_ofAlgSpace
      exact ⟨hcomp.some.hom.as⟩
    have ha : (chart.p.vcomp π₀.left).vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left =
        chart.p.vcomp (π₀.left.vcomp
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left) := by
      apply strongTrans_eq_of_modification_ofAlgSpace
      exact ⟨(Pseudofunctor.StrongTrans.associator chart.p π₀.left
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).hom.as⟩
    have hleft : (chart.p.vcomp π₀.left).vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left =
        chart.p.vcomp π.left := ha.trans (congrArg (chart.p.vcomp ·) hπeq)
    have hb : (q'.vcomp νM.nu.left).vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left =
        q'.vcomp (νM.nu.left.vcomp
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left) := by
      apply strongTrans_eq_of_modification_ofAlgSpace
      exact ⟨(Pseudofunctor.StrongTrans.associator q' νM.nu.left
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).hom.as⟩
    have hc : (π.left.vcomp ē.left).vcomp (νM.nu.left.vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left) =
        π.left.vcomp (ē.left.vcomp (νM.nu.left.vcomp
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) := by
      apply strongTrans_eq_of_modification_ofAlgSpace
      exact ⟨(Pseudofunctor.StrongTrans.associator π.left ē.left
        (νM.nu.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)).hom.as⟩
    have hd : π.left.vcomp (Pseudofunctor.StrongTrans.id
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) = π.left := by
      apply strongTrans_eq_of_modification_ofAlgSpace
      exact ⟨(Pseudofunctor.StrongTrans.rightUnitor π.left).hom.as⟩
    have he' : (chart.p.vcomp (π.left.vcomp ē.left)).vcomp
        (νM.nu.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left) =
        chart.p.vcomp ((π.left.vcomp ē.left).vcomp
          (νM.nu.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) := by
      apply strongTrans_eq_of_modification_ofAlgSpace
      exact ⟨(Pseudofunctor.StrongTrans.associator chart.p (π.left.vcomp ē.left)
        (νM.nu.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)).hom.as⟩
    have hright : (q'.vcomp νM.nu.left).vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left =
        chart.p.vcomp π.left := by
      rw [hb]
      change (chart.p.vcomp (π.left.vcomp ē.left)).vcomp _ = _
      rw [he', hc, hne]
      exact congrArg (chart.p.vcomp ·) hd
    exact ⟨eqToIso (hleft.trans hright.symm)⟩

end HodgeAtoms.Stack
