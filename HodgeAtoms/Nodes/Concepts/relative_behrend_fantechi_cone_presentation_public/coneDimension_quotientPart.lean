module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_quotient_lift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.bundle_universal_section
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_local_lift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.quotient_universal_map

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The base change to a scheme `U` of the projection from the inverse image in `V₁` of a closed
substack `Z` of the quotient `[A₁/A₀]` to `Z` has an étale atlas by a scheme that is smooth over
`U` of relative dimension the rank of `M₀`. -/
theorem quotientPart_exists_smooth_chart {S : Scheme.{0}} {X : StackOver S}
    {hX : IsDeligneMumford X.X} {r₁ r₀ : ℕ}
    {M₁ M₀ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier}
    {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁}
    (hr₀ : ∀ x t, (M₀.pullback x).rank t = r₀)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    {W Z : StackInGroupoids.{0}} (j : StackInGroupoids.Hom W V₁.total)
    (f : StackInGroupoids.Hom W Z) (qMap : StackInGroupoids.Hom V₁.total Q.ambient.X)
    (hq : qMap = (Q.bundleEq ▸ Q.quotient).left)
    (i : StackInGroupoids.Hom Z Q.ambient.X) (hcart : IsTwoCartesian j f qMap i)
    (U : Scheme.{0}) (a : StackInGroupoids.Hom (schemeStack U) Z) :
    ∃ (V : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f a)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      SmoothOfRelativeDimension r₀ (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
        (Y := yoneda.obj U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f a)))) := by
  obtain ⟨U', e, s, he, hes, ⟨θ⟩⟩ := exists_etale_lift_of_affine_lifts qMap U (a.vcomp i)
    (fun V k hV => by
      have : IsAffine ((Pseudofunctor.CoGrothendieck.map (a.vcomp i)).obj
        ⟨V, show ULift.{1} (Discrete (V ⟶ U)) from ⟨⟨k⟩⟩⟩).base := hV
      exact quotientPart_exists_lift_of_isAffine Q qMap hq _)
  let σ : V₁.total.toSchPseudofunctor.CoGrothendieck := ⟨U', s⟩
  obtain ⟨x', g', a', hg', huniv⟩ := exists_universal_bundle_section M₀
    ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj σ) (hr₀ _)
  obtain ⟨y, r, ι, hr, hu⟩ := quotientPart_exists_universal_map Q qMap hq σ x' g' a' huniv
  let pt₁ : Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor :=
    ⟨U', show ULift.{1} (Discrete (U' ⟶ U)) from ⟨⟨e⟩⟩⟩
  let pt₂ : Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor :=
    (Pseudofunctor.CoGrothendieck.map (schemeStackMap e)).obj
      ⟨U', show ULift.{1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩⟩
  have hpt : pt₁ = pt₂ := by
    exact congrArg (fun k : (schemeStack U).toSchPseudofunctor.obj ⟨op U'⟩ =>
      (⟨U', k⟩ : Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor))
      (schemeStackMap_app_id e).symm
  let κ : (Pseudofunctor.CoGrothendieck.map qMap).obj σ ≅
      (Pseudofunctor.CoGrothendieck.map ((schemeStackMap e).vcomp (a.vcomp i))).obj
        ⟨U', show ULift.{1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩⟩ :=
    (Pseudofunctor.CoGrothendieck.ι Q.ambient.X.toSchPseudofunctor U').mapIso θ ≪≫
      (Pseudofunctor.CoGrothendieck.map (a.vcomp i)).mapIso (eqToIso hpt)
  let κb : U' ≅ U' :=
    (Pseudofunctor.CoGrothendieck.forget Q.ambient.X.toSchPseudofunctor).mapIso κ
  obtain ⟨p, hpe, hps, hp⟩ := exists_etale_chart_of_universal_point hcart a e hes y (r ≫ κ.hom)
    (fun v p => by
      obtain ⟨n, hn, hn'⟩ := hu v (p ≫ κ.inv)
      refine ⟨n, ?_, fun m hm => hn' m ?_⟩
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ.hom) hn).trans (by simp))
      · refine Eq.trans ?_ (congrArg (· ≫ κ.inv) hm)
        simp)
  refine ⟨y.base, p, hpe, hps, ?_⟩
  rw [hp]
  have hb : (r ≫ κ.hom).base = ι.hom ≫ g'.base ≫ κb.hom := by
    refine Eq.trans ?_ ((congrArg (· ≫ κb.hom) hr).trans (Category.assoc _ _ _))
    exact (Pseudofunctor.CoGrothendieck.forget Q.ambient.X.toSchPseudofunctor).map_comp _ _
  rw [hb]
  have h1 : SmoothOfRelativeDimension (0 + (r₀ + (0 + 0))) (ι.hom ≫ g'.base ≫ κb.hom ≫ e) :=
    inferInstance
  simpa using h1

/-- The inverse image of a closed substack of the ambient quotient along the
quotient map gains the rank of the degree-zero module in dimension. -/
@[blueprint "bf_quotient_inverseImage_dimension"]
theorem quotientPart_inverseImage_hasDimensionAt {S : Scheme.{0}} [IsLocallyNoetherian S]
    (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r₁ r₀ : ℕ}
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (V₀ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₀ M₀)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    (Z : ClosedSubstack Q.ambient.X) {n : ℤ}
    (dim : ∀ z : GeometricPoint (Z.toStackOver Q.ambient).X,
      HasDimensionAt (Z.toStackOver Q.ambient) z n) :
    ∀ x : GeometricPoint ((Z.inverseImage Q.quotient.left).toStackOver Q.bundle).X,
      HasDimensionAt ((Z.inverseImage Q.quotient.left).toStackOver Q.bundle) x
        (n + (r₀ : ℤ)) := by
  obtain ⟨r, ⟨sq⟩⟩ := cartier_inverseImage_isTwoCartesian Q.quotient Z
  have hcart : IsTwoCartesian ((Z.inverseImage Q.quotient.left).inclusionOver Q.bundle).left
      r.left Q.quotient.left (Z.inclusionOver Q.ambient).left :=
    isTwoCartesian_swap ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
  have key : ∀ (B : StackOver S) (hB : B = ⟨V₁.total, V₁.proj.vcomp X.toBase⟩)
      (q : StackOver.Hom B Q.ambient) (W : StackInGroupoids.{0}) (j : StackInGroupoids.Hom W B.X)
      (f : StackInGroupoids.Hom W (Z.toStackOver Q.ambient).X),
      IsTwoCartesian j f q.left (Z.inclusionOver Q.ambient).left →
      (hB ▸ q).left = (Q.bundleEq ▸ Q.quotient).left →
      ∀ A : SmoothAtlas (Z.toStackOver Q.ambient).X.toSchPseudofunctor, ∃ (V : Scheme.{0})
        (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f A.map)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        SmoothOfRelativeDimension r₀ (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
          (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f A.map)))) := by
    intro B hB q W j f hc hq A
    subst hB
    exact quotientPart_exists_smooth_chart V₀.rank_eq Q j f q.left hq _ hc A.U A.map
  have hw : r.left.vcomp (Z.toStackOver Q.ambient).toBase =
      ((Z.inverseImage Q.quotient.left).toStackOver Q.bundle).toBase := Over.w r
  intro x
  exact hasDimensionAt_add_of_smooth_charts r.left r₀
    (key _ Q.bundleEq Q.quotient _ _ _ hcart rfl) ⟨@eqToIso _ (_) _ _ hw⟩ x (dim _)

end HodgeAtoms.Stack
