module

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.exists
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.zero_chart
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_comp
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_snd
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.chart_push
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.supported_gysin
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.parameter_push
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.parameter_cap
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.principal_row
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.zero_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.EnvelopeDescent
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap


public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.lift_supported
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "L₀(" X ")" => Stacks.AlgebraicGeometry.Scheme.unitModule X
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

variable {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] {g : W ⟶ P}
    [LocallyOfFiniteType g.left] {p : ℤ}
    {c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p}

/-- The square of `T'` over `T` along `W ⟶ P`. -/
local notation "Sq(" a "," r "," b ")" => IsTwoCartesian (Over.Hom.left r) (Over.Hom.left b) (Over.Hom.left a)
  (Over.Hom.left (schemeOverStackMap g))

/-- For flat families over the line the cap on the zero fibre agrees with
proper pushforward of the second principal intersection if the cap on the
total space differs from the proper pushforward by a class supported at zero. -/
theorem bivariantPrincipalComparison {T R H : StackOver S₀}
    (hT : IsSeparatedDMFiniteType T) (hR : IsSeparatedDMFiniteType R)
    (hH : IsSeparatedDMFiniteType H)
    {a : StackOver.Hom T (schemeOverStack P)} (r : StackOver.Hom H T)
    (b : StackOver.Hom H (schemeOverStack W))
    (f : StackOver.Hom R H) (hf : IsProperMorphismDMStacks hR hH f)
    (t : StackInGroupoids.Hom T.X (schemeStack 𝔸(PUnit.{1}; S₀)))
    (t₁ : StackInGroupoids.Hom R.X (schemeStack 𝔸(PUnit.{1}; S₀)))
    (ht : IsFlatMorphismDMStacks t) (ht₁ : IsFlatMorphismDMStacks t₁)
    (hp : (f.left.vcomp r.left).vcomp t = t₁)
    (C : ClosedSubstack T.X) (C₁ : ClosedSubstack R.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver T))
    (hC₁ : IsSeparatedDMFiniteType (C₁.toStackOver R))
    (hj : IsProperMorphismDMStacks hC hT (C.inclusionOver T))
    (hj₁ : IsProperMorphismDMStacks hC₁ hR (C₁.inclusionOver R))
    (hz : IsTwoCartesian (C.toStackOver T).toBase (C.inclusionOver T).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 S₀) fun _ => 0)) t)
    (hz₁ : IsTwoCartesian (C₁.toStackOver R).toBase (C₁.inclusionOver R).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 S₀) fun _ => 0)) t₁)
    {Z : Over S₀} (e : StackOver.Hom (schemeOverStack Z) R) (he : e.left.IsFiberwiseEquiv)
    (m : StackOver.Hom R T) (hm : Cell(R,T;f.left.vcomp r.left,m.left))
    (m₀ : StackOver.Hom (C₁.toStackOver R) (C.toStackOver T))
    (hm₀ : IsTwoCartesian m₀.left (C₁.inclusionOver R).left (C.inclusionOver T).left m.left)
    {C' : StackOver S₀} (hC' : IsSeparatedDMFiniteType C')
    {aC : StackOver.Hom (C.toStackOver T) (schemeOverStack P)}
    {rC : StackOver.Hom C' (C.toStackOver T)} {bC : StackOver.Hom C' (schemeOverStack W)}
    (hs : Sq(aC,rC,bC))
    (ha : (C.inclusionOver T).left.vcomp a.left = aC.left)
    (i : StackOver.Hom (C₁.toStackOver R) C')
    (hir : Cell((C₁.toStackOver R),(C.toStackOver T);i.left.vcomp rC.left,m₀.left))
    (hib : i.left.vcomp bC.left = (C₁.inclusionOver R).left.vcomp (f.left.vcomp b.left))
    (hi : IsProperMorphismDMStacks hC₁ hC' i) {k : ℤ}
    {y : rationalChowGroup T.X (k+1)} {z : rationalChowGroup H.X (k-p+1)}
    (y₁ : rationalChowGroup R.X (k-p+1)) (hc : IsBivariantCap g c a r b y z)
    (hK : IsSeparatedDMFiniteType ((C.inverseImage r.left).toStackOver H))
    (hiK : IsProperMorphismDMStacks hK hH ((C.inverseImage r.left).inclusionOver H))
    (ξ : rationalChowGroup (C.inverseImage r.left).toStack (k-p+1))
    (hξ : chowProperPushforward ℂ (k-p+1) hK hH _ hiK ξ =
        z - chowProperPushforward ℂ (k-p+1) hR hH f hf y₁) :
    IsBivariantCap g c aC rC bC
      ((principalCartierChowIntersection_existsUnique hT C hC hj t ht
        ⟨(C.toStackOver T).toBase, hz⟩ k).exists.choose y)
      (chowProperPushforward ℂ (k-p) hC₁ hC' i hi
        ((principalCartierChowIntersection_existsUnique hR C₁ hC₁ hj₁ t₁ ht₁
          ⟨(C₁.toStackOver R).toBase, hz₁⟩ (k-p)).exists.choose y₁)) := by
  obtain ⟨X,u,hu,hdeg,x,d,hX,hY,_,_,hxp,hdp,α,hx,hd,hxa,hdb,hdr,hα,hzcap⟩ :=
    (isBivariantCap_iff g c a r b y z).mp hc
  let U : Over S₀ := Over.mk (u ≫ P.hom)
  let Y : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
  let w : Y ⟶ U := Over.homMk (pullback.snd g.left u) (by
    change pullback.snd g.left u ≫ u ≫ P.hom = pullback.fst g.left u ≫ W.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
  have : LocallyOfFiniteType U.hom := locallyOfFiniteType_of_schemeOverStack hX
  have : LocallyOfFiniteType Y.hom := locallyOfFiniteType_of_schemeOverStack hY
  have : IsSeparated U.hom := schemeStack_isSeparated_of_isSeparatedStack U hX.2.1
  have : QuasiCompact U.hom := schemeStack_quasiCompact_of_isFiniteTypeStack U hX.2.2
  obtain ⟨ei, hei, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  have hZ := isSeparatedDMFiniteType_of_isFiberwiseEquiv ei hei hR
  have : LocallyOfFiniteType Z.hom := locallyOfFiniteType_of_schemeOverStack hZ
  have : IsSeparated Z.hom := schemeStack_isSeparated_of_isSeparatedStack Z hZ.2.1
  have : QuasiCompact Z.hom := schemeStack_quasiCompact_of_isFiniteTypeStack Z hZ.2.2
  have hep := (equiv_isProper_flat_pureDimensionZero hZ hR e he).1
  obtain ⟨β',hβ'⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hZ hR e he (k-p+1)).2 y₁
  obtain ⟨β,hβ⟩ := (schemeRationalChow Z (k-p+1)).surjective β'
  subst β'
  obtain ⟨F,hF,_⟩ := bivariantPresentationMap e he d hd f
  obtain ⟨hFp, hpush⟩ := bivariantPushChart hZ hY hR hH hep hdp hf F hF
  -- Pull the same parameter to the three presentations.
  obtain ⟨τ,hτ,_⟩ := schemeStackHom_representation (T := X) (B := 𝔸(PUnit.{1}; S₀)) (x.left.vcomp t)
  let σ := w.left ≫ τ
  let ρ := F.left ≫ σ
  have hσ : d.left.vcomp (r.left.vcomp t) = schemeStackMap σ := by
    rw [bivariantPresentationProjection (e := x) (d := d) w r hdr t, hτ]
    exact (schemeStackMap_comp_eq w.left τ).symm
  have hρ : e.left.vcomp t₁ = schemeStackMap ρ := by
    rw [← hp, ← vcomp_assoc_schemeStack f.left,
      bivariantPresentationProjection (e := d) (d := e) F f ⟨hF.some.symm⟩ (r.left.vcomp t), hσ]
    exact (schemeStackMap_comp_eq F.left σ).symm
  obtain ⟨zK,hzK⟩ := bivariantParameterFibre C t hz r
  have hdiff := hξ
  rw [← hzcap, bivariantChartReindex hY hH hdp hdeg, ← hβ', ← hpush] at hdiff
  have hg := bivariantSupportedGysin hH (C.inverseImage r.left) hK hiK (r.left.vcomp t) zK hzK
    Y hY d hd hdp σ hσ (k-p) _ _ ξ hdiff
  let s := τ.appTop (AffineSpace.coord S₀ PUnit.unit)
  obtain ⟨E,hE,hbase,hcap⟩ := bivariantParameterCap c u s k
  obtain ⟨v₀,hv₀,hvcomm,hgpush⟩ := bivariantParameterPush F σ (k-p)
  have heq := (hcap α).trans (hg.trans (hgpush β))
  -- Present the closed fibres of T and R, then pull the first one back along g.
  let I := Stacks.Divisors.zeroScheme X L₀(X) s
  let N := Stacks.Divisors.zeroScheme Z.left L₀(Z.left) (ρ.appTop (AffineSpace.coord S₀ PUnit.unit))
  let J := Stacks.Divisors.zeroScheme Y.left L₀(Y.left) (σ.appTop (AffineSpace.coord S₀ PUnit.unit))
  let A : Over S₀ := Over.mk (I.subschemeι ≫ U.hom)
  let D : Over S₀ := Over.mk (N.subschemeι ≫ Z.hom)
  let V : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
  let u₀ := I.subschemeι ≫ u
  let B : Over S₀ := Over.mk (pullback.fst g.left u₀ ≫ W.hom)
  let j : A ⟶ U := Over.homMk I.subschemeι rfl
  let j₁ : D ⟶ Z := Over.homMk N.subschemeι rfl
  let w₀ : B ⟶ A := Over.homMk (pullback.snd g.left u₀) (by
    change pullback.snd g.left u₀ ≫ I.subschemeι ≫ u ≫ P.hom = pullback.fst g.left u₀ ≫ W.hom
    rw [← Category.assoc I.subschemeι, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
  obtain ⟨hA,q,hqp,hq,hqj,hsq⟩ := bivariantZeroChart C hC t _ hz U hX x hx τ hτ
  obtain ⟨hD,q₁,hq₁p,hq₁,hq₁j,hsq₁⟩ := bivariantZeroChart C₁ hC₁ t₁ _ hz₁ Z hZ e he ρ hρ
  have hqa : q.left.vcomp aC.left = schemeStackMap u₀ := by
    rw [← ha, vcomp_assoc_schemeStack, hqj, ← vcomp_assoc_schemeStack,
      HodgeAtoms.hom_schemeStack_eq_of_iso hxa.some]
    exact (schemeStackMap_comp_eq I.subschemeι u).symm
  obtain ⟨q',hq',hqb,hqr⟩ := bivariantCapPullback hs _ u₀ q hq hqa
  obtain ⟨qi,hqi,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv q' hq'
  have hB := isSeparatedDMFiniteType_of_isFiberwiseEquiv qi hqi hC'
  have hq'p := (equiv_isProper_flat_pureDimensionZero hB hC' q' hq').1
  have : LocallyOfFiniteType D.hom := locallyOfFiniteType_of_schemeOverStack hD
  have : LocallyOfFiniteType B.hom := locallyOfFiniteType_of_schemeOverStack hB
  have : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (J.subschemeι ≫ Y.hom))
  obtain ⟨F₀,hF₀,_⟩ := bivariantPresentationMap q₁ hq₁ q' hq' i
  obtain ⟨hF₀p,hpush₀⟩ := bivariantPushChart hD hB hC₁ hC' hq₁p hq'p hi F₀ hF₀
  obtain ⟨h₂,h₁⟩ := bivariantZeroProjection j j₁ w w₀ F F₀ (pullback.fst g.left u)
    (pullback.fst g.left u₀) x d e q₁ q q' (C.inclusionOver T) (C₁.inclusionOver R)
    r rC f i m m₀ b bC hx hm₀ hm hir hib hqj hq₁j hdr hqr hF hF₀
    (HodgeAtoms.hom_schemeStack_eq_of_iso hdb.some) (HodgeAtoms.hom_schemeStack_eq_of_iso hqb.some)
  have hFE : F₀.left ≫ E.hom = v₀.left := by
    apply (cancel_mono J.subschemeι).mp
    have hE' : E.hom ≫ J.subschemeι = Stacks.Chow.bivariantBaseChangeMap g.left u I.subschemeι := hE
    have hv' : v₀.left ≫ J.subschemeι = N.subschemeι ≫ F.left := hvcomm
    rw [Category.assoc, hE', hv']
    apply pullback.hom_ext
    · rw [Category.assoc, Stacks.Chow.bivariantBaseChangeMap_fst, Category.assoc]
      exact h₁
    · rw [Category.assoc, ← (Stacks.Chow.isPullback_bivariantBaseChangeMap g.left u I.subschemeι).w,
        Category.assoc N.subschemeι]
      exact h₂
  have hzero := bivariantPushCancelIso (A := D) (B := B) (J := V) F₀ v₀ E hbase hFE (k-p) _ _ heq
  have hleft := bivariantPrincipalRow hT C hC hj t ht hz U hX x hxp (bivariantChartFinite x hx)
    τ hτ k hA q hqp hsq α
  have hright := bivariantPrincipalRow hR C₁ hC₁ hj₁ t₁ ht₁ hz₁ Z hZ e hep (bivariantChartFinite e he)
    ρ hρ (k-p) hD q₁ hq₁p hsq₁ β
  rw [← hα, ← hβ', hleft, hright]
  refine (isBivariantCap_iff g c aC rC bC _ _).2 ⟨_, u₀, inferInstance, rfl, q, q',
    hA, hB, hC, hC', hqp, hq'p, _, hq, hq', ⟨eqToIso hqa⟩, hqb, hqr, rfl, ?_⟩
  rw [rationalChowReindex_rfl]
  exact (congrArg (fun a => chowProperPushforward ℂ (k-p) hB hC' q' hq'p
    (schemeRationalChow B (k-p) a)) hzero).trans (hpush₀ (k-p) _)

end HodgeAtoms.Stack
