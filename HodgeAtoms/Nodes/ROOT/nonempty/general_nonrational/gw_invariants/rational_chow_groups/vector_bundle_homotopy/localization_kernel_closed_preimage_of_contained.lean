module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_chart_field_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_chart_cycle_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_closed_substack_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.single_generator_point_coefficient

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of the localization kernel: a basis cycle whose carrier is contained in the closed
substack is the closed-inclusion pushforward of a basis cycle on the closed substack. -/
@[blueprint "localization_kernel_closed_preimage_of_contained"]
theorem chowLocalizationKernelClosedPreimageOfContained
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (V : {W : IntegralSubstack.IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hle : V.1.W ≤ Z₀) :
    ∃ W : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver X) //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) (Finsupp.single W 1) = Finsupp.single V 1 := by
  classical
  -- Lift the generic point, retaining its height by closedness. The point-height comparison
  -- supplies an integral closed substack on the source without choosing a scheme structure.
  let Z := Z₀.toStackOver X
  obtain ⟨eX, heX⟩ := rationalCycleBasisComparison X hX k
  obtain ⟨U, t, ht, hs⟩ := V.1.etaleAtlas_exists
  obtain ⟨ξ, α, hξ, _, hα, heα⟩ := heX V U t ht hs
  have hxd := (pointHeight_iff_substackDimension X hX k ξ).mpr
    ⟨V.1, U, t, by rw [ite_eq_left V.2.2]; exact V.2.1, ht, hs, hξ⟩
  obtain ⟨a, ha⟩ := show ξ ∈
      Set.range (StackPoints.ofScheme (t.vcomp (V.1.W.inclusionOver X).left)) by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have ha' := (stackPointsMap_ofScheme_comp (Y := V.1.W.toStack) (Z := X.X)
    t (V.1.W.inclusionOver X).left a).trans ha
  obtain ⟨z, hz, hheight⟩ :=
    ClosedSubstack.exists_point_over_of_le X hle (StackPoints.ofScheme t a)
  have hzx := hz.trans ha'
  have hheight' := hheight.trans
    (congrArg (@Order.height _ (specializationPreorder (StackPoints X.X))) ha')
  have hzh : ∃ n : ℕ, @Order.height _ (specializationPreorder (StackPoints Z.X)) z = n ∧
      (n : ℤ) = k := by
    obtain ⟨n, hn, hk⟩ := hxd
    exact ⟨n, hheight'.trans hn, hk⟩
  obtain ⟨W, B, p, hW, hpE, hpS, hcl⟩ := (pointHeight_iff_substackDimension Z hZ k z).mp hzh
  rw [ite_eq_left V.2.2] at hW
  let w : {W : IntegralSubstack.IntegralClosedSubstack Z //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} := ⟨W, hW, V.2.2⟩
  refine ⟨w, ?_⟩
  obtain ⟨F, hF, r, hr⟩ := stack_chart_field_rep Z hZ z
  let _ : Field F := hF
  have hrX : StackPoints.ofScheme (r.vcomp (Z₀.inclusionOver X).left)
      (IsLocalRing.closedPoint F) = ξ := by
    refine (stackPointsMap_ofScheme_comp (Y := Z.X) (Z := X.X)
      r (Z₀.inclusionOver X).left (IsLocalRing.closedPoint F)).symm.trans ?_
    exact (congrArg (stackPointsMap (Z₀.inclusionOver X).left) hr).trans hzx
  obtain ⟨eZ, heZ⟩ := rationalCycleBasisComparison Z hZ k
  obtain ⟨ζ, β, hζ, huniq, hβ, heβ⟩ := heZ w B p hpE hpS
  have hzζ : z = ζ := huniq z (hcl.trans hζ.symm)
  have he1 : rationalCyclePointCoefficient z (eZ (Finsupp.single w (1 : ℚ))) = 1 :=
    (rationalCyclePointCoefficient_singleGenerator hZ k eZ w ζ β heβ hβ z 1).trans
      (ite_eq_left hzζ)
  -- Compare the same field fibre first for the identity and then after the closed inclusion.
  have hid := dmStackProperIdentity Z hZ
  have hfin : IsRepresentableWith
      (fun {P : SchemePresheaf.{u}} {T : Scheme.{u}} (q : P ⟶ yoneda.obj T) =>
        ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ P), IsFinite (yoneda.preimage (e.hom ≫ q)))
      (show StackOver.Hom Z Z from 𝟙 Z.toOver).left := by
    refine IsRepresentableWith.of_fiberwiseEquiv (X := Z.X) (Y := Z.X) (𝟙 Z.X) ?_ _ ?_
    · apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
      intro T
      exact inferInstanceAs (𝟭 (Z.X.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence
    · intro S
      refine ⟨S, Iso.refl _, ?_⟩
      have ht : yoneda.preimage ((Iso.refl (yoneda.obj S)).hom ≫ 𝟙 _) = 𝟙 S :=
        yoneda.map_injective (by simp)
      change IsFinite (yoneda.preimage ((Iso.refl (yoneda.obj S)).hom ≫ 𝟙 _))
      rw [ht]
      infer_instance
  have hz0 := cyclePushforward_coefficient_finite hZ hZ (𝟙 Z.toOver) hid k eZ heZ hfin
    (Finsupp.single w 1) F r (by rw [hr]; exact hzh)
  have hx0 := cyclePushforward_coefficient_finite hZ hX (Z₀.inclusionOver X) hi k eX heX
    (ClosedSubstack.inclusionOver_finite X Z₀) (Finsupp.single w 1) F
    (r.vcomp (Z₀.inclusionOver X).left) (by
      obtain ⟨n, hn, hk⟩ := hxd
      exact ⟨n, (congrArg (@Order.height _
        (specializationPreorder (StackPoints X.X))) hrX).trans hn, hk⟩)
  have hsid : (W.W.inclusionOver Z).left.vcomp (show StackOver.Hom Z Z from 𝟙 Z.toOver).left =
      (W.W.inclusionOver Z).left := stackInGroupoidsCategory.comp_id _
  rw [(properCyclePushforwardFunctoriality Z hZ k).1 hid, LinearMap.id_apply, hr] at hz0
  simp only [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, mul_one] at hz0 hx0
  have hdeg1 : (finitePointFiberDegree (W.W.inclusionOver Z).left r : ℚ) = 1 :=
    (congrArg (fun l : StackInGroupoids.Hom W.W.toStack Z.X =>
      (finitePointFiberDegree l r : ℚ)) hsid.symm).trans (hz0.symm.trans he1)
  have hdeg := finitePointFiberDegree_closedSubstack_inclusion Z₀ (W.W.inclusionOver Z) r
  have hx1 : rationalCyclePointCoefficient ξ
      (eX (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k (Finsupp.single w 1))) = 1 :=
    (congrArg (fun z : StackPoints X.X => rationalCyclePointCoefficient z
      (eX (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k
        (Finsupp.single w 1)))) hrX.symm).trans
      (hx0.trans ((congrArg (fun n : ℕ => (n : ℚ)) hdeg.symm).trans hdeg1))
  -- A pushed basis vector is zero or a multiple of a single basis vector. Its coefficient
  -- at ξ is one, forcing both its support and its multiplicity.
  obtain ⟨J, _, _, _, _, _, _, hpos, hzero⟩ :=
    cyclePushforward_single_spec hZ hX (Z₀.inclusionOver X) hi k w
  by_cases hJ : J.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
  · obtain ⟨U', t', ht', hs'⟩ := J.etaleAtlas_exists
    obtain ⟨ξ', α', _, _, hα', heα'⟩ := heX ⟨J, hJ⟩ U' t' ht' hs'
    have hc := (congrArg (fun u => rationalCyclePointCoefficient ξ (eX u))
      (hpos hJ)).symm.trans hx1
    have hv := (rationalCyclePointCoefficient_singleGenerator hX k eX
      ⟨J, hJ⟩ ξ' α' heα' hα' ξ _).symm.trans hc
    split at hv
    · rename_i h
      refine (hpos hJ).trans ?_
      rw [hv]
      apply eX.injective
      have hEq : α' = α := Subtype.ext (by rw [hα', hα, h])
      subst α'
      exact heα'.trans heα.symm
    · exact (zero_ne_one hv).elim
  · have hc := (congrArg (fun u => rationalCyclePointCoefficient ξ (eX u))
      (hzero hJ)).symm.trans hx1
    simp at hc

end HodgeAtoms.Stack
