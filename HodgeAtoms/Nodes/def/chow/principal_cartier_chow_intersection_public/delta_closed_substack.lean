module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_cycle
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_regular
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.scheme_components
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.component_multiplicities
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.zero_fibre_coefficient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.CartesianSquare
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

/-! # The Cartier intersection of a closed substack on which the parameter is flat -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The zero scheme on `P` of the pullback along `f : P ⟶ A` of a function `g` on `A`. -/
local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The dimension of a point of a scheme over a field. -/
local notation "dimAt[" p "]" =>
  Stacks.Chow.relativeDimension
    (Stacks.Chow.ChowSituation.dimensionFunction (Stacks.Chow.fieldChowSituation _)) p

/-- The coordinate of a map to the affine line. -/
local notation "crd[" τ ", " S "]" => Scheme.Hom.appTop τ (AffineSpace.coord S PUnit.unit)

/-- The zero scheme of the pulled-back coordinate is the zero fibre of the composite map. -/
private theorem isPullback_zeroScheme_comp {S A P : Scheme.{u}} (τ : A ⟶ 𝔸(PUnit.{u + 1}; S))
    (f : P ⟶ A) :
    ∃ v : Zp[A, f, crd[τ, S]].subscheme ⟶ S,
      IsPullback Zp[A, f, crd[τ, S]].subschemeι v (f ≫ τ)
        (AffineSpace.homOfVector (𝟙 S) fun _ => 0) := by
  have h₁ := (Stacks.Divisors.isPullback_zeroSchemePullbackMap f
    (Stacks.AlgebraicGeometry.Scheme.unitModule A) crd[τ, S]).flip
  have h₂ := (cartier_coordinate_pullback τ).flip
  exact ⟨_, (h₁.paste_horiz h₂).flip⟩

/-- Inverse images of closed substacks preserve inclusions. -/
private theorem inverseImage_le_inverseImage {X Y : StackInGroupoids.{u}} {V W : ClosedSubstack Y}
    (h : V ≤ W) (f : StackInGroupoids.Hom X Y) : V.inverseImage f ≤ W.inverseImage f :=
  ClosedSubstack.le_iff.mpr fun T x hx =>
    (ClosedSubstack.mem_inverseImage_iff W f T x).mpr
      (ClosedSubstack.le_iff.mp h T _ ((ClosedSubstack.mem_inverseImage_iff V f T x).mp hx))

/-- The zero fibre of one component `V` of a closed substack `F` with an étale atlas `A`: `V` has an
atlas `i : B ⟶ A` which is a closed subscheme, `V` is not contained in the zero fibre, and at every
point `x` of dimension `b` of the zero scheme of `A` over the generic point of `R`, the coefficient
at `R` of the zero fibre of `V` is an integer which is the length of the zero scheme on `B` at every
point over `x`, and is zero if there is no such point. -/
private theorem component_coefficient {K : Type u} [Field K]
    {D : StackOver (Spec (CommRingCat.of K))} (C F : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K))))
    (z : StackInGroupoids.Hom C.toStack (schemeStack (Spec (CommRingCat.of K))))
    (hz : IsTwoCartesian z (C.inclusionOver D).left (HodgeAtoms.schemeStackMap
      (AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of K))) fun _ => 0)) t)
    {A : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack A) F.toStack)
    (pA : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pA]
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (τ : A ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K))) [Flat τ]
    (hτ : (p.vcomp (F.inclusionOver D).left).vcomp t = HodgeAtoms.schemeStackMap τ)
    (b : ℤ) (hdim : ∀ a : A, dimAt[pA] a ≤ b + 1)
    (V : IntegralClosedSubstack D) (hVF : V.W ≤ F)
    (hV : V.dimension = WithBot.some (Int.toNat (b + 1) : ℕ∞))
    (R : {R : IntegralClosedSubstack (C.toStackOver D) //
      R.dimension = WithBot.some (Int.toNat b : ℕ∞) ∧ 0 ≤ b})
    (c : StackPoints C.toStack)
    (hc : closure {c} = Set.range (ClosedSubstack.pointsMap R.1.W))
    (ζ : A) (hζ : dimAt[pA] ζ = b)
    (hcζ : ClosedSubstack.pointsMap C c =
      StackPoints.ofScheme (p.vcomp (F.inclusionOver D).left) ζ) :
    ¬ V.W ≤ C ∧
    ∃ (B : Scheme.{u}) (i : B ⟶ A), AlgebraicGeometry.IsClosedImmersion i ∧
      AlgebraicGeometry.IsReduced B ∧
      ∃ _ : IsLocallyNoetherian Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme,
      (∀ a : A, StackPoints.ofScheme (p.vcomp (F.inclusionOver D).left) a ∈
        Set.range (ClosedSubstack.pointsMap V.W) ↔ a ∈ Set.range i.base) ∧
      (∀ η : B, η ∈ genericPoints B → dimAt[pA] (i.base η) = b + 1) ∧
      ∃ n : ℤ, (closedSubstackFundamentalCycle_existsUnique (C.toStackOver D) hC
          (V.W.inverseImage (C.inclusionOver D).left) b).exists.choose R = (n : ℚ) ∧
        (∀ y : Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme,
          i.base (Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subschemeι.base y) = ζ →
          n = SchemeFundamentalCyclePreparation.genericComponentLengthCycle
            Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme y) ∧
        ((∀ y : Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme,
          i.base (Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subschemeι.base y) ≠ ζ) →
          n = 0) := by
  classical
  have hA : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian pA
  have hb1 : (((b + 1).toNat : ℕ) : ℤ) = b + 1 :=
    Int.toNat_of_nonneg (by have := R.2.2; omega)
  obtain ⟨B, i, q, hi, hB, hqE, hqS, hq, hpt, hmem, hd, hne⟩ :=
    exists_component_atlas F p pA hpE hpS V hVF
  have hgenB : ∀ η : B, η ∈ genericPoints B → dimAt[pA] (i.base η) = b + 1 := fun η hη =>
    (hd _ hV η hη).trans hb1
  obtain ⟨v, hpb⟩ := isPullback_zeroScheme_comp τ i
  let ι := Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subschemeι
  have hσ : (q.vcomp (V.W.inclusionOver D).left).vcomp t =
      HodgeAtoms.schemeStackMap (i ≫ τ) := by
    have h₁ : (q.vcomp (V.W.inclusionOver D).left).vcomp t =
        ((HodgeAtoms.schemeStackMap i).vcomp (p.vcomp (F.inclusionOver D).left)).vcomp t :=
      congrArg (fun G : StackInGroupoids.Hom (schemeStack B) D.X => G.vcomp t) hq
    have h₂ : ((HodgeAtoms.schemeStackMap i).vcomp (p.vcomp (F.inclusionOver D).left)).vcomp t =
        (HodgeAtoms.schemeStackMap i).vcomp ((p.vcomp (F.inclusionOver D).left).vcomp t) :=
      strongTrans_eq_of_pt fun T x => rfl
    rw [h₁, h₂, hτ]
    exact strongTrans_eq_of_pt fun T x => (Category.assoc _ i τ)
  have hnot : ∀ η : B, η ∈ genericPoints B → η ∉ Set.range ι.base := by
    rintro _ hη ⟨y, rfl⟩
    have hgen : i.base (ι.base y) ∈ genericPoints A :=
      mem_genericPoints_of_relativeDimension_le pA _ fun x _ =>
        (hdim x).trans (hgenB _ hη).ge
    refine notMem_range_zeroFibre_of_flat (ι ≫ i) τ v ?_ _ hgen ⟨y, rfl⟩
    exact (Category.assoc ι i τ).trans hpb.w
  have hdB : ∀ x : B, dimAt[i ≫ pA] x = dimAt[pA] (i.base x) := fun x =>
    Stacks.Chow.relativeDimension_comp_closedImmersion _ i pA x
  have hZ : IsLocallyNoetherian Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (ι ≫ i ≫ pA)
  have hdimI : ∀ y : Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme,
      dimAt[i ≫ pA] (ι.base y) ≤ b :=
    relativeDimension_subscheme_le (i ≫ pA) _ b (fun x => (hdB x).trans_le (hdim _)) hnot
  obtain ⟨hC₁, hC₂, hC₃⟩ := zeroFibre_fundamentalCycle_coefficient C V.W hC t z hz q (i ≫ pA)
    hqE hqS (i ≫ τ) hσ ι v hpb b hdimI R
  have hred : AlgebraicGeometry.IsReduced B := V.etaleAtlases_reduced B q hqE hqS
  have hiff : ∀ a : A, StackPoints.ofScheme (p.vcomp (F.inclusionOver D).left) a ∈
      Set.range (ClosedSubstack.pointsMap V.W) ↔ a ∈ Set.range i.base := by
    refine fun a => ⟨hmem a, ?_⟩
    rintro ⟨y, rfl⟩
    rw [← hpt y]
    exact ⟨StackPoints.ofScheme q y, ClosedSubstack.pointsMap_ofScheme D V.W B q y⟩
  refine ⟨fun hVC => ?_, B, i, hi, hred, hZ, hiff, hgenB, ?_⟩
  · obtain ⟨η, hη⟩ := hne
    refine hnot η hη (hC₁ η (range_pointsMap_subset_of_le' hVC ?_))
    exact ⟨StackPoints.ofScheme q η, ClosedSubstack.pointsMap_ofScheme D V.W B q η⟩
  · by_cases hex : ∃ y : Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme,
        i.base (ι.base y) = ζ
    · have hval : ∀ y : Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme,
          i.base (ι.base y) = ζ →
          (closedSubstackFundamentalCycle_existsUnique (C.toStackOver D) hC
            (V.W.inverseImage (C.inclusionOver D).left) b).exists.choose R =
          ((SchemeFundamentalCyclePreparation.genericComponentLengthCycle
            Zp[A, i, crd[τ, Spec (CommRingCat.of K)]].subscheme y : ℤ) : ℚ) := by
        intro y hy
        refine (hC₃ c y ((hdB _).trans (hy ▸ hζ)) hc ?_).2
        rw [hcζ, hpt, hy]
      obtain ⟨y₀, hy₀⟩ := hex
      refine ⟨_, hval y₀ hy₀, fun y hy => ?_, fun h => absurd hy₀ (h y₀)⟩
      exact Int.cast_injective (α := ℚ) ((hval y₀ hy₀).symm.trans (hval y hy))
    · refine ⟨0, ?_, fun y hy => absurd ⟨y, hy⟩ hex, fun _ => rfl⟩
      have hR : ¬ R.1.W ≤ V.W.inverseImage (C.inclusionOver D).left := by
        intro hR
        obtain ⟨c', x, -, hc', hcx⟩ := hC₂ hR
        have h₁ : ClosedSubstack.pointsMap C c ∈ Set.range (ClosedSubstack.pointsMap V.W) := by
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points C.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology C.toStack
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.X) :=
            dmFiniteTypeProperStacks.pointsTopology D.X
          have h₂ : c ∈ closure ({c'} : Set (StackPoints C.toStack)) := by
            rw [hc', ← hc]
            exact subset_closure rfl
          have h₃ : c' ⤳ c := specializes_iff_mem_closure.mpr h₂
          have h₄ := h₃.map (ClosedSubstack.pointsMap_embedding C).continuous
          refine h₄.mem_closed (ClosedSubstack.pointsMap_isClosed_range V.W) ?_
          rw [hcx]
          exact ⟨StackPoints.ofScheme q _, ClosedSubstack.pointsMap_ofScheme D V.W B q _⟩
        obtain ⟨y, hy⟩ := hmem ζ (hcζ ▸ h₁)
        obtain ⟨w, hw⟩ := hC₁ y (by rw [hpt, hy, ← hcζ]; exact ⟨c, rfl⟩)
        exact hex ⟨w, (congrArg i.base hw).trans hy⟩
      rw [((closedSubstackFundamentalCycle_existsUnique (C.toStackOver D) hC
        (V.W.inverseImage (C.inclusionOver D).left) b).exists.choose_spec R).2
          fun h => hR h.1, Int.cast_zero]

/-- Let `C'` be the zero fibre of a map `t'` from `D'` to the affine line and let `F` be a closed
substack of `D'` of pure dimension `b + 1` on which `t'` is flat. The supported Cartier intersection
of the fundamental class of `F` is the fundamental class of the scheme-theoretic inverse image of
`F` in the zero fibre. -/
theorem principalCartierChowIntersection_closedSubstack_of_flat {K : Type u} [Field K]
    {D' : StackOver (Spec (CommRingCat.of K))}
    (hD' : IsSeparatedDMFiniteType D') (C' : ClosedSubstack D'.X)
    (hC' : IsSeparatedDMFiniteType (C'.toStackOver D'))
    (t' : StackInGroupoids.Hom D'.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (.of K))))
    (hzero' : ∃ z : StackInGroupoids.Hom C'.toStack (schemeStack (Spec (.of K))),
      IsTwoCartesian z (C'.inclusionOver D').left
        (HodgeAtoms.schemeStackMap (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ => 0)) t')
    (b : ℤ) (hb : 0 ≤ b)
    (δ' : rationalChowGroup D'.X (b + 1) →ₗ[ℚ] rationalChowGroup C'.toStack b)
    (hδ' : ∀ V : IntegralSubstack.IntegralClosedSubstack D',
        V.dimension = WithBot.some (Int.toNat (b + 1) : ℕ∞) → 0 ≤ b + 1 →
          let cl := closedSubstackFundamentalChowClass D' hD' V.W (b + 1)
          (V.W ≤ C' → δ' cl = 0) ∧
          (¬ V.W ≤ C' →
            ∃ F : ClosedSubstack C'.toStack,
            ∃ g : StackInGroupoids.Hom F.toStack V.W.toStack,
              IsTwoCartesian g (F.inclusionOver (C'.toStackOver D')).left
                (V.W.inclusionOver D').left (C'.inclusionOver D').left ∧
              δ' cl = closedSubstackFundamentalChowClass (C'.toStackOver D') hC' F b))
    (F : ClosedSubstack D'.X)
    (hFdim : ∀ V : IntegralSubstack.IntegralClosedSubstack D', V.W ≤ F →
      (∀ Y : IntegralSubstack.IntegralClosedSubstack D', Y.W ≤ F → V.W ≤ Y.W → Y.W ≤ V.W) →
      V.dimension = WithBot.some (Int.toNat (b + 1) : ℕ∞))
    (hFflat : IsFlatMorphismDMStacks ((F.inclusionOver D').left.vcomp t')) :
    δ' (closedSubstackFundamentalChowClass D' hD' F (b + 1)) =
      closedSubstackFundamentalChowClass (C'.toStackOver D') hC'
        (F.inverseImage (C'.inclusionOver D').left) b := by
  classical
  obtain ⟨z, hz⟩ := hzero'
  obtain ⟨A, p, pA, hpA, hpE, hpS⟩ :=
    ClosedSubstack.exists_etaleAtlas_locallyOfFiniteType D' hD' F
  have hA : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian pA
  obtain ⟨τ, hτ₀, -⟩ := schemeStackHom_representation
    (p.vcomp ((F.inclusionOver D').left.vcomp t'))
  have hflat : Flat τ := flat_of_isFlatMorphismDMStacks _ hFflat p hpE hpS τ hτ₀
  have hτ : (p.vcomp (F.inclusionOver D').left).vcomp t' = HodgeAtoms.schemeStackMap τ :=
    Eq.trans (strongTrans_eq_of_pt fun T x => rfl) hτ₀
  have hb1 : (((b + 1).toNat : ℕ) : ℤ) = b + 1 := Int.toNat_of_nonneg (by omega)
  have hdim : ∀ a : A, dimAt[pA] a ≤ b + 1 := fun a =>
    (relativeDimension_le_of_components hD' F p pA hpE hpS (b + 1).toNat hFdim a).trans hb1.le
  let cF := (closedSubstackFundamentalCycle_existsUnique D' hD' F (b + 1)).exists.choose
  obtain ⟨hsupp, m, hm, hlen⟩ := exists_component_multiplicities hD' F p pA hpE hpS (b + 1)
    (by omega) hdim hFdim cF rfl
  have hmk := principalCartierChowIntersection_mk hD' C' hC' b δ' hδ' cF
  refine hmk.trans (congrArg (fun α => (rationalChowQuotientComparison (C'.toStackOver D') hC'
    b).exists.choose (Submodule.Quotient.mk α)) (Finsupp.ext fun R => ?_))
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  let g := crd[τ, Spec (CommRingCat.of K)]
  obtain ⟨v, hpb⟩ := isPullback_zeroScheme_comp τ (𝟙 A)
  rw [Category.id_comp] at hpb
  let ι := Zp[A, 𝟙 A, g].subschemeι
  have hnot : ∀ η : A, η ∈ genericPoints A → η ∉ Set.range ι.base := fun η hη =>
    notMem_range_zeroFibre_of_flat ι τ v hpb.w η hη
  have hdimI : ∀ y : Zp[A, 𝟙 A, g].subscheme, dimAt[pA] (ι.base y) ≤ b :=
    relativeDimension_subscheme_le pA _ b hdim hnot
  have hZ : IsLocallyNoetherian Zp[A, 𝟙 A, g].subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (ι ≫ pA)
  obtain ⟨hC₁, hC₂, hC₃⟩ := zeroFibre_fundamentalCycle_coefficient C' F hC' t' z hz p pA
    hpE hpS τ hτ ι v hpb b hdimI R
  by_cases hR : R.1.W ≤ F.inverseImage (C'.inclusionOver D').left
  · obtain ⟨c, ζ, hζ, hc, hcζ⟩ := hC₂ hR
    have hcomp := fun V : cF.support => component_coefficient C' F hC' t' z hz p pA hpE hpS τ hτ b
      hdim V.1.1 (hsupp V.1 V.2) V.1.2.1 R c hc (ι.base ζ) hζ hcζ
    choose hVC B i hi hred hZB hiff hgen n hn hn₁ hn₀ using hcomp
    have hsum := zeroScheme_length_eq_sum_components pA g b hdim
      (by exact isRegularSection_coord_of_flat τ)
      (fun η hη => notMem_range_zeroFibre_of_flat _ τ _ (cartier_coordinate_pullback τ).w η hη)
      B i (fun V η hη => notMem_range_zeroFibre_of_flat _ τ _
        (cartier_coordinate_pullback τ).w _ (mem_genericPoints_of_relativeDimension_le pA _
          fun y _ => (hdim y).trans (hgen V η hη).ge)) m
      (fun x hx => (hlen x hx).trans (Finset.sum_congr rfl fun V _ => by
        simp only [hiff V x])) ζ hζ n hn₁ hn₀
    rw [(hC₃ c ζ hζ hc hcζ).2, hsum, Int.cast_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [if_neg (hVC V), Finsupp.smul_apply, hn V, smul_eq_mul, hm V, Int.cast_mul]
  · have hz0 : ∀ W : ClosedSubstack D'.X, W ≤ F →
        (closedSubstackFundamentalCycle_existsUnique (C'.toStackOver D') hC'
          (W.inverseImage (C'.inclusionOver D').left) b).exists.choose R = 0 := fun W hW =>
      ((closedSubstackFundamentalCycle_existsUnique (C'.toStackOver D') hC'
        (W.inverseImage (C'.inclusionOver D').left) b).exists.choose_spec R).2
          fun h => hR (h.1.trans (inverseImage_le_inverseImage hW _))
    refine (Finset.sum_eq_zero fun V hV => ?_).trans (hz0 F le_rfl).symm
    split_ifs with h
    · rw [smul_zero, Finsupp.zero_apply]
    · rw [Finsupp.smul_apply, hz0 V.1.W (hsupp V hV), smul_zero]

end HodgeAtoms.Stack
