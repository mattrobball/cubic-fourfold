module

public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Scheme.Smooth.EtaleCoordinates
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.smooth_over_field_regular
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension

@[expose] public section

open CategoryTheory Topology TopologicalSpace AlgebraicGeometry

universe u

/-- An integral curve on a smooth projective surface over a field is an effective Cartier divisor. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_effective_cartier_over_field"]
theorem HodgeAtoms.integralCurve_isEffectiveCartier
    {k : Type u} [Field k]
    (V : Scheme.{u}) (fV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsIntegral V] [IsProjective fV] [SmoothOfRelativeDimension 2 fV]
    (C : Scheme.{u}) [AlgebraicGeometry.IsIntegral C]
    (i : C ⟶ V) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1) :
    i.ker.IsEffectiveCartierIdeal := by
  have hsm : Smooth fV := SmoothOfRelativeDimension.smooth 2 fV
  obtain ⟨hLN, hregular⟩ := smooth_over_field_regular k V fV
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace fV
  have : AlgebraicGeometry.IsNoetherian V := {}
  set ξ : V := i (genericPoint C) with hξ
  -- `V` has dimension two
  have hdimV : Order.krullDim V = 2 := by
    have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      fV (n := 2)
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim] at h
    exact_mod_cast h
  -- the generic point of the curve has codimension one
  have hcoh : Order.coheight ξ = 1 := by
    have hrange : Set.range i = closure {ξ} := by
      have h1 : closure (i '' {genericPoint C}) = i '' closure {genericPoint C} :=
        i.isClosedEmbedding.closure_image_eq _
      rw [genericPoint_spec C, Set.image_univ] at h1
      rw [← h1, Set.image_singleton]
    have hmem : ∀ c : C, i c ≤ ξ := by
      intro c
      rw [Scheme.le_iff_specializes, specializes_iff_mem_closure, ← hrange]
      exact Set.mem_range_self c
    let e : C ≃o Set.Iic ξ :=
      { toEquiv := Equiv.ofBijective (fun c => ⟨i c, hmem c⟩)
          ⟨fun a b h => i.isClosedEmbedding.injective (congrArg Subtype.val h), fun y => by
            have hy : (y : V) ∈ Set.range i := by
              rw [hrange, ← specializes_iff_mem_closure, ← Scheme.le_iff_specializes]
              exact y.2
            obtain ⟨c, hc⟩ := hy
            exact ⟨c, Subtype.ext hc⟩⟩
        map_rel_iff' := by
          intro a b
          change i a ≤ i b ↔ a ≤ b
          rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
          exact i.isClosedEmbedding.isInducing.specializes_iff }
    have hheight : Order.height ξ = 1 := by
      have h : (Order.height ξ : WithBot ℕ∞) = 1 := by
        rw [Order.height_eq_krullDim_Iic, ← Order.krullDim_eq_of_orderIso e,
          ← Scheme.topologicalKrullDim_eq_orderKrullDim, hC]
      exact_mod_cast h
    have hnotmax : ¬ IsMax ξ := by
      intro hmax
      have hη : ∀ y : V, y ≤ genericPoint V := by
        intro y
        rw [Scheme.le_iff_specializes, specializes_iff_mem_closure, genericPoint_spec V]
        trivial
      have hall : Set.Iic ξ = Set.univ := by
        ext y
        exact ⟨fun _ => trivial, fun _ => (hη y).trans (hmax (hη ξ))⟩
      have h2 : (Order.height ξ : WithBot ℕ∞) = 2 := by
        rw [Order.height_eq_krullDim_Iic, Order.krullDim_eq_of_orderIso
          ((Set.orderIsoOfEq _ _ hall).trans OrderIso.Set.univ), hdimV]
      rw [hheight] at h2
      have h3 : (1 : ℕ∞) = 2 := WithBot.coe_injective h2
      exact absurd h3 (by decide)
    have hsum : Order.height ξ + Order.coheight ξ ≤ 2 := by
      have h := Order.krullDim_eq_iSup_height_add_coheight_of_nonempty (α := V)
      rw [hdimV] at h
      have h' : (⨆ a : V, Order.height a + Order.coheight a) = 2 :=
        WithBot.coe_injective h.symm
      exact h' ▸ le_iSup (fun a : V => Order.height a + Order.coheight a) ξ
    have hle : Order.coheight ξ ≤ 1 := by
      rw [hheight] at hsum
      have h' : (1 : ℕ∞) + Order.coheight ξ ≤ 1 + 1 := by
        simpa [one_add_one_eq_two] using hsum
      exact (ENat.add_le_add_iff_left (by simp)).mp h'
    exact le_antisymm hle (Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr hnotmax))
  -- a section lies in the ideal exactly when it vanishes at the generic point of the curve
  have hmem : ∀ (U : V.affineOpens) (s : Γ(V, U)),
      s ∈ i.ker.ideal U ↔ ξ ∉ V.basicOpen s := by
    intro U s
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    have h1 : i ⁻¹ᵁ V.basicOpen s = C.basicOpen (i.app U s) := Scheme.preimage_basicOpen i s
    have h2 : ξ ∈ V.basicOpen s ↔ genericPoint C ∈ C.basicOpen (i.app U s) := by
      rw [← h1]
      rfl
    rw [h2, ← basicOpen_eq_bot_iff]
    constructor
    · intro h h'
      rw [h] at h'
      exact h'
    · intro h
      by_contra hne
      obtain ⟨y, hy⟩ := TopologicalSpace.Opens.ne_bot_iff_nonempty _ |>.mp hne
      exact h (((genericPoint_spec C).mem_open_set_iff (C.basicOpen _).isOpen).mpr
        ⟨y, trivial, hy⟩)
  have htop : ∀ U : V.affineOpens, ξ ∉ U.1 → i.ker.ideal U = ⊤ := by
    intro U hU
    rw [Ideal.eq_top_iff_one, hmem]
    exact fun h => hU (V.basicOpen_le _ h)
  have hprime : ∀ (U : V.affineOpens) (hU : ξ ∈ U.1),
      i.ker.ideal U = (U.2.primeIdealOf ⟨ξ, hU⟩).asIdeal := by
    intro U hU
    ext s
    rw [hmem, ← not_iff_not, not_not, mem_basicOpen_iff_notMem_primeIdealOf U.2 hU]
  -- the only associated prime of a quotient by a prime is that prime
  have hass : ∀ (A : Type u) [CommRing A] (J : Ideal A) [J.IsPrime] (p : Ideal A),
      p ∈ Submodule.associatedPrimes (⊥ : Submodule A (A ⧸ J)) → p = J := by
    intro A _ J hJ p hp
    obtain ⟨hpp, x, hx⟩ := hp
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∉ J := by
      intro ha
      apply hpp.ne_top
      rw [hx, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      simp
    have hcol : (⊥ : Submodule A (A ⧸ J)).colon {Ideal.Quotient.mk J a} = J := by
      ext r
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk J (r * a) = 0 ↔ r ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun h => (hJ.mem_or_mem h).resolve_right ha, fun h => J.mul_mem_right a h⟩
    rw [hx, hcol, hJ.radical]
  have hnoEmb : ∀ U : V.affineOpens, ∀ p ∈ Submodule.associatedPrimes
      (⊥ : Submodule (Γ(V, U)) (Γ(V, U) ⧸ i.ker.ideal U)),
      p ∈ (i.ker.ideal U).minimalPrimes := by
    intro U p hp
    by_cases hU : ξ ∈ U.1
    · have : (i.ker.ideal U).IsPrime := by
        rw [hprime U hU]
        infer_instance
      rw [Ideal.minimalPrimes_eq_subsingleton_self, hass _ _ p hp]
      rfl
    · exfalso
      have : Subsingleton (Γ(V, U) ⧸ i.ker.ideal U) :=
        Ideal.Quotient.subsingleton_iff.mpr (htop U hU)
      exact not_isAssociatedPrime_of_subsingleton hp
  have hcod : ∀ U : V.affineOpens, ∀ p ∈ (i.ker.ideal U).minimalPrimes, p.height = 1 := by
    intro U p hp
    by_cases hU : ξ ∈ U.1
    · rw [hprime U hU, Ideal.minimalPrimes_eq_subsingleton_self] at hp
      rw [Set.mem_singleton_iff.mp hp]
      have h0 := IsAffineOpen.primeIdealOf_height_eq_coheight U.2 ⟨ξ, hU⟩
      have h := coheight_eq_of_isOpenImmersion (x := (⟨ξ, hU⟩ : U.1.toScheme)) U.1.ι
      exact h0.trans (h.symm.trans hcoh)
    · rw [htop U hU, Ideal.minimalPrimes_top] at hp
      exact hp.elim
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨U, hxU, f, hf, hreg⟩ := HodgeAtoms.effective_cartier V hregular i.ker hnoEmb hcod x
      (i.range_subset_ker_support hx)
    exact ⟨U, hxU, f, isRegular_iff_mem_nonZeroDivisors.1 hreg, hf⟩
  · obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open hx
      i.isClosedEmbedding.isClosed_range.isOpen_compl
    refine ⟨⟨W, hW⟩, hxW, 1, one_mem _, ?_⟩
    rw [htop ⟨W, hW⟩ (fun h => hsub h ⟨_, rfl⟩), Ideal.span_singleton_one]
