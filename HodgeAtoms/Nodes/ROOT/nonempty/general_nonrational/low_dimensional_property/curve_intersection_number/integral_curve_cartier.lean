module

public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.smooth_over_field_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier.curve_codimension_one
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public section

open CategoryTheory Topology TopologicalSpace AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier"]
theorem HodgeAtoms.integral_curve_cartier
    (S : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral S.left] [IsProjective S.hom]
    [SmoothOfRelativeDimension 2 S.hom]
    (C : Scheme) [AlgebraicGeometry.IsIntegral C] (i : C ⟶ S.left) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1) :
    i.ker.IsEffectiveCartierIdeal := by
  classical
  have hsmooth : Smooth S.hom := SmoothOfRelativeDimension.smooth (n := 2) (f := S.hom)
  have hregular := @smooth_over_field_regular ℂ inferInstance S.left S.hom hsmooth
  have hloc : IsLocallyNoetherian S.left := hregular.1
  have hcompact : CompactSpace S.left :=
    QuasiCompact.compactSpace_of_compactSpace S.hom
  have hNoeth : AlgebraicGeometry.IsNoetherian S.left :=
    (AlgebraicGeometry.isNoetherian_iff S.left).2 ⟨hloc, hcompact⟩
  have hcodim := HodgeAtoms.curve_codimension_one S C i hC
  let I : S.left.IdealSheafData := i.ker
  have htop_of_empty (U : S.left.affineOpens) (hV : IsEmpty (i ⁻¹ᵁ U.1)) :
      I.ideal U = ⊤ := by
    have hVbot : i ⁻¹ᵁ U.1 = ⊥ := by
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false]
      exact ⟨fun hx => hV.false ⟨x, hx⟩, False.elim⟩
    have hsub : Subsingleton Γ(C, i ⁻¹ᵁ U.1) := by
      rw [hVbot]
      exact CommRingCat.subsingleton_of_isTerminal
        (C.sheaf.isTerminalOfEqEmpty rfl)
    change i.ker.ideal U = ⊤
    rw [i.ker_apply]
    apply (Ideal.eq_top_iff_one _).mpr
    rw [RingHom.mem_ker]
    exact Subsingleton.elim _ _
  have hideal_cases (U : S.left.affineOpens) :
      I.ideal U = ⊤ ∨ (I.ideal U).IsPrime := by
    by_cases hV : Nonempty (i ⁻¹ᵁ U.1)
    · have hdom : IsDomain Γ(C, i ⁻¹ᵁ U.1) :=
        @IsIntegral.component_integral C inferInstance (i ⁻¹ᵁ U.1) hV
      right
      change (i.ker.ideal U).IsPrime
      rw [i.ker_apply]
      exact RingHom.ker_isPrime (i.app U.1).hom
    · have hempty : IsEmpty (i ⁻¹ᵁ U.1) := ⟨fun x => hV ⟨x⟩⟩
      exact Or.inl (htop_of_empty U hempty)
  have hnoEmbedded : ∀ U : S.left.affineOpens,
      ∀ p ∈ Submodule.associatedPrimes
        (⊥ : Submodule (Γ(S.left, U)) (Γ(S.left, U) ⧸ I.ideal U)),
        p ∈ (I.ideal U).minimalPrimes := by
    intro U p hp
    rcases hideal_cases U with htop | hprime
    · change p ∈ associatedPrimes (Γ(S.left, U))
        (Γ(S.left, U) ⧸ I.ideal U) at hp
      have hsub : Subsingleton (Γ(S.left, U) ⧸ I.ideal U) := by
        rw [htop]
        infer_instance
      have hempty := @associatedPrimes.eq_empty_of_subsingleton
        (Γ(S.left, U)) inferInstance (Γ(S.left, U) ⧸ I.ideal U)
        inferInstance inferInstance hsub
      rw [hempty] at hp
      simp at hp
    · have hRnoeth : IsNoetherianRing Γ(S.left, U) :=
        hNoeth.toIsLocallyNoetherian.component_noetherian U
      have hassoc : Submodule.associatedPrimes
          (⊥ : Submodule (Γ(S.left, U)) (Γ(S.left, U) ⧸ I.ideal U)) =
          {I.ideal U} := by
        change associatedPrimes (Γ(S.left, U)) (Γ(S.left, U) ⧸ I.ideal U) =
          {I.ideal U}
        rw [@associatedPrimes.eq_singleton_of_isPrimary _ inferInstance
          (I.ideal U) hRnoeth (Ideal.IsPrime.isPrimary hprime)]
        rw [Ideal.radical_eq_iff.mpr hprime.isRadical]
      rw [hassoc] at hp
      have hpEq : p = I.ideal U := Set.mem_singleton_iff.mp hp
      subst p
      rw [@Ideal.minimalPrimes_eq_subsingleton_self _ inferInstance (I.ideal U) hprime]
      simp
  have hker_generic (U : S.left.affineOpens) (hξU : i (genericPoint C) ∈ U.1) :
    I.ideal U = (U.2.primeIdealOf ⟨i (genericPoint C), hξU⟩).asIdeal := by
    let V : C.Opens := i ⁻¹ᵁ U.1
    have hξV : genericPoint C ∈ V := by
      change i (genericPoint C) ∈ U.1
      exact hξU
    have hV : Nonempty V := ⟨⟨genericPoint C, hξV⟩⟩
    have hVaff : IsAffineOpen V := IsAffineHom.isAffine_preimage U.1 U.2
    have hdom : IsDomain Γ(C, V) :=
      @IsIntegral.component_integral C inferInstance V hV
    have hsourcePoint : hVaff.primeIdealOf ⟨genericPoint C, hξV⟩ =
        genericPoint (Spec Γ(C, V)) :=
      @IsAffineOpen.primeIdealOf_genericPoint C inferInstance V hVaff hV
    have hsourceBot : (hVaff.primeIdealOf ⟨genericPoint C, hξV⟩).asIdeal = ⊥ := by
      have hsourcePointBot : hVaff.primeIdealOf ⟨genericPoint C, hξV⟩ = ⊥ := by
        rw [@genericPoint_eq_bot_of_affine (Γ(C, V)) hdom] at hsourcePoint
        exact hsourcePoint
      exact congrArg PrimeSpectrum.asIdeal hsourcePointBot
    have hmap := IsAffineOpen.comap_primeIdealOf_appLE (f := i) U.1 U.2
      V hVaff le_rfl hξV
    change i.ker.ideal U = (U.2.primeIdealOf ⟨i (genericPoint C), hξU⟩).asIdeal
    rw [i.ker_apply]
    calc
      RingHom.ker (i.app U.1).hom =
          Ideal.comap (i.appLE U.1 V le_rfl).hom (⊥ : Ideal Γ(C, V)) := by
        rw [← Scheme.Hom.appLE_eq_app, RingHom.ker_eq_comap_bot]
      _ = (U.2.primeIdealOf ⟨i (genericPoint C), hξU⟩).asIdeal := by
        rw [← hsourceBot, ← PrimeSpectrum.comap_asIdeal, hmap]
  have hcodim_affine : ∀ U : S.left.affineOpens,
      ∀ p ∈ (I.ideal U).minimalPrimes, p.height = 1 := by
    intro U p hp
    rcases hideal_cases U with htop | hprime
    · rw [htop, Ideal.minimalPrimes_top] at hp
      simp at hp
    · have hmin : (I.ideal U).minimalPrimes = {I.ideal U} :=
        @Ideal.minimalPrimes_eq_subsingleton_self _ inferInstance (I.ideal U) hprime
      rw [hmin] at hp
      have hpEq : p = I.ideal U := Set.mem_singleton_iff.mp hp
      subst p
      have hV : Nonempty (i ⁻¹ᵁ U.1) := by
        by_contra hV
        exact hprime.ne_top (htop_of_empty U ⟨fun x => hV ⟨x⟩⟩)
      have hξV : genericPoint C ∈ i ⁻¹ᵁ U.1 := by
        exact ((genericPoint_spec C).mem_open_set_iff
          (i ⁻¹ᵁ U.1).2).mpr (by simpa using hV)
      have hξU : i (genericPoint C) ∈ U.1 := by
        change i (genericPoint C) ∈ U.1 at hξV
        exact hξV
      let xU : U.1.toScheme := ⟨i (genericPoint C), hξU⟩
      have hcoheight : Order.coheight (U.1.ι xU) = Order.coheight xU :=
        coheight_eq_of_isOpenImmersion (f := U.1.ι) (x := xU)
      have hheight :
          (U.2.primeIdealOf xU).asIdeal.height = 1 := by
        calc
          _ = Order.coheight xU := U.2.primeIdealOf_height_eq_coheight xU
          _ = Order.coheight (i (genericPoint C)) := by
            rw [← hcoheight]
            rfl
          _ = 1 := hcodim.1
      rw [hker_generic U hξU]
      exact hheight
  have hcartier := @HodgeAtoms.effective_cartier S.left hNoeth hregular.2 I
    hnoEmbedded hcodim_affine
  intro x
  by_cases hx : x ∈ I.supportSet
  · obtain ⟨U, hxU, f, hgen, hf⟩ := hcartier x hx
    refine ⟨U, hxU, f, isRegular_iff_mem_nonZeroDivisors.mp hf, ?_⟩
    change i.ker.ideal U = Ideal.span ({f} : Set (Γ(S.left, U))) at hgen
    rw [i.ker_apply] at hgen ⊢
    exact hgen
  · have hxrange : x ∉ Set.range i := by
      intro hr
      apply hx
      have hsupp : x ∈ i.ker.support := by
        change x ∈ (i.ker.support : Set S.left)
        rw [i.support_ker]
        exact subset_closure hr
      exact (Scheme.IdealSheafData.mem_supportSet_iff_mem_support).2 hsupp
    let O : S.left.Opens :=
      ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hxO : x ∈ O := hxrange
    obtain ⟨W, hWaff, hxW, hWsubset⟩ := exists_isAffineOpen_mem_and_subset hxO
    let U : S.left.affineOpens := ⟨W, hWaff⟩
    have hempty : IsEmpty (i ⁻¹ᵁ U.1) := by
      refine ⟨fun y => ?_⟩
      have hyW : i y.1 ∈ W := y.2
      have hyO : i y.1 ∈ O := hWsubset hyW
      have hnot : i y.1 ∉ Set.range i := by
        change i y.1 ∈ (Set.range i)ᶜ at hyO
        exact hyO
      exact hnot ⟨y.1, rfl⟩
    have htop := htop_of_empty U hempty
    refine ⟨U, hxW, 1, by simp, ?_⟩
    change i.ker.ideal U = ⊤ at htop
    rw [i.ker_apply] at htop ⊢
    rw [htop]
    simp
