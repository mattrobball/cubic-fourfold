module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation.ring_source_descent_finite_presentation.faithfully_flat_finite_presentation_approximation

@[expose] public section

/-- Finite presentation of the composite and of a faithfully flat finite-presentation map
descends to the intermediate algebra, assuming the first map is of finite type. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation.ring_hom_finite_presentation_cancellation_faithfully_flat.finite_presentation_relation_kernel_faithfully_flat.finite_relation_kernel_descent"]
theorem finite_relation_kernel_descent
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T]
    (hf : (algebraMap R S).FiniteType)
    (hflat : (algebraMap S T).FaithfullyFlat)
    (hfp_g : (algebraMap S T).FinitePresentation)
    (hfp_comp : ((algebraMap S T).comp (algebraMap R S)).FinitePresentation) :
    Algebra.FinitePresentation R S := by
  -- Approximate `S → T` by a faithfully flat finitely presented `A₀ → B₀` with `A₀` finitely
  -- presented over `R` (Stacks 034Y), then descend finite presentation along `A₀ → B₀`.
  -- Lift R, S, T to a common universe to work in `CommRingCat`.
  open CategoryTheory in
  let R' := ULift.{max u_2 u_3} R
  let S' := ULift.{max u_1 u_3} S
  let T' := ULift.{max u_1 u_2} T
  let eR : R' ≃+* R := ULift.ringEquiv
  let eS : S' ≃+* S := ULift.ringEquiv
  let eT : T' ≃+* T := ULift.ringEquiv
  let fHom : R' →+* S' := (eS.symm.toRingHom.comp (algebraMap R S)).comp eR.toRingHom
  let gHom : S' →+* T' := (eT.symm.toRingHom.comp (algebraMap S T)).comp eS.toRingHom
  let f : CommRingCat.of R' ⟶ CommRingCat.of S' := CommRingCat.ofHom fHom
  let g : CommRingCat.of S' ⟶ CommRingCat.of T' := CommRingCat.ofHom gHom
  have hg_flat : g.hom.FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective] at hflat ⊢
    refine ⟨?_, ?_⟩
    · exact (RingHom.Flat.of_bijective eS.bijective).comp
        (hflat.1.comp (RingHom.Flat.of_bijective eT.symm.bijective))
    · have hS : Function.Surjective (PrimeSpectrum.comap eS.toRingHom) :=
        (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
          (RingHom.FaithfullyFlat.of_bijective eS.bijective)).2
      have hT : Function.Surjective (PrimeSpectrum.comap eT.symm.toRingHom) :=
        (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
          (RingHom.FaithfullyFlat.of_bijective eT.symm.bijective)).2
      change Function.Surjective
        (PrimeSpectrum.comap ((eT.symm.toRingHom.comp (algebraMap S T)).comp eS.toRingHom))
      rw [PrimeSpectrum.comap_comp, PrimeSpectrum.comap_comp]
      exact hS.comp (hflat.2.comp hT)
  have hg_fp : g.hom.FinitePresentation :=
    ((RingHom.FinitePresentation.of_bijective eT.symm.bijective).comp hfp_g).comp
      (RingHom.FinitePresentation.of_bijective eS.bijective)
  have hgf_fp : (g.hom.comp f.hom).FinitePresentation := by
    have hcomp : g.hom.comp f.hom =
        (eT.symm.toRingHom.comp ((algebraMap S T).comp (algebraMap R S))).comp eR.toRingHom := by
      ext x
      simp [f, g, fHom, gHom]
    rw [hcomp]
    exact ((RingHom.FinitePresentation.of_bijective eT.symm.bijective).comp hfp_comp).comp
      (RingHom.FinitePresentation.of_bijective eR.bijective)
  obtain ⟨A₀, B₀, f₀, i, j, k, hf₀i, hjk, hf₀_fp, hj_flat, hj_fp, e, _he⟩ :=
    faithfully_flat_finite_presentation_approximation
      (CommRingCat.of R') (CommRingCat.of S') (CommRingCat.of T') f g hg_flat hg_fp
  have hcomp_eq : k.hom.comp (j.hom.comp f₀.hom) = g.hom.comp f.hom := by
    have h1 : (CategoryTheory.CategoryStruct.comp j k).hom =
        (CategoryTheory.CategoryStruct.comp i g).hom :=
      congrArg CommRingCat.Hom.hom hjk
    have h2 : (CategoryTheory.CategoryStruct.comp f₀ i).hom = f.hom :=
      congrArg CommRingCat.Hom.hom hf₀i
    calc
      k.hom.comp (j.hom.comp f₀.hom) = (k.hom.comp j.hom).comp f₀.hom := by rfl
      _ = (g.hom.comp i.hom).comp f₀.hom := by
        rw [← CommRingCat.hom_comp, h1, CommRingCat.hom_comp]
      _ = g.hom.comp (i.hom.comp f₀.hom) := by rfl
      _ = g.hom.comp f.hom := by rw [← CommRingCat.hom_comp, h2]
  have hjf₀_ft : (j.hom.comp f₀.hom).FiniteType :=
    RingHom.FiniteType.of_finitePresentation (hj_fp.comp hf₀_fp)
  have hk_fp : k.hom.FinitePresentation :=
    RingHom.FinitePresentation.of_comp_finiteType (j.hom.comp f₀.hom)
      (by rw [hcomp_eq]; exact hgf_fp) hjf₀_ft
  let : Algebra A₀ B₀ := j.hom.toAlgebra
  let : Algebra A₀ S' := i.hom.toAlgebra
  let : Algebra B₀ T' := k.hom.toAlgebra
  have : Module.FaithfullyFlat A₀ B₀ := hj_flat
  have : Algebra.FinitePresentation B₀ T' := RingHom.finitePresentation_algebraMap.mp hk_fp
  have : Algebra.FinitePresentation B₀ (TensorProduct A₀ B₀ S') :=
    Algebra.FinitePresentation.equiv e.symm
  have : Algebra.FinitePresentation A₀ S' :=
    Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat B₀
  have hi_fp : i.hom.FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  have hf_fp : f.hom.FinitePresentation := by
    have h2 : (CategoryTheory.CategoryStruct.comp f₀ i).hom = f.hom :=
      congrArg CommRingCat.Hom.hom hf₀i
    rw [← h2, CommRingCat.hom_comp]
    exact hi_fp.comp hf₀_fp
  have halg_fp : (algebraMap R S).FinitePresentation := by
    have hEq : algebraMap R S = (eS.toRingHom.comp f.hom).comp eR.symm.toRingHom := by
      ext x
      simp [f, fHom]
    rw [hEq]
    exact ((RingHom.FinitePresentation.of_bijective eS.bijective).comp hf_fp).comp
      (RingHom.FinitePresentation.of_bijective eR.symm.bijective)
  exact RingHom.finitePresentation_algebraMap.mp halg_fp

/-- The relation ideal of every finite-variable polynomial presentation of the source is
finitely generated when finite presentation descends across the faithfully flat map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation.ring_hom_finite_presentation_cancellation_faithfully_flat.finite_presentation_relation_kernel_faithfully_flat"]
theorem finite_presentation_relation_kernel_faithfully_flat
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T]
    (hf : (algebraMap R S).FiniteType)
    (hflat : (algebraMap S T).FaithfullyFlat)
    (hfp_g : (algebraMap S T).FinitePresentation)
    (hfp_comp : ((algebraMap S T).comp (algebraMap R S)).FinitePresentation)
    {n : ℕ} (q : MvPolynomial (Fin n) R →ₐ[R] S)
    (hq : Function.Surjective q) :
    (RingHom.ker q.toRingHom).FG := by
  have hfp : Algebra.FinitePresentation R S :=
    finite_relation_kernel_descent hf hflat hfp_g hfp_comp
  exact @Algebra.FinitePresentation.ker_fg_of_mvPolynomial R S _ _ _ n q hq hfp
