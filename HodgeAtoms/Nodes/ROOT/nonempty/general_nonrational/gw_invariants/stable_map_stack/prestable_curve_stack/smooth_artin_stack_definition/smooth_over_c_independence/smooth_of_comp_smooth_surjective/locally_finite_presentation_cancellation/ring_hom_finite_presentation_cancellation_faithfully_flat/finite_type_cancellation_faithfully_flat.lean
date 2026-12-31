module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Finiteness.Descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation.ring_source_descent_finite_presentation.faithfully_flat_finite_presentation_approximation

public section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Faithfully flat finite-presentation cancellation for a composite of ring maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation.ring_hom_finite_presentation_cancellation_faithfully_flat.finite_type_cancellation_faithfully_flat"]
theorem finite_type_cancellation_faithfully_flat
    (f : R →+* S) (g : S →+* T)
    (h_g_faithfully_flat : g.FaithfullyFlat)
    (h_g_finite_presentation : g.FinitePresentation)
    (h_comp_finite_presentation : (g.comp f).FinitePresentation) :
    f.FiniteType := by
  let R' := R × (S → T → PUnit.{1})
  let S' := S × (R → T → PUnit.{1})
  let T' := T × (R → S → PUnit.{1})
  let eR : R ≃+* R' :=
    { toFun := fun r => (r, 0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      map_mul' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _) }
  let eS : S ≃+* S' :=
    { toFun := fun s => (s, 0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      map_mul' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _) }
  let eT : T ≃+* T' :=
    { toFun := fun t => (t, 0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      map_mul' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _) }
  let f' : R' →+* S' := eS.toRingHom.comp (f.comp eR.symm.toRingHom)
  let g' : S' →+* T' := eT.toRingHom.comp (g.comp eS.symm.toRingHom)
  have hg'_ff : g'.FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    refine ⟨((RingHom.Flat.of_bijective (f := eS.symm.toRingHom) eS.symm.bijective).comp
      h_g_faithfully_flat.flat).comp
      (RingHom.Flat.of_bijective (f := eT.toRingHom) eT.bijective), ?_⟩
    have h1 : Function.Surjective (PrimeSpectrum.comap eS.symm.toRingHom) :=
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
        (RingHom.FaithfullyFlat.of_bijective (f := eS.symm.toRingHom) eS.symm.bijective)).2
    have h2 : Function.Surjective (PrimeSpectrum.comap g) :=
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h_g_faithfully_flat).2
    have h3 : Function.Surjective (PrimeSpectrum.comap eT.toRingHom) :=
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
        (RingHom.FaithfullyFlat.of_bijective (f := eT.toRingHom) eT.bijective)).2
    simpa [g', PrimeSpectrum.comap_comp] using (h1.comp h2).comp h3
  have hg'_fp : g'.FinitePresentation :=
    (RingHom.FinitePresentation.of_bijective eT.bijective).comp
      (h_g_finite_presentation.comp (RingHom.FinitePresentation.of_bijective eS.symm.bijective))
  have hcomp'_ft : (g'.comp f').FiniteType := by
    have hcomp_eq : g'.comp f' = eT.toRingHom.comp ((g.comp f).comp eR.symm.toRingHom) := by
      ext r
      simp [f', g']
    rw [hcomp_eq]
    exact (RingHom.FiniteType.of_surjective _ eT.surjective).comp
      ((RingHom.FiniteType.of_finitePresentation h_comp_finite_presentation).comp
        (RingHom.FiniteType.of_surjective _ eR.symm.surjective))
  obtain ⟨A₀, B₀, f₀, i, j, k, hfi, hjk, hf₀_fp, hj_ff, hj_fp, e, he⟩ :=
    faithfully_flat_finite_presentation_approximation
      (CommRingCat.of R') (CommRingCat.of S') (CommRingCat.of T')
      (CommRingCat.ofHom f') (CommRingCat.ofHom g') hg'_ff hg'_fp
  let _ : Algebra A₀ B₀ := j.hom.toAlgebra
  let _ : Algebra A₀ S' := i.hom.toAlgebra
  let _ : Algebra B₀ T' := k.hom.toAlgebra
  have hk_ft : k.hom.FiniteType := by
    have hcomp_eq : k.hom.comp (j.hom.comp f₀.hom) = g'.comp f' := by
      have h2 : i.hom.comp f₀.hom = f' := congrArg CommRingCat.Hom.hom hfi
      have h3 : k.hom.comp j.hom = g'.comp i.hom := congrArg CommRingCat.Hom.hom hjk
      rw [← RingHom.comp_assoc, h3, RingHom.comp_assoc, h2]
    rw [← hcomp_eq] at hcomp'_ft
    exact RingHom.FiniteType.of_comp_finiteType hcomp'_ft
  have hT'_ft : Algebra.FiniteType B₀ T' := by
    rwa [← RingHom.finiteType_algebraMap]
  have hBS_ft : Algebra.FiniteType B₀ (TensorProduct A₀ B₀ S') :=
    Algebra.FiniteType.equiv hT'_ft e.symm
  have hj_ff' : Module.FaithfullyFlat A₀ B₀ := by
    rwa [← RingHom.faithfullyFlat_algebraMap_iff]
  have hi_ft_alg : Algebra.FiniteType A₀ S' :=
    Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat B₀
  have hi_ft : i.hom.FiniteType := hi_ft_alg
  have hf₀_ft : f₀.hom.FiniteType := RingHom.FiniteType.of_finitePresentation hf₀_fp
  have hf'_ft : f'.FiniteType := by
    have h2 : i.hom.comp f₀.hom = f' := congrArg CommRingCat.Hom.hom hfi
    rw [← h2]
    exact hi_ft.comp hf₀_ft
  have hf_eq : f = eS.symm.toRingHom.comp (f'.comp eR.toRingHom) := by
    ext r
    simp [f']
  rw [hf_eq]
  exact (RingHom.FiniteType.of_surjective _ eS.symm.surjective).comp
    (hf'_ft.comp (RingHom.FiniteType.of_surjective _ eR.surjective))
