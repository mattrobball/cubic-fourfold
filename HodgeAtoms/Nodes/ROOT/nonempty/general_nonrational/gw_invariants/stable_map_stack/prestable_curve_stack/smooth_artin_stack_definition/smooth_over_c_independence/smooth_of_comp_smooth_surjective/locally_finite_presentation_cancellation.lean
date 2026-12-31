module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation.ring_hom_finite_presentation_cancellation_faithfully_flat.finite_type_cancellation_faithfully_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation.ring_hom_finite_presentation_cancellation_faithfully_flat.finite_presentation_relation_kernel_faithfully_flat

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation.ring_hom_finite_presentation_cancellation_faithfully_flat"]
theorem ring_hom_finite_presentation_cancellation_faithfully_flat
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T)
    (hflat : RingHom.FaithfullyFlat g)
    (hglfp : RingHom.FinitePresentation g)
    (hcomp : RingHom.FinitePresentation (g.comp f)) :
    RingHom.FinitePresentation f := by
  have hft : f.FiniteType :=
    finite_type_cancellation_faithfully_flat f g hflat hglfp hcomp
  let := f.toAlgebra
  let := g.toAlgebra
  have hft' : Algebra.FiniteType R S := hft
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft'
  exact ⟨n, q, hq, finite_presentation_relation_kernel_faithfully_flat hft hflat hglfp hcomp q hq⟩

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.locally_finite_presentation_cancellation"]
theorem locally_finite_presentation_cancellation
    {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V)
    (hflat : Flat e) (hsurj : Surjective e)
    (helfp : LocallyOfFinitePresentation e)
    (hcomp_lfp : LocallyOfFinitePresentation (e ≫ f)) :
    LocallyOfFinitePresentation f := by
  wlog hV : IsAffine V generalizing W U V
  · refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation.{u}) _
      (iSup_affineOpens_eq_top V)).mpr ?_
    intro Vo
    have H := IsZariskiLocalAtTarget.restrict hcomp_lfp Vo.val
    rw [morphismRestrict_comp] at H
    exact this (e ∣_ (f ⁻¹ᵁ Vo.val)) (f ∣_ Vo.val)
      (IsZariskiLocalAtTarget.restrict hflat _) (IsZariskiLocalAtTarget.restrict hsurj _)
      (IsZariskiLocalAtTarget.restrict helfp _) H inferInstance
  wlog hU : IsAffine U generalizing W U
  · refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation.{u}) _
      (iSup_affineOpens_eq_top U)).mpr ?_
    intro Uo
    have H : LocallyOfFinitePresentation ((e ⁻¹ᵁ Uo.val).ι ≫ e ≫ f) := inferInstance
    rw [← morphismRestrict_ι_assoc] at H
    exact this (e ∣_ Uo.val) (Uo.val.ι ≫ f)
      (IsZariskiLocalAtTarget.restrict hflat _) (IsZariskiLocalAtTarget.restrict hsurj _)
      (IsZariskiLocalAtTarget.restrict helfp _) H inferInstance
  -- Affine case: shrink `W` to an affine scheme still mapping onto `U`.
  have : UniversallyOpen e := UniversallyOpen.of_flat e
  obtain ⟨Wo : W.Opens, hWo, himg⟩ := e.isOpenMap.exists_opens_image_eq_of_prespectralSpace e.continuous
    (U := Set.univ) (fun x _ ↦ hsurj.surj x) isOpen_univ isCompact_univ
  have : CompactSpace Wo := isCompact_iff_compactSpace.mp hWo
  obtain ⟨Y, p, hpsurj, hpiso, hY⟩ :=
    Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource @IsLocalIso (Wo : Scheme.{u})
  have : MorphismProperty.ContainsIdentities @LocallyOfFinitePresentation.{u} :=
    ⟨fun _ ↦ inferInstance⟩
  have hpflat : Flat p := IsLocalIso.le_of_isZariskiLocalAtSource @Flat _ _ p hpiso
  have hplfp : LocallyOfFinitePresentation p :=
    IsLocalIso.le_of_isZariskiLocalAtSource @LocallyOfFinitePresentation _ _ p hpiso
  have hιsurj : Surjective (Wo.ι ≫ e) := ⟨fun x ↦ by
    obtain ⟨w, hw, rfl⟩ := himg.symm ▸ Set.mem_univ x
    exact ⟨⟨w, hw⟩, by simp⟩⟩
  let h : Y ⟶ U := p ≫ Wo.ι ≫ e
  have hhflat : Flat h := inferInstance
  have hhsurj : Surjective h := inferInstance
  have hhlfp : LocallyOfFinitePresentation h := inferInstance
  have hhf : LocallyOfFinitePresentation (h ≫ f) := by
    simp only [h, Category.assoc]; infer_instance
  have hFF : h.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine h).mp ⟨hhflat, hhsurj⟩
  have hfp_h : h.appTop.hom.FinitePresentation :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp hhlfp
  have hfp_hf : (h.appTop.hom.comp f.appTop.hom).FinitePresentation := by
    have := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp hhf
    simpa [Scheme.Hom.comp_appTop] using this
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mpr
    (ring_hom_finite_presentation_cancellation_faithfully_flat _ _ hFF hfp_h hfp_hf)
