module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import Hironaka.Algebra.SymmetricAlgebra.Away

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective.structure_sheaf_projective_bundle_is_iso.structure_sheaf_projective_bundle_projection_is_iso.affine_free_rank_one_projection_is_iso"]
theorem affine_free_rank_one_projection_is_iso (R : Type u) [CommRing R] :
    IsIso (affineProjectiveBundle.π R R) := by
  let A := SymmetricAlgebra.grading R R
  let e := SymmetricAlgebra.ι R R (1 : R)
  let ψ : R →+* R := RingHom.id R
  let g : R →+ R := AddMonoidHom.id R
  have hg : ∀ r x : R, g (r • x) = ψ r * g x := by
    intro r x
    simp [g, ψ, smul_eq_mul]
  have h₀ : g 1 = 1 := by simp [g]
  let back : HomogeneousLocalization.Away (SymmetricAlgebra.grading R R) e →+* R :=
    SymmetricAlgebra.awayLift e 1 rfl ψ g hg h₀
  have hback (r : R) : back (SymmetricAlgebra.toAway e r) = r :=
    SymmetricAlgebra.awayLift_toAway e 1 rfl ψ g hg h₀ r
  have hfrac (x : R) :
      SymmetricAlgebra.dehom e 1 rfl (SymmetricAlgebra.ι R R x) =
        SymmetricAlgebra.toAway e x := by
    apply HomogeneousLocalization.val_injective
    rw [SymmetricAlgebra.dehom_ι, SymmetricAlgebra.val_frac,
      SymmetricAlgebra.val_toAway, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    have hx : SymmetricAlgebra.ι R R x =
        algebraMap R (SymmetricAlgebra R R) x * e := by
      calc
        SymmetricAlgebra.ι R R x = SymmetricAlgebra.ι R R (x • (1 : R)) := by simp
        _ = x • SymmetricAlgebra.ι R R (1 : R) := map_smul _ _ _
        _ = algebraMap R (SymmetricAlgebra R R) x * e := Algebra.smul_def _ _
    exact ⟨1, by simp [hx, mul_comm]⟩
  have htoaway : Function.Bijective (SymmetricAlgebra.toAway e) := by
    constructor
    · intro r s hrs
      have := congrArg back hrs
      simpa only [hback] using this
    · intro y
      have heq : (SymmetricAlgebra.toAway e).comp back = RingHom.id _ := by
        apply SymmetricAlgebra.away_ringHom_ext e 1 rfl
        · intro r
          simp [RingHom.comp_apply, hback]
        · intro x
          rw [RingHom.comp_apply, SymmetricAlgebra.awayLift_frac, hfrac]
          simp [g]
      exact ⟨back y, RingHom.congr_fun heq y⟩
  let f := HomogeneousLocalization.fromZeroRingHom A (Submonoid.powers e)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨r, rfl⟩ := (SymmetricAlgebra.gradingZeroEquiv R R).surjective a
      obtain ⟨s, rfl⟩ := (SymmetricAlgebra.gradingZeroEquiv R R).surjective b
      change SymmetricAlgebra.toAway e r = SymmetricAlgebra.toAway e s at hab
      exact congrArg (SymmetricAlgebra.gradingZeroEquiv R R) (htoaway.1 hab)
    · intro y
      obtain ⟨r, hr⟩ := htoaway.2 y
      refine ⟨algebraMap R (SymmetricAlgebra.grading R R 0) r, ?_⟩
      change SymmetricAlgebra.toAway e r = _
      exact hr
  let fe : SymmetricAlgebra.grading R R 0 ≃+*
      HomogeneousLocalization.Away (SymmetricAlgebra.grading R R) e :=
    RingEquiv.ofBijective f hf
  have he : e ∈ SymmetricAlgebra.grading R R 1 :=
    SymmetricAlgebra.ι_mem_grading_one 1
  have hirr : (HomogeneousIdeal.irrelevant A).toIdeal ≤
      Ideal.span (Set.range fun _ : Unit => e) := by
    apply (SymmetricAlgebra.irrelevant_le_span_ι).trans
    apply Ideal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have hx : SymmetricAlgebra.ι R R x =
        algebraMap R (SymmetricAlgebra R R) x * e := by
      calc
        SymmetricAlgebra.ι R R x = SymmetricAlgebra.ι R R (x • (1 : R)) := by simp
        _ = x • SymmetricAlgebra.ι R R (1 : R) := map_smul _ _ _
        _ = algebraMap R (SymmetricAlgebra R R) x * e := Algebra.smul_def _ _
    rw [hx]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(), rfl⟩)
  have htop : Proj.basicOpen A e = ⊤ := by
    have h := Proj.iSup_basicOpen_eq_top A (fun _ : Unit => e) hirr
    simpa only [iSup_unique] using h
  have hopen : IsIso (Proj.basicOpen A e).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by rw [Scheme.Opens.opensRange_ι, htop])
  have haway : IsIso (Proj.awayι A e he one_pos) := by
    dsimp [Proj.awayι]
    exact IsIso.comp_isIso' (by infer_instance) hopen
  have hcomp : IsIso (Proj.awayι A e he one_pos ≫ Proj.toSpecZero A) := by
    rw [Proj.awayι_toSpecZero]
    exact (Scheme.Spec.mapIso fe.toCommRingCatIso.op).isIso_hom
  have hzero : IsIso (Proj.toSpecZero A) := by
    let finv := haway.out.choose
    let hinv := hcomp.out.choose
    have hfinv : finv ≫ Proj.awayι A e he one_pos = 𝟙 (Proj A) :=
      (Classical.choose_spec haway.out).2
    have hhinv_left :
        (Proj.awayι A e he one_pos ≫ Proj.toSpecZero A) ≫ hinv =
          𝟙 (Spec ↧(HomogeneousLocalization.Away A e)) :=
      (Classical.choose_spec hcomp.out).1
    have hhinv_right :
        hinv ≫ (Proj.awayι A e he one_pos ≫ Proj.toSpecZero A) =
          𝟙 (Spec ↧(A 0)) :=
      (Classical.choose_spec hcomp.out).2
    refine ⟨⟨hinv ≫ Proj.awayι A e he one_pos, ?_, ?_⟩⟩
    · calc
        Proj.toSpecZero A ≫ (hinv ≫ Proj.awayι A e he one_pos) =
            (finv ≫ Proj.awayι A e he one_pos) ≫ Proj.toSpecZero A ≫ hinv ≫
              Proj.awayι A e he one_pos := by simp [hfinv]
        _ = finv ≫ ((Proj.awayι A e he one_pos ≫ Proj.toSpecZero A) ≫ hinv) ≫
              Proj.awayι A e he one_pos := by simp [Category.assoc]
        _ = 𝟙 (Proj A) := by simp [hhinv_left, hfinv]
    · calc
        (hinv ≫ Proj.awayι A e he one_pos) ≫ Proj.toSpecZero A =
            hinv ≫ (Proj.awayι A e he one_pos ≫ Proj.toSpecZero A) := by
              simp [Category.assoc]
        _ = 𝟙 (Spec ↧(A 0)) := hhinv_right
  change IsIso (Proj.toSpecZero A ≫
    Spec.map (SymmetricAlgebra.gradingZeroEquiv R R).toCommRingCatIso.hom)
  exact IsIso.comp_isIso' hzero
    (Scheme.Spec.mapIso (SymmetricAlgebra.gradingZeroEquiv R R).toCommRingCatIso.op).isIso_hom
