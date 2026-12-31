module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.colon_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.generic_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.invertible_colon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.local_blowup
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.BlowUp.InverseImage
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import Hironaka.Scheme.Smooth.BlowUpSmoothChart
import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic

/-!
# A projective birational morphism onto a regular scheme is a blow-up

If `Y` is a closed subscheme of the projective bundle of `E`, its generic point is a line quotient
of `E` at the generic point of `X`, that is, a linear map `l` from the sections of `E` to the
function field, up to a constant. The products of the values of `l` with their common denominators
form an ideal, which does not depend on the constant. Local rings of `X` are factorial, so locally
this ideal is a multiple of the image of `l`, and `Y` is its blow-up.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Let `X` be an integral locally noetherian scheme with regular local rings and let `r : Y ⟶ X` be
a projective morphism from an integral scheme which is an isomorphism over a nonempty open subset
`V`. Then `r` is the blow-up of `X` along a nonzero ideal sheaf that is trivial on `V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup"]
theorem exists_isBlowUp_of_isGrothendieckProjective {X Y : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral Y] (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (r : Y ⟶ X) [IsGrothendieckProjective r] (V : X.Opens) [Nonempty V] [IsIso (r ∣_ V)] :
    ∃ I : X.IdealSheafData, I ≠ ⊥ ∧ I.comap V.ι = ⊤ ∧ IsBlowUp I r := by
  obtain ⟨E, hEq, hEf, i, hi, hir⟩ := IsGrothendieckProjective.exists_isClosedImmersion (f := r)
  obtain ⟨q, hq, hd⟩ := exists_dense_genericLift r V
  obtain ⟨j, l, hj, hls, hl⟩ := exists_generic_linearMap E i q (by rw [hir, hq])
  have hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E, U) := fun U =>
    Stacks.AlgebraicGeometry.CoherentFinite.finite_sections E U.2
  obtain ⟨I, hI⟩ := exists_colonIdealSheaf E hE l hl
  have hloc := fun (x : X) (O : X.Opens) (hxO : x ∈ O) =>
    exists_affine_generator E l I hE hl (fun U _ => ⟨_, (hls U).choose_spec.choose⟩) hI x (hX x)
      O hxO
  have hiso : ∀ (W : X.affineOpens) (_ : Nonempty W.1) (k : Γ(E, W) →ₗ[Γ(X, W)] Γ(X, W))
      (h : X.functionField), h ≠ 0 →
      (∀ m, algebraMap Γ(X, W) X.functionField (k m) = h * l W m) →
      I.ideal W = LinearMap.range k → ∃ e : (r ⁻¹ᵁ W.1).toScheme ≅ affineBlowUp (I.ideal W),
        e.hom ≫ affineBlowUp.π (I.ideal W) = restrictToSpec r W := by
    intro W _ k h hh hk hIk
    obtain ⟨s, hs, hsj⟩ := hls W
    exact exists_iso_affineBlowUp_restrict E l I i r hir q hq hd W (j W) (hj W) s hs hsj k h hh
      hk hIk
  -- the ideal is the unit ideal near the points of `V`
  have htop : ∀ x ∈ V, ∃ W : X.affineOpens, x ∈ W.1 ∧ Nonempty W.1 ∧ I.ideal W = ⊤ := by
    intro x hx
    obtain ⟨W, hWn, k, h, hxW, hWV, hh, hk, hIk, hk3⟩ := hloc x V hx
    refine ⟨W, hxW, hWn, ?_⟩
    obtain ⟨e, he⟩ := hiso W hWn k h hh hk hIk
    have := hE W
    have hrW : IsIso (r ∣_ W.1) := by
      have h1 := isPullback_morphismRestrict r W.1
      have h2 := isPullback_morphismRestrict r V
      have h3 : W.1.ι = X.homOfLE hWV ≫ V.ι := (Scheme.homOfLE_ι X hWV).symm
      rw [h3] at h1
      have h4 := IsPullback.of_bot' h1 h2
      exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{0}) h4.flip
        ‹IsIso (r ∣_ V)›
    have hπ : IsIso (affineBlowUp.π (I.ideal W)) := by
      have h1 : IsIso (e.hom ≫ affineBlowUp.π (I.ideal W)) := by
        rw [he, restrictToSpec]
        infer_instance
      exact IsIso.of_isIso_comp_left e.hom _
    have hinv : (specIdealSheaf (I.ideal W)).IsInvertible := by
      have h1 := ((affineBlowUp.isBlowUp (I.ideal W)).admissible).comap_of_isOpenImmersion
        (inv (affineBlowUp.π (I.ideal W)))
      rwa [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
        Scheme.IdealSheafData.comap_id] at h1
    have hinv' : (I.ideal W).IsInvertible := by
      have h1 := Scheme.IdealSheafData.IsInvertible.ideal _ hinv ⟨⊤, isAffineOpen_top _⟩
      rw [specIdealSheaf_ideal_top] at h1
      have h2 := Ideal.IsInvertible.map_ringEquiv
        (Scheme.ΓSpecIso (.of Γ(X, W))).commRingCatIsoToRingEquiv h1
      rw [Ideal.map_map] at h2
      have h3 : ((Scheme.ΓSpecIso (.of Γ(X, W))).commRingCatIsoToRingEquiv : _ →+* _).comp
          (Scheme.ΓSpecIso (.of Γ(X, W))).inv.hom = RingHom.id _ :=
        congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of Γ(X, W))).inv_hom_id
      rwa [h3, Ideal.map_id] at h2
    exact range_eq_top_of_isInvertible k (I.ideal W) hIk hk3 hinv'
  refine ⟨I, ?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x, hx⟩ := ‹Nonempty V›
    obtain ⟨W, hxW, hWn, hW⟩ := htop x hx
    exact bot_ne_top (α := Ideal Γ(X, W)) hW
  · have hle : V ≤ (I.support.compl : X.Opens) := by
      intro x hx hxs
      obtain ⟨W, hxW, hWn, hW⟩ := htop x hx
      have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem hxW).mp hxs
      rw [hW] at h1
      have h2 : x ∉ X.basicOpen (1 : Γ(X, W)) := (Scheme.mem_zeroLocus_iff _ _ _).mp h1 1 trivial
      exact h2 (by rw [Scheme.basicOpen_one]; exact hxW)
    rw [← Scheme.homOfLE_ι X hle, Scheme.IdealSheafData.comap_comp, comap_ι_compl_support_eq_top,
      Scheme.IdealSheafData.comap_top]
  · choose W hWn k h hxW _ hh hk hIk _ using fun x : X => hloc x ⊤ trivial
    choose e he using fun x => hiso (W x) (hWn x) (k x) (h x) (hh x) (hk x) (hIk x)
    refine isBlowUp_of_isPullback I r (fun x : X => (W x).1) (fun x => ⟨x, hxW x⟩)
      (T := fun x => Spec (.of Γ(X, W x))) (Z := fun x => affineBlowUp (I.ideal (W x)))
      (fun x => specIdealSheaf (I.ideal (W x))) (fun x => affineBlowUp.π (I.ideal (W x)))
      (fun x => affineBlowUp.isBlowUp _) (fun x => (W x).2.isoSpec.hom) (fun x => ?_)
      (fun x => (e x).hom) fun x => ?_
    · have h1 : specIdealSheaf (I.ideal (W x)) = I.comap (W x).2.fromSpec :=
        (Scheme.IdealSheafData.comap_fromSpec I (W x)).symm
      change (specIdealSheaf (I.ideal (W x))).comap (W x).2.isoSpec.hom = I.comap (W x).1.ι
      rw [h1, ← Scheme.IdealSheafData.comap_comp]
      exact congrArg I.comap (IsAffineOpen.isoSpec_hom_fromSpec (W x).2)
    · exact IsPullback.of_vert_isIso ⟨(he x).symm⟩

end HodgeAtoms
