module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Etale.Basic
import Hironaka.Algebra.Local.CompletionEtale
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Smooth.Flat

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

/-- A local homomorphism of local rings with Noetherian source, formally étale and essentially of
finite type, inducing a bijection of residue fields, induces an isomorphism of the
maximal-ideal-adic completions, linear over any common base ring `K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.etale_completion"]
theorem adicCompletion_algEquiv_of_formallyEtale (K : Type*) [CommRing K]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    (φ : A →ₐ[K] B) [IsLocalHom φ.toRingHom]
    (hét : letI := φ.toRingHom.toAlgebra; Algebra.FormallyEtale A B)
    (hft : letI := φ.toRingHom.toAlgebra; Algebra.EssFiniteType A B)
    (hres : Function.Bijective (IsLocalRing.ResidueField.map φ.toRingHom)) :
    Nonempty (AdicCompletion (IsLocalRing.maximalIdeal A) A ≃ₐ[K]
      AdicCompletion (IsLocalRing.maximalIdeal B) B) := by
  letI := φ.toRingHom.toAlgebra
  have hflat : φ.toRingHom.Flat := by
    letI : Algebra A B := φ.toRingHom.toAlgebra
    letI : Algebra.FormallyEtale A B := hét
    letI : Algebra.FormallySmooth A B := inferInstance
    letI : Algebra.EssFiniteType A B := hft
    let C : Subalgebra A B := Algebra.EssFiniteType.subalgebra A B
    letI : Algebra C B := C.val.toRingHom.toAlgebra
    let M : Submonoid C := Algebra.EssFiniteType.submonoid A B
    letI : IsLocalization M B := Algebra.EssFiniteType.isLocalization A B
    letI : Algebra.FiniteType A C := inferInstance
    obtain ⟨s, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial (R := A) (S := C)).mp
      (inferInstance : Algebra.FiniteType A C)
    let P := MvPolynomial {x // x ∈ s} A
    let N : Submonoid P := M.comap f.toRingHom
    let g : P →ₐ[A] B := C.val.comp f
    letI : IsLocalization N (Localization N) := inferInstance
    have hunit : ∀ y : N, IsUnit (g y) := by
      intro y
      have hy : f y.val ∈ M := y.property
      change IsUnit (C.val (f y.val))
      exact hy
    let ψ : Localization N →ₐ[A] B :=
      IsLocalization.liftAlgHom (M := N) (f := g) hunit
    have hsurj : Function.Surjective ψ := by
      intro b
      obtain ⟨c, m, hm⟩ := IsLocalization.exists_mk'_eq M b
      obtain ⟨p, hp⟩ := hf c
      obtain ⟨q, hq⟩ := hf m.val
      refine ⟨IsLocalization.mk' (R := P) (M := N) (Localization N) p ⟨q, ?_⟩, ?_⟩
      · change f q ∈ M
        rw [hq]
        exact m.property
      · rw [← hm]
        simp only [ψ, IsLocalization.liftAlgHom_apply]
        rw [IsLocalization.lift_mk'_spec]
        change C.val (f p) = C.val (f q) * IsLocalization.mk' B c m
        rw [hp, hq]
        exact (IsLocalization.mk'_spec'_mk (S := B) c m.val m.property).symm
    letI : IsNoetherianRing P := inferInstance
    letI : Module.Flat A P := inferInstance
    letI : IsNoetherianRing (Localization N) := inferInstance
    letI : IsScalarTower A P (Localization N) := inferInstance
    letI : Module.Flat P (Localization N) := inferInstance
    letI : Module.Flat A (Localization N) := Module.Flat.trans A P (Localization N)
    have : Module.Flat A B :=
      Algebra.FormallySmooth.flat_of_algHom_of_isNoetherianRing ψ hsurj
    exact this
  have hmax : (IsLocalRing.maximalIdeal A).map φ.toRingHom =
      IsLocalRing.maximalIdeal B := by
    letI : Algebra.FormallyEtale A B := hét
    letI : Algebra.EssFiniteType A B := hft
    exact (Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.mp
      (inferInstance : Algebra.FormallyUnramified A B)).2
  have hbij := IsLocalRing.bijective_completionMap_of_flat_of_map_maximalIdeal
    φ.toRingHom hflat hmax hres
  let X := AdicCompletion (IsLocalRing.maximalIdeal A) A
  let Y := AdicCompletion (IsLocalRing.maximalIdeal B) B
  let φr : A →+* B := φ.toRingHom
  haveI : IsLocalHom φr := by
    change IsLocalHom φ.toRingHom
    infer_instance
  let f : X →ₐ[K] Y := {
    toRingHom := IsLocalRing.completionMap φr
    commutes' := by
      intro k
      rw [IsScalarTower.algebraMap_apply K A X]
      dsimp [X, Y]
      rw [IsLocalRing.completionMap_algebraMap (φ := φr)
        (a := algebraMap K A k)]
      calc
        algebraMap B Y (φ (algebraMap K A k)) =
            algebraMap B Y (algebraMap K B k) := congrArg (algebraMap B Y) (φ.commutes' k)
        _ = algebraMap K Y k := (IsScalarTower.algebraMap_apply K B Y k).symm
  }
  have hf : Function.Bijective f := hbij
  exact ⟨AlgEquiv.ofBijective f hf⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
