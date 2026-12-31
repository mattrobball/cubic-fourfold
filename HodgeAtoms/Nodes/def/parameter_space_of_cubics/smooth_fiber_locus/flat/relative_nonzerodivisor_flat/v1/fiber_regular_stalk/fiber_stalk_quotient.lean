module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.localized_fiber_kernel
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# The local ring of a scheme-theoretic fibre

The stalk map below is that of the actual fibre inclusion, transported along
`fiberι_asFiber`. Compatible affine coordinates and the localized fibre kernel
identify its kernel with the image of the base maximal ideal. No flatness,
finiteness, or stalk-comparison hypothesis is assumed.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient"]
theorem fiber_stalk_quotient {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    let J := Ideal.map (f.stalkMap x).hom
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))
    let ψ : X.presheaf.stalk x →+* (f.fiber (f x)).presheaf.stalk (f.asFiber x) :=
      ((X.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber x))).inv ≫
        (f.fiberι (f x)).stalkMap (f.asFiber x)).hom
    RingHom.ker ψ = J ∧
      ∃ θ : (X.presheaf.stalk x) ⧸ J ≃+*
          (f.fiber (f x)).presheaf.stalk (f.asFiber x),
        ∀ b : X.presheaf.stalk x, θ (Ideal.Quotient.mk J b) = ψ b := by
  let J := Ideal.map (f.stalkMap x).hom
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))
  let e := X.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber x))
  let ψ : X.presheaf.stalk x →+* (f.fiber (f x)).presheaf.stalk (f.asFiber x) :=
    (e.inv ≫ (f.fiberι (f x)).stalkMap (f.asFiber x)).hom
  change RingHom.ker ψ = J ∧
    ∃ θ : (X.presheaf.stalk x) ⧸ J ≃+*
        (f.fiber (f x)).presheaf.stalk (f.asFiber x),
      ∀ b : X.presheaf.stalk x, θ (Ideal.Quotient.mk J b) = ψ b
  have hsurj : Function.Surjective ψ :=
    ((f.fiberι (f x)).stalkMap_surjective (f.asFiber x)).comp
      (ConcreteCategory.bijective_of_isIso e.inv).2
  have hker : RingHom.ker ψ = J := by
    have transport {A B C R T D : CommRingCat.{u}}
        [IsLocalRing A] [IsLocalRing R]
        (φ : A ⟶ B) (ψ : B ⟶ C)
        (α : A ≅ R) (β : B ≅ T) (γ : C ≅ D)
        (h : R →+* T) (i : T →+* D)
        (hφ : φ ≫ β.hom = α.hom ≫ CommRingCat.ofHom h)
        (hψ : ψ ≫ γ.hom = β.hom ≫ CommRingCat.ofHom i)
        (hi : RingHom.ker i = Ideal.map h (IsLocalRing.maximalIdeal R)) :
        RingHom.ker ψ.hom = Ideal.map φ.hom (IsLocalRing.maximalIdeal A) := by
      have himage : (Ideal.map φ.hom (IsLocalRing.maximalIdeal A)).map β.hom.hom =
          Ideal.map h (IsLocalRing.maximalIdeal R) := by
        rw [Ideal.map_map]
        change Ideal.map (φ ≫ β.hom).hom _ = _
        rw [hφ]
        change Ideal.map (h.comp α.hom.hom) _ = _
        rw [← Ideal.map_map, IsLocalRing.map_maximalIdeal_of_surjective α.hom.hom
          (ConcreteCategory.bijective_of_isIso α.hom).2]
      have hcomap : (RingHom.ker i).comap β.hom.hom = RingHom.ker ψ.hom := by
        rw [RingHom.comap_ker]
        change RingHom.ker (β.hom ≫ CommRingCat.ofHom i).hom = _
        rw [← hψ]
        exact RingHom.ker_comp_of_injective ψ.hom
          (ConcreteCategory.bijective_of_isIso γ.hom).1
      rw [← hcomap, hi, ← himage]
      exact Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso β.hom)
    have localized {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
        (p : Ideal R) [p.IsPrime] (q : Ideal T) [q.IsPrime]
        (r : Ideal (p.Fiber T)) [r.IsPrime]
        (hpq : Ideal.comap (algebraMap R T) q = p)
        (hqr : Ideal.comap Algebra.TensorProduct.includeRight.toRingHom r = q) :
        RingHom.ker (Localization.localRingHom q r
          Algebra.TensorProduct.includeRight.toRingHom hqr.symm) =
        Ideal.map (Localization.localRingHom p q (algebraMap R T) hpq.symm)
          (IsLocalRing.maximalIdeal (Localization.AtPrime p)) := by
      subst q
      exact localized_fiber_kernel p r hpq.symm
    obtain ⟨V, hV, hs, U, hU, hx, hUV, ha, hb, hpq, θ, hproj, hy,
      hc, hqr, hφ, hψ⟩ := affineStalkComparison f x
    let R := Γ(S, V)
    let T := Γ(X, U)
    let h : R ⟶ T := f.appLE V U hUV
    let : Algebra R T := h.hom.toAlgebra
    let p : PrimeSpectrum R := hV.isoSpec.hom ⟨f x, hs⟩
    let q : PrimeSpectrum T := hU.isoSpec.hom ⟨x, hx⟩
    let a : Spec R ⟶ S := hV.isoSpec.inv ≫ V.ι
    let b : Spec T ⟶ X := hU.isoSpec.inv ≫ U.ι
    let D := CommRingCat.of (p.asIdeal.Fiber T)
    let i : T ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    let W := (f.fiberι (f x)) ⁻¹ᵁ U
    let r : PrimeSpectrum D := θ.hom ⟨f.asFiber x, hy⟩
    let c : Spec D ⟶ f.fiber (f x) := θ.inv ≫ W.ι
    let α := S.presheaf.stalkCongr (.of_eq ha.symm) ≪≫
      asIso (a.stalkMap p) ≪≫ Spec.stalkIso R p
    let β := X.presheaf.stalkCongr (.of_eq hb.symm) ≪≫
      asIso (b.stalkMap q) ≪≫ Spec.stalkIso T q
    let γ := (f.fiber (f x)).presheaf.stalkCongr (.of_eq hc.symm) ≪≫
      asIso (c.stalkMap r) ≪≫ Spec.stalkIso D r
    let hloc := Localization.localRingHom p.asIdeal q.asIdeal h.hom hpq.symm
    let iloc := Localization.localRingHom q.asIdeal r.asIdeal i.hom hqr.symm
    change f.stalkMap x ≫ β.hom = α.hom ≫ CommRingCat.ofHom hloc at hφ
    change CommRingCat.ofHom ψ ≫ γ.hom = β.hom ≫ CommRingCat.ofHom iloc at hψ
    exact transport (f.stalkMap x) (CommRingCat.ofHom ψ) α β γ hloc iloc hφ hψ
      (localized p.asIdeal q.asIdeal r.asIdeal hpq hqr)
  refine ⟨hker,
    (Ideal.quotEquivOfEq hker.symm).trans (ψ.quotientKerEquivOfSurjective hsurj), ?_⟩
  intro b
  rfl

end HodgeAtoms
