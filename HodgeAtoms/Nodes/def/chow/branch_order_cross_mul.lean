module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.branch_order
import TauCeti.RingTheory.KrullDimension.Integral

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Two fractions of nonzerodivisors in a Noetherian local ring of Krull dimension at most one
with equal cross-products have the same branch order. -/
@[blueprint "chow_branch_order_cross_mul"]
theorem branchOrder_eq_of_cross_mul (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (a b a' b' : nonZeroDivisors A) (hcross : a.val * b'.val = a'.val * b.val) :
    branchOrder A a b = branchOrder A a' b' := by
  classical
  have hord_eq : ∀ (R : Type _) [CommRing R] [IsLocalRing R]
      [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
      {u v u' v' : R}, u ∈ nonZeroDivisors R → v ∈ nonZeroDivisors R →
      u' ∈ nonZeroDivisors R → v' ∈ nonZeroDivisors R →
      u * v' = u' * v →
      ((Ring.ord R u).toNat : ℤ) - ((Ring.ord R v).toNat : ℤ) =
        ((Ring.ord R u').toNat : ℤ) - ((Ring.ord R v').toNat : ℤ) := by
    intro R _ _ _ _ u v u' v' hu hv hu' hv' hmul
    have horders := congrArg (Ring.ord R) hmul
    rw [Ring.ord_mul R hv', Ring.ord_mul' R hu'] at horders
    have hn := congrArg ENat.toNat horders
    rw [ENat.toNat_add (Ring.ord_ne_top hu) (Ring.ord_ne_top hv'),
        ENat.toNat_add (Ring.ord_ne_top hu') (Ring.ord_ne_top hv)] at hn
    omega
  by_cases hfin : Module.Finite A (integralClosure A (Localization (nonZeroDivisors A)))
  · simp only [branchOrder, hfin, ↓reduceIte]
    set B := integralClosure A (Localization (nonZeroDivisors A))
    congr 1
    ext y
    split_ifs with hy
    · congr 1
      have : IsNoetherianRing B := isNoetherianRing_iff.mpr
        (isNoetherian_of_tower A (inferInstance : IsNoetherian A B))
      have : IsLocallyNoetherian (Spec (CommRingCat.of B)) := inferInstance
      have : IsNoetherianRing ((Spec (CommRingCat.of B)).presheaf.stalk y) := inferInstance
      have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
      have hdimB : ringKrullDim B ≤ 1 :=
        (TauCeti.ringKrullDim_le_of_isIntegral (R := A) (S := B)).trans
          (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 A))
      let e : B ≃+* Γ(Spec (CommRingCat.of B), ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.symm
      let htop : IsAffineOpen (⊤ : (Spec (CommRingCat.of B)).Opens) :=
        isAffineOpen_top (Spec (CommRingCat.of B))
      let : Algebra Γ(Spec (CommRingCat.of B), ⊤)
          ((Spec (CommRingCat.of B)).presheaf.stalk y) :=
        (Spec (CommRingCat.of B)).presheaf.algebra_section_stalk ⟨y, trivial⟩
      have : IsLocalization.AtPrime ((Spec (CommRingCat.of B)).presheaf.stalk y)
          (htop.primeIdealOf ⟨y, trivial⟩).asIdeal :=
        htop.isLocalization_stalk ⟨y, trivial⟩
      let M := (htop.primeIdealOf ⟨y, trivial⟩).asIdeal.primeCompl
      have hdim_stalk : Ring.KrullDimLE 1 ((Spec (CommRingCat.of B)).presheaf.stalk y) := by
        rw [Ring.krullDimLE_iff]
        have hcomap_inj : Function.Injective
            (PrimeSpectrum.comap (algebraMap Γ(Spec (CommRingCat.of B), ⊤)
              ((Spec (CommRingCat.of B)).presheaf.stalk y))) := by
          intro p₁ p₂ hp
          have h12 : p₁.asIdeal.comap (algebraMap Γ(Spec (CommRingCat.of B), ⊤) _) =
              p₂.asIdeal.comap (algebraMap Γ(Spec (CommRingCat.of B), ⊤) _) :=
            congrArg PrimeSpectrum.asIdeal hp
          have hmap_comap : ∀ J : Ideal ((Spec (CommRingCat.of B)).presheaf.stalk y),
              (J.comap (algebraMap Γ(Spec (CommRingCat.of B), ⊤) _)).map
                (algebraMap Γ(Spec (CommRingCat.of B), ⊤) _) = J := by
            intro J
            refine le_antisymm Ideal.map_comap_le ?_
            intro s hs
            obtain ⟨⟨c, m⟩, rfl⟩ := IsLocalization.mk'_surjective M s
            have hcm : algebraMap _ _ c ∈ J := by
              have h1 : algebraMap _ _ (m : Γ(Spec (CommRingCat.of B), ⊤)) *
                  IsLocalization.mk' ((Spec (CommRingCat.of B)).presheaf.stalk y) c m =
                  algebraMap _ _ c := by
                exact IsLocalization.mk'_spec' _ c m
              rw [← h1]
              exact J.mul_mem_left _ hs
            have h2 : IsLocalization.mk' ((Spec (CommRingCat.of B)).presheaf.stalk y) c m =
                IsLocalization.mk' ((Spec (CommRingCat.of B)).presheaf.stalk y) 1 m *
                  algebraMap _ _ c := by
              rw [← IsLocalization.mk'_one (M := M) _ c, ← IsLocalization.mk'_mul, one_mul, mul_one]
            dsimp only at hs ⊢
            rw [h2]
            exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hcm)
          apply PrimeSpectrum.ext
          rw [← hmap_comap p₁.asIdeal, ← hmap_comap p₂.asIdeal, h12]
        have hstrict : StrictMono
            (PrimeSpectrum.comap (algebraMap Γ(Spec (CommRingCat.of B), ⊤)
              ((Spec (CommRingCat.of B)).presheaf.stalk y))) :=
          Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h) hcomap_inj
        have hleΓ : ringKrullDim ((Spec (CommRingCat.of B)).presheaf.stalk y) ≤
            ringKrullDim Γ(Spec (CommRingCat.of B), ⊤) :=
          Order.krullDim_le_of_strictMono _ hstrict
        have hΓB : ringKrullDim Γ(Spec (CommRingCat.of B), ⊤) = ringKrullDim B :=
          ringKrullDim_eq_of_ringEquiv e.symm
        exact hleΓ.trans (hΓB.trans_le hdimB)
      let germ := ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom
      let ι := germ.comp ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp (algebraMap A B))
      have hnz : ∀ x : nonZeroDivisors A, ι x.val ∈ nonZeroDivisors _ := by
        intro x
        have hxB : algebraMap A B x.val ∈ nonZeroDivisors B := by
          rw [mem_nonZeroDivisors_iff_right]
          intro c hc
          have hL : c.1 * (algebraMap A (Localization (nonZeroDivisors A)) x.val) = 0 := by
            have := congrArg Subtype.val hc
            simpa using this
          have hu : IsUnit (algebraMap A (Localization (nonZeroDivisors A)) x.val) :=
            IsLocalization.map_units (Localization (nonZeroDivisors A)) x
          exact Subtype.ext (hu.mul_left_eq_zero.mp hL)
        have hxΓ : e (algebraMap A B x.val) ∈ nonZeroDivisors Γ(Spec (CommRingCat.of B), ⊤) := by
          rw [mem_nonZeroDivisors_iff_right]
          intro c hc
          have hc' : e.symm c * algebraMap A B x.val = 0 := by
            apply e.injective
            simpa [map_mul] using hc
          exact e.symm.injective (by simpa using mem_nonZeroDivisors_iff_right.mp hxB _ hc')
        have hgerm_eq : ι x.val = algebraMap Γ(Spec (CommRingCat.of B), ⊤)
            ((Spec (CommRingCat.of B)).presheaf.stalk y) (e (algebraMap A B x.val)) := rfl
        rw [hgerm_eq, mem_nonZeroDivisors_iff_right]
        intro s hs
        obtain ⟨⟨c, m⟩, rfl⟩ := IsLocalization.mk'_surjective M s
        have h0 : IsLocalization.mk' ((Spec (CommRingCat.of B)).presheaf.stalk y)
            (c * e (algebraMap A B x.val)) m = 0 := by
          rw [← IsLocalization.mk'_one (M := M) ((Spec (CommRingCat.of B)).presheaf.stalk y)
            (e (algebraMap A B x.val)), ← IsLocalization.mk'_mul, mul_one] at hs
          exact hs
        obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff
          (c * e (algebraMap A B x.val)) m).mp h0
        have htc : (t : Γ(Spec (CommRingCat.of B), ⊤)) * c = 0 := by
          have hbt : ((t : _) * c) * e (algebraMap A B x.val) = 0 := by
            linear_combination ht
          exact mem_nonZeroDivisors_iff_right.mp hxΓ _ hbt
        exact (IsLocalization.mk'_eq_zero_iff c m).mpr ⟨t, htc⟩
      have hcross' : ι a.val * ι b'.val = ι a'.val * ι b.val := by
        rw [← map_mul, hcross, map_mul]
      exact hord_eq _ (hnz a) (hnz b) (hnz a') (hnz b') hcross'
    · rfl
  · simp only [branchOrder, hfin, ↓reduceIte]
    exact hord_eq A a.property b.property a'.property b'.property hcross

end HodgeAtoms.Stack
