module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.PullbackCarrier
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The intersection of the preimages of affine opens under the two projections
of a fibre product of schemes over an affine scheme is affine. -/
@[blueprint "HodgeAtoms.isAffineOpen_pullback_preimage_inf"]
theorem isAffineOpen_pullback_preimage_inf {S X Z : Scheme} [IsAffine S] (f : X ⟶ S) (g : Z ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Z.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  haveI : IsAffine (pullback (U.ι ≫ f) (V.ι ≫ g)) := inferInstance
  set W : (pullback f g).Opens := pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V with hWdef
  let p : pullback (U.ι ≫ f) (V.ι ≫ g) ⟶ pullback f g :=
    pullback.map _ _ _ _ U.ι V.ι (𝟙 S) (by simp) (by simp)
  have hpdef : p = pullback.map (U.ι ≫ f) (V.ι ≫ g) f g U.ι V.ι (𝟙 S) (by simp) (by simp) := rfl
  have hprange : Set.range p ⊆ Set.range W.ι := by
    rw [hpdef, Scheme.Opens.range_ι, Scheme.Pullback.range_map]
    simp [hWdef, Scheme.Opens.range_ι]
  let e2 : pullback (U.ι ≫ f) (V.ι ≫ g) ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι p hprange
  have he2 : e2 ≫ W.ι = p := IsOpenImmersion.lift_fac W.ι p hprange
  let e1 : W.toScheme ⟶ pullback (U.ι ≫ f) (V.ι ≫ g) :=
    pullback.lift ((pullback f g).homOfLE inf_le_left ≫ pullback.fst f g ∣_ U)
      ((pullback f g).homOfLE inf_le_right ≫ pullback.snd f g ∣_ V) (by
        simp [morphismRestrict_ι, pullback.condition])
  have he1fst : e1 ≫ pullback.fst (U.ι ≫ f) (V.ι ≫ g) =
      (pullback f g).homOfLE inf_le_left ≫ pullback.fst f g ∣_ U := pullback.lift_fst _ _ _
  have he1snd : e1 ≫ pullback.snd (U.ι ≫ f) (V.ι ≫ g) =
      (pullback f g).homOfLE inf_le_right ≫ pullback.snd f g ∣_ V := pullback.lift_snd _ _ _
  have key1 : e1 ≫ pullback.fst (U.ι ≫ f) (V.ι ≫ g) ≫ U.ι = W.ι ≫ pullback.fst f g := by
    calc e1 ≫ pullback.fst (U.ι ≫ f) (V.ι ≫ g) ≫ U.ι
        = ((pullback f g).homOfLE inf_le_left ≫ pullback.fst f g ∣_ U) ≫ U.ι := by
          rw [← Category.assoc, he1fst]
      _ = (pullback f g).homOfLE inf_le_left ≫ (pullback.fst f g ⁻¹ᵁ U).ι ≫
            pullback.fst f g := by
          rw [Category.assoc, morphismRestrict_ι]
      _ = W.ι ≫ pullback.fst f g := by
          rw [← Category.assoc, Scheme.homOfLE_ι]
  have key2 : e1 ≫ pullback.snd (U.ι ≫ f) (V.ι ≫ g) ≫ V.ι = W.ι ≫ pullback.snd f g := by
    calc e1 ≫ pullback.snd (U.ι ≫ f) (V.ι ≫ g) ≫ V.ι
        = ((pullback f g).homOfLE inf_le_right ≫ pullback.snd f g ∣_ V) ≫ V.ι := by
          rw [← Category.assoc, he1snd]
      _ = (pullback f g).homOfLE inf_le_right ≫ (pullback.snd f g ⁻¹ᵁ V).ι ≫
            pullback.snd f g := by
          rw [Category.assoc, morphismRestrict_ι]
      _ = W.ι ≫ pullback.snd f g := by
          rw [← Category.assoc, Scheme.homOfLE_ι]
  have key3 : p ≫ pullback.fst f g =
      pullback.fst (U.ι ≫ f) (V.ι ≫ g) ≫ U.ι := by
    rw [hpdef]
    exact pullback.lift_fst _ _ _
  have key4 : p ≫ pullback.snd f g =
      pullback.snd (U.ι ≫ f) (V.ι ≫ g) ≫ V.ι := by
    rw [hpdef]
    exact pullback.lift_snd _ _ _
  have h12 : e1 ≫ e2 = 𝟙 W.toScheme := by
    refine (cancel_mono W.ι).mp ?_
    simp only [Category.assoc, he2, Category.comp_id]
    apply pullback.hom_ext
    · calc e1 ≫ p ≫ pullback.fst f g
          = e1 ≫ pullback.fst (U.ι ≫ f) (V.ι ≫ g) ≫ U.ι := by
            rw [key3]
        _ = W.ι ≫ pullback.fst f g := key1
    · calc e1 ≫ p ≫ pullback.snd f g
          = e1 ≫ pullback.snd (U.ι ≫ f) (V.ι ≫ g) ≫ V.ι := by
            rw [key4]
        _ = W.ι ≫ pullback.snd f g := key2
  have h21 : e2 ≫ e1 = 𝟙 (pullback (U.ι ≫ f) (V.ι ≫ g)) := by
    apply pullback.hom_ext
    · refine (cancel_mono U.ι).mp ?_
      calc (e2 ≫ e1) ≫ pullback.fst (U.ι ≫ f) (V.ι ≫ g) ≫ U.ι
          = e2 ≫ (e1 ≫ pullback.fst (U.ι ≫ f) (V.ι ≫ g) ≫ U.ι) := by
            simp only [Category.assoc]
        _ = e2 ≫ (W.ι ≫ pullback.fst f g) := by rw [key1]
        _ = pullback.fst (U.ι ≫ f) (V.ι ≫ g) ≫ U.ι := by
            rw [← Category.assoc, he2, key3]
        _ = (𝟙 (pullback (U.ι ≫ f) (V.ι ≫ g)) ≫
            pullback.fst (U.ι ≫ f) (V.ι ≫ g)) ≫ U.ι := by simp
    · refine (cancel_mono V.ι).mp ?_
      calc (e2 ≫ e1) ≫ pullback.snd (U.ι ≫ f) (V.ι ≫ g) ≫ V.ι
          = e2 ≫ (e1 ≫ pullback.snd (U.ι ≫ f) (V.ι ≫ g) ≫ V.ι) := by
            simp only [Category.assoc]
        _ = e2 ≫ (W.ι ≫ pullback.snd f g) := by rw [key2]
        _ = pullback.snd (U.ι ≫ f) (V.ι ≫ g) ≫ V.ι := by
            rw [← Category.assoc, he2, key4]
        _ = (𝟙 (pullback (U.ι ≫ f) (V.ι ≫ g)) ≫
            pullback.snd (U.ι ≫ f) (V.ι ≫ g)) ≫ V.ι := by simp
  haveI : IsIso e1 := ⟨e2, h12, h21⟩
  exact IsAffine.of_isIso e1

/-- The tensor product of pullbacks of ample line bundles under the two
projections of a fibre product over an affine scheme is ample. -/
@[blueprint "HodgeAtoms.isAmple_pullback_tensor_pullback"]
theorem isAmple_pullback_tensor_pullback {S X Z : Scheme} [IsAffine S] (f : X ⟶ S) (g : Z ⟶ S)
    [CompactSpace (pullback f g : Scheme)]
    {Lx : InvertibleSheaf X} (hX : (LineBundleClass.mk Lx).IsAmple)
    {Lz : InvertibleSheaf Z} (hZ : (LineBundleClass.mk Lz).IsAmple) :
    (LineBundleClass.mk
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (pullback.fst f g)).obj Lx)
        ((InvertibleSheaf.pullback (pullback.snd f g)).obj Lz))).IsAmple := by
  refine ⟨inferInstance, fun y => ?_⟩
  obtain ⟨n₁, hn₁, L₁, hL₁, s, hsx, hsaff⟩ :=
    hX.exists_isAffineOpen_nonvanishingLocus (pullback.fst f g y)
  obtain ⟨n₂, hn₂, L₂, hL₂, t, hty, htaff⟩ :=
    hZ.exists_isAffineOpen_nonvanishingLocus (pullback.snd f g y)
  obtain ⟨L₁', hL₁'⟩ := LineBundleClass.mk_surjective ((LineBundleClass.mk Lx) ^ (n₁ * n₂))
  obtain ⟨s', hs'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hn₂
    (by rw [hL₁', hL₁, ← pow_mul]) s
  obtain ⟨L₂', hL₂'⟩ := LineBundleClass.mk_surjective ((LineBundleClass.mk Lz) ^ (n₁ * n₂))
  obtain ⟨t', ht'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hn₁
    (by rw [hL₂', hL₂, ← pow_mul, mul_comm n₂]) t
  let u0 := Scheme.Modules.tmulRight ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁').obj
    ((pullback.snd f g).pullbackSectionsLE L₂'.obj ⊤ ⊤ (by simp) t')
    ((pullback.fst f g).pullbackSectionsLE L₁'.obj ⊤ ⊤ (by simp) s')
  let u := (InvertibleSheaf.tensorProductObjIso ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁') ((InvertibleSheaf.pullback (pullback.snd f g)).obj L₂')).inv.app ⊤ u0
  have hmk : LineBundleClass.mk
        (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁')
          ((InvertibleSheaf.pullback (pullback.snd f g)).obj L₂')) =
      (LineBundleClass.mk
        (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (pullback.fst f g)).obj Lx)
          ((InvertibleSheaf.pullback (pullback.snd f g)).obj Lz))) ^ (n₁ * n₂) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hL₁', hL₂',
      LineBundleClass.pullback_pow, LineBundleClass.pullback_pow, mul_pow]
  have hlocus : (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁')
        ((InvertibleSheaf.pullback (pullback.snd f g)).obj L₂')).obj.nonvanishingLocus u =
      pullback.fst f g ⁻¹ᵁ (L₁.obj.nonvanishingLocus s) ⊓
        pullback.snd f g ⁻¹ᵁ (L₂.obj.nonvanishingLocus t) := by
    have hsYloc : ((Scheme.Modules.pullback (pullback.fst f g)).obj L₁'.obj).nonvanishingLocus
        ((pullback.fst f g).pullbackSectionsLE L₁'.obj ⊤ ⊤ (by simp) s') =
        pullback.fst f g ⁻¹ᵁ (L₁.obj.nonvanishingLocus s) := by
      have h := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (pullback.fst f g)
        (U := ⊤) (V := ⊤) (by simp) s'
      rw [hs'] at h
      simpa using h
    have htYloc : ((Scheme.Modules.pullback (pullback.snd f g)).obj L₂'.obj).nonvanishingLocus
        ((pullback.snd f g).pullbackSectionsLE L₂'.obj ⊤ ⊤ (by simp) t') =
        pullback.snd f g ⁻¹ᵁ (L₂.obj.nonvanishingLocus t) := by
      have h := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (pullback.snd f g)
        (U := ⊤) (V := ⊤) (by simp) t'
      rw [ht'] at h
      simpa using h
    have h1 := Scheme.Modules.nonvanishingLocus_tmulRight
      ((pullback.fst f g).pullbackSectionsLE L₁'.obj ⊤ ⊤ (by simp) s')
      ((pullback.snd f g).pullbackSectionsLE L₂'.obj ⊤ ⊤ (by simp) t')
    rw [hsYloc, htYloc] at h1
    have h2 := Scheme.Modules.nonvanishingLocus_hom_app
      (InvertibleSheaf.tensorProductObjIso ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁') ((InvertibleSheaf.pullback (pullback.snd f g)).obj L₂')).symm u0
    calc (InvertibleSheaf.tensorProduct
          ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁')
          ((InvertibleSheaf.pullback (pullback.snd f g)).obj L₂')).obj.nonvanishingLocus u
        = (MonoidalCategoryStruct.tensorObj
            ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁').obj
            ((InvertibleSheaf.pullback (pullback.snd f g)).obj L₂').obj).nonvanishingLocus u0 := h2
      _ = pullback.fst f g ⁻¹ᵁ (L₁.obj.nonvanishingLocus s) ⊓
            pullback.snd f g ⁻¹ᵁ (L₂.obj.nonvanishingLocus t) := h1
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂,
    InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (pullback.fst f g)).obj L₁')
      ((InvertibleSheaf.pullback (pullback.snd f g)).obj L₂'), hmk, u, ?_, ?_⟩
  · rw [hlocus]
    exact ⟨hsx, hty⟩
  · rw [hlocus]
    exact isAffineOpen_pullback_preimage_inf f g hsaff htaff

end HodgeAtoms
