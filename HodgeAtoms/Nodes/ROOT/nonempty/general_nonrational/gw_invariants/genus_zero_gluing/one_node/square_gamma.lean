module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_normalization_sequence.pushout_sections
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.Algebra.Category.Ring.Pullback
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.SmoothPullback
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersionIntegral
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace HodgeAtoms

/-- Let `T` be an affine scheme over an affine open of a scheme glued from two closed subschemes. A
function on `T` that vanishes on both pieces is zero, and one that vanishes on the common part is the
sum of one that vanishes on the first piece and one that vanishes on the second. -/
theorem gluedGamma_ker {V VL VR VZ T : Scheme.{0}} {jL : VZ ⟶ VL} {jR : VZ ⟶ VR}
    {iL : VL ⟶ V} {iR : VR ⟶ V}
    [IsClosedImmersion jL] [IsClosedImmersion jR] [IsClosedImmersion iL] [IsClosedImmersion iR]
    (h : IsPushout jL jR iL iR) (t : T ⟶ V) [IsAffine T]
    (ht : ∃ U0 : V.Opens, IsAffineOpen U0 ∧ ∃ t' : T ⟶ U0, Flat t' ∧ t = t' ≫ U0.ι) :
    (∀ a : Γ(T, ⊤), (pullback.fst t iL).appTop.hom a = 0 → (pullback.fst t iR).appTop.hom a = 0 →
      a = 0) ∧
    ∀ a : Γ(T, ⊤), (pullback.fst t (jL ≫ iL)).appTop.hom a = 0 →
      ∃ b c : Γ(T, ⊤), a = b + c ∧ (pullback.fst t iL).appTop.hom b = 0 ∧
        (pullback.fst t iR).appTop.hom c = 0 := by
  obtain ⟨U0, hU0, t', hflat_t', ht_eq⟩ := ht
  haveI : IsAffine U0 := hU0
  have appTop_bij : ∀ {X Y : Scheme.{0}} (e : X ≅ Y), Function.Bijective e.inv.appTop.hom := by
    intro X Y e
    refine Function.bijective_iff_has_inverse.mpr ⟨e.hom.appTop.hom, fun x => ?_, fun x => ?_⟩
    · have hx := DFunLike.congr_fun (congrArg (fun f : X ⟶ X => f.appTop.hom) e.hom_inv_id) x
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
        Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at hx
      exact hx
    · have hx := DFunLike.congr_fun (congrArg (fun f : Y ⟶ Y => f.appTop.hom) e.inv_hom_id) x
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
        Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at hx
      exact hx
  have comap_sup_bij : ∀ {R S : Type} [CommRing R] [CommRing S] {f : R →+* S},
      Function.Bijective f → ∀ I J : Ideal S,
        Ideal.comap f (I ⊔ J) = Ideal.comap f I ⊔ Ideal.comap f J := by
    intro R S _ _ f hf I J
    ext x
    simp only [Ideal.mem_comap, Submodule.mem_sup]
    constructor
    · intro hx
      obtain ⟨a, haI, b, hbJ, hab⟩ := hx
      obtain ⟨a', rfl⟩ := hf.surjective a
      obtain ⟨b', rfl⟩ := hf.surjective b
      refine ⟨a', haI, b', hbJ, ?_⟩
      apply hf.injective
      rw [map_add, hab]
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨f a, ha, f b, hb, (map_add f a b).symm⟩
  have pullback_ideals : ∀ {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
      {pL : A →+* B} {pR : A →+* C} {qL : B →+* D} {qR : C →+* D},
      CategoryTheory.IsPullback (CommRingCat.ofHom pL) (CommRingCat.ofHom pR)
        (CommRingCat.ofHom qL) (CommRingCat.ofHom qR) →
      (RingHom.ker pL ⊓ RingHom.ker pR = ⊥) ∧
        RingHom.ker (qL.comp pL) = RingHom.ker pL ⊔ RingHom.ker pR := by
    intro A B C D _ _ _ _ pL pR qL qR hpb
    have hstd := RingHom.isPullback_pullback qL qR
    set Ψ : CommRingCat.of (qL.pullback qR) ⟶ CommRingCat.of A :=
      hpb.lift (CommRingCat.ofHom (qL.pullbackFst qR)) (CommRingCat.ofHom (qL.pullbackSnd qR))
        (by ext z; exact RingHom.pullback_comm_sq_apply qL qR z) with hΨdef
    set Φ : CommRingCat.of A ⟶ CommRingCat.of (qL.pullback qR) :=
      hstd.lift (CommRingCat.ofHom pL) (CommRingCat.ofHom pR) hpb.w with hΦdef
    have hΦΨ : Φ ≫ Ψ = 𝟙 _ := by
      rw [hΦdef, hΨdef]
      apply hpb.hom_ext <;> simp [Category.assoc]
    have hΨΦ : Ψ ≫ Φ = 𝟙 _ := by
      rw [hΦdef, hΨdef]
      apply hstd.hom_ext <;> simp [Category.assoc]
    have hΦ1 : ∀ a : A, (Φ.hom a : B × C).1 = pL a := by
      intro a
      rw [hΦdef]
      have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (hstd.lift_fst (CommRingCat.ofHom pL) (CommRingCat.ofHom pR) hpb.w)) a
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
      exact h1
    have hΦ2 : ∀ a : A, (Φ.hom a : B × C).2 = pR a := by
      intro a
      rw [hΦdef]
      have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (hstd.lift_snd (CommRingCat.ofHom pL) (CommRingCat.ofHom pR) hpb.w)) a
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
      exact h1
    have hΨ1 : ∀ z : qL.pullback qR, pL (Ψ.hom z) = z.1.1 := by
      intro z
      rw [hΨdef]
      have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (hpb.lift_fst (CommRingCat.ofHom (qL.pullbackFst qR))
          (CommRingCat.ofHom (qL.pullbackSnd qR))
          (by ext z; exact RingHom.pullback_comm_sq_apply qL qR z))) z
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
      exact h1
    have hΨ2 : ∀ z : qL.pullback qR, pR (Ψ.hom z) = z.1.2 := by
      intro z
      rw [hΨdef]
      have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (hpb.lift_snd (CommRingCat.ofHom (qL.pullbackFst qR))
          (CommRingCat.ofHom (qL.pullbackSnd qR))
          (by ext z; exact RingHom.pullback_comm_sq_apply qL qR z))) z
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
      exact h1
    constructor
    · ext a
      simp only [Submodule.mem_inf, RingHom.mem_ker, Ideal.mem_bot]
      constructor
      · rintro ⟨h1, h2⟩
        have hΦ0 : Φ.hom a = 0 := by
          apply Subtype.ext
          apply Prod.ext
          · simp [hΦ1 a, h1]
          · simp [hΦ2 a, h2]
        have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hΦΨ) a
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
          RingHom.id_apply] at h3
        rw [← h3, hΦ0, map_zero]
      · intro rfl
        exact ⟨map_zero _, map_zero _⟩
    · apply le_antisymm
      · intro x hx
        simp only [RingHom.mem_ker, RingHom.comp_apply] at hx
        have hz : (pL x, (0 : C)) ∈ qL.pullback qR := by
          simp [RingHom.pullback, hx]
        set z : qL.pullback qR := ⟨(pL x, 0), hz⟩ with hz_def
        have hz1 : (z : B × C).1 = pL x := rfl
        have hz2 : (z : B × C).2 = 0 := rfl
        refine Submodule.mem_sup.mpr ⟨x - Ψ.hom z, ?_, Ψ.hom z, ?_, sub_add_cancel x (Ψ.hom z)⟩
        · simp only [RingHom.mem_ker, map_sub, hΨ1 z, hz1, sub_self]
        · simp only [RingHom.mem_ker, hΨ2 z, hz2]
      · apply sup_le
        · intro x hx
          simp only [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
          rw [hx, map_zero]
        · intro x hx
          simp only [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
          have hw := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpb.w) x
          simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hw
          have hw2 : qL (pL x) = qR (pR x) := hw
          rw [hw2, hx, map_zero]
  have appTop_restrict : ∀ {Y : Scheme.{0}} (k : Y ⟶ V) (U : V.Opens),
      (k ∣_ U).appTop.hom =
        (((Scheme.Opens.topIso (k ⁻¹ᵁ U)).commRingCatIsoToRingEquiv.symm.toRingHom).comp
          (k.app U).hom).comp ((Scheme.Opens.topIso U).commRingCatIsoToRingEquiv.toRingHom) := by
    intro Y k U
    have hιU : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := U.ι_image_top
    have hW' : (k ⁻¹ᵁ U).ι ''ᵁ (⊤ : (k ⁻¹ᵁ U).toScheme.Opens) = k ⁻¹ᵁ U :=
      (k ⁻¹ᵁ U).ι_image_top
    have he : (k ⁻¹ᵁ U).ι ''ᵁ (⊤ : (k ⁻¹ᵁ U).toScheme.Opens) = k ⁻¹ᵁ (U.ι ''ᵁ ⊤) :=
      image_morphismRestrict_preimage k U ⊤
    have hX : k ⁻¹ᵁ (U.ι ''ᵁ ⊤) = k ⁻¹ᵁ U := by rw [hιU]
    rw [morphismRestrict_appTop, Scheme.Hom.app_eq k hιU]
    simp only [Category.assoc, ← Y.presheaf.map_comp, ← op_comp, eqToHom_trans]
    rfl
  have key : ∀ {Y : Scheme.{0}} {k : Y ⟶ V} [IsClosedImmersion k],
      RingHom.ker (pullback.fst t k).appTop.hom =
        Ideal.map t'.appTop.hom (RingHom.ker ((k ∣_ U0).appTop.hom)) := by
    intro Y k _
    haveI : IsAffine (k ⁻¹ᵁ U0).toScheme := isAffine_of_isAffineHom (k ∣_ U0)
    letI : Algebra Γ(U0, ⊤) Γ(T, ⊤) := t'.appTop.hom.toAlgebra
    letI : Algebra Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤) := (k ∣_ U0).appTop.hom.toAlgebra
    have hβ : Function.Surjective (algebraMap Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)) := by
      have hβ0 : Function.Surjective ((k ∣_ U0).appTop.hom) :=
        Stacks.Pushout.surjective_appTop_of_isClosedImmersion _
      exact hβ0
    have hB : t' ≫ (U0.toScheme).isoSpec.hom = T.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(U0, ⊤) Γ(T, ⊤))) := by
      have he : CommRingCat.ofHom (algebraMap Γ(U0, ⊤) Γ(T, ⊤)) = t'.appTop := by
        ext x
        rfl
      rw [he]
      exact Scheme.toSpecΓ_naturality t'
    have hA : (k ∣_ U0) ≫ (U0.toScheme).isoSpec.hom =
        ((k ⁻¹ᵁ U0).toScheme).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤))) :=
      Scheme.toSpecΓ_naturality _
    obtain ⟨i, hi1, -⟩ :=
      AlgebraicGeometry.Scheme.Hom.exists_pullback_isoSpec_tensorProduct t' (k ∣_ U0)
        Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤) Γ(T, ⊤) (U0.toScheme).isoSpec T.isoSpec
        ((k ⁻¹ᵁ U0).toScheme).isoSpec hB hA
    have htens : RingHom.ker (pullback.fst t' (k ∣_ U0)).appTop.hom =
        Ideal.map t'.appTop.hom (RingHom.ker ((k ∣_ U0).appTop.hom)) := by
      have hker1 : RingHom.ker (pullback.fst t' (k ∣_ U0)).appTop.hom =
          RingHom.ker (Algebra.TensorProduct.includeRight :
            Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
              Γ(T, ⊤)).toRingHom := by
        ext a
        simp only [RingHom.mem_ker]
        have h1 := DFunLike.congr_fun (congrArg (fun f => f.appTop.hom) hi1) a
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h1
        have h2 : (Scheme.ΓSpecIso (CommRingCat.of
              (TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤) Γ(T, ⊤)))).hom.hom
            (i.inv.appTop.hom ((pullback.fst t' (k ∣_ U0)).appTop.hom a)) =
            (Algebra.TensorProduct.includeRight :
              Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                Γ(T, ⊤)) a := by
          rw [h1]
          have hinv : T.isoSpec.inv.appTop.hom a =
              (Scheme.ΓSpecIso Γ(T, ⊤)).inv.hom a := by
            rw [AlgebraicGeometry.Scheme.isoSpec_inv_appTop]
          simp only [AlgebraicGeometry.Spec.map_appTop, CommRingCat.hom_comp,
            RingHom.comp_apply, CommRingCat.of_carrier]
          rw [hinv]
          simp
        constructor
        · intro ha
          simpa [ha] using h2.symm
        · intro ha
          have hbijΓ : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of
                (TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤) Γ(T, ⊤)))).hom.hom :=
            Function.bijective_iff_has_inverse.mpr
              ⟨(Scheme.ΓSpecIso _).inv.hom, fun x => by simp, fun x => by simp⟩
          have ha' : (Algebra.TensorProduct.includeRight :
                Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                  Γ(T, ⊤)) a = 0 := ha
          have h3 : i.inv.appTop.hom ((pullback.fst t' (k ∣_ U0)).appTop.hom a) = 0 :=
            hbijΓ.injective (by rw [h2, ha', map_zero])
          exact (appTop_bij i).injective (by rw [h3, map_zero])
      have hker2 : RingHom.ker (Algebra.TensorProduct.includeRight :
            Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
              Γ(T, ⊤)).toRingHom =
          Ideal.map t'.appTop.hom (RingHom.ker ((k ∣_ U0).appTop.hom)) := by
        have hcomm : (Algebra.TensorProduct.comm Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
              Γ(T, ⊤)).toRingHom.comp
            (Algebra.TensorProduct.includeRight :
              Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                Γ(T, ⊤)).toRingHom =
            Algebra.TensorProduct.includeLeftRingHom := by
          ext b
          simp
        have hle := Stacks.Algebra.TensorProduct.ker_includeLeftRingHom Γ(U0, ⊤) Γ(T, ⊤)
          Γ((k ⁻¹ᵁ U0).toScheme, ⊤) hβ
        have hker_eq : RingHom.ker (Algebra.TensorProduct.includeRight :
              Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                Γ(T, ⊤)).toRingHom =
            RingHom.ker (Algebra.TensorProduct.includeLeftRingHom :
              Γ(T, ⊤) →+* TensorProduct Γ(U0, ⊤) Γ(T, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)) := by
          ext b
          simp only [RingHom.mem_ker]
          constructor
          · intro hb
            have hb2 : ((Algebra.TensorProduct.comm Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                  Γ(T, ⊤)).toRingHom.comp
                (Algebra.TensorProduct.includeRight :
                  Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                    Γ(T, ⊤)).toRingHom) b = 0 := by
              simp only [RingHom.comp_apply, hb, map_zero]
            rwa [hcomm] at hb2
          · intro hb
            have hb2 : ((Algebra.TensorProduct.comm Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                  Γ(T, ⊤)).toRingHom.comp
                (Algebra.TensorProduct.includeRight :
                  Γ(T, ⊤) →ₐ[Γ(U0, ⊤)] TensorProduct Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                    Γ(T, ⊤)).toRingHom) b = 0 := by
              rwa [hcomm]
            simp only [RingHom.comp_apply] at hb2
            exact (map_eq_zero_iff _
              (Algebra.TensorProduct.comm Γ(U0, ⊤) Γ((k ⁻¹ᵁ U0).toScheme, ⊤)
                Γ(T, ⊤)).injective).mp hb2
        rw [hker_eq]
        exact hle
      rw [hker1, hker2]
    have hpaste : IsPullback (pullback.fst t' (k ∣_ U0))
        (pullback.snd t' (k ∣_ U0) ≫ (k ⁻¹ᵁ U0).ι) t k := by
      rw [ht_eq]
      exact (IsPullback.of_isLimit (pullback.isLimit t' (k ∣_ U0))).paste_vert
        (isPullback_morphismRestrict k U0)
    let e : pullback t' (k ∣_ U0) ≅ pullback t k :=
      { hom := pullback.lift (pullback.fst t' (k ∣_ U0))
          (pullback.snd t' (k ∣_ U0) ≫ (k ⁻¹ᵁ U0).ι) hpaste.w
        inv := hpaste.lift (pullback.fst t k) (pullback.snd t k) pullback.condition
        hom_inv_id := by
          apply hpaste.hom_ext <;> simp [Category.assoc]
        inv_hom_id := by
          apply pullback.hom_ext <;> simp [Category.assoc] }
    have he1 : e.inv ≫ pullback.fst t' (k ∣_ U0) = pullback.fst t k :=
      hpaste.lift_fst (pullback.fst t k) (pullback.snd t k) pullback.condition
    have hker3 : RingHom.ker (pullback.fst t k).appTop.hom =
        RingHom.ker (pullback.fst t' (k ∣_ U0)).appTop.hom := by
      ext a
      simp only [RingHom.mem_ker]
      have hcomp : (pullback.fst t k).appTop.hom a =
          e.inv.appTop.hom ((pullback.fst t' (k ∣_ U0)).appTop.hom a) := by
        rw [← he1]
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hcomp]
      constructor
      · intro ha
        exact (appTop_bij e).injective (by rw [ha, map_zero])
      · intro ha
        rw [ha, map_zero]
    rw [hker3]
    exact htens
  have iso_apply : ∀ {R S : CommRingCat.{0}} (e : R ≅ S) (y : S),
      e.hom.hom (e.inv.hom y) = y := by
    intro R S e y
    have hx := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.inv_hom_id) y
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
      RingHom.id_apply] using hx
  have iso_apply' : ∀ {R S : CommRingCat.{0}} (e : R ≅ S) (x : R),
      e.inv.hom (e.hom.hom x) = x := by
    intro R S e x
    have hx := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.hom_inv_id) x
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
      RingHom.id_apply] using hx
  have htop : Function.Bijective U0.topIso.hom.hom :=
    Function.bijective_iff_has_inverse.mpr
      ⟨U0.topIso.inv.hom, fun x => iso_apply' U0.topIso x, fun x => iso_apply U0.topIso x⟩
  have hkerβ : ∀ {Y : Scheme.{0}} {k : Y ⟶ V},
      RingHom.ker ((k ∣_ U0).appTop.hom) =
        Ideal.comap U0.topIso.hom.hom (RingHom.ker ((k.app U0).hom)) := by
    intro Y k
    have esymm : ((Scheme.Opens.topIso (k ⁻¹ᵁ U0)).commRingCatIsoToRingEquiv).symm.toRingHom =
        (Scheme.Opens.topIso (k ⁻¹ᵁ U0)).inv.hom := rfl
    have etop : U0.topIso.commRingCatIsoToRingEquiv.toRingHom = U0.topIso.hom.hom :=
      CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom _
    ext a
    simp only [RingHom.mem_ker, Ideal.mem_comap, appTop_restrict k U0, RingHom.comp_apply,
      etop, esymm]
    constructor
    · intro ha
      have h2 := congrArg (Scheme.Opens.topIso (k ⁻¹ᵁ U0)).hom.hom ha
      rw [iso_apply, map_zero] at h2
      exact h2
    · intro ha
      rw [ha, map_zero]
  have e_eq : jL ⁻¹ᵁ (iL ⁻¹ᵁ U0) = jR ⁻¹ᵁ (iR ⁻¹ᵁ U0) := by
    have h1 : (jL ≫ iL) ⁻¹ᵁ U0 = jL ⁻¹ᵁ (iL ⁻¹ᵁ U0) := rfl
    have h2 : (jR ≫ iR) ⁻¹ᵁ U0 = jR ⁻¹ᵁ (iR ⁻¹ᵁ U0) := rfl
    rw [← h1, ← h2, h.w]
  have hpb := HodgeAtoms.isPullback_app_of_isPushout h U0 e_eq
  have hpb' : CategoryTheory.IsPullback (CommRingCat.ofHom ((iL.app U0).hom))
      (CommRingCat.ofHom ((iR.app U0).hom)) (CommRingCat.ofHom ((jL.app (iL ⁻¹ᵁ U0)).hom))
      (CommRingCat.ofHom (((jR.app (iR ⁻¹ᵁ U0)) ≫
        VZ.presheaf.map (eqToHom e_eq).op).hom)) := hpb
  have hcompZL : (jL.app (iL ⁻¹ᵁ U0)).hom.comp (iL.app U0).hom =
      ((jL ≫ iL).app U0).hom := by
    ext a
    simp
  have hK : RingHom.ker (((jL ≫ iL).app U0).hom) =
      RingHom.ker ((iL.app U0).hom) ⊔ RingHom.ker ((iR.app U0).hom) := by
    rw [← hcompZL]
    exact (pullback_ideals hpb').2
  have hinf : RingHom.ker ((iL.app U0).hom) ⊓ RingHom.ker ((iR.app U0).hom) = ⊥ :=
    (pullback_ideals hpb').1
  have kerβ_inf : RingHom.ker ((iL ∣_ U0).appTop.hom) ⊓
      RingHom.ker ((iR ∣_ U0).appTop.hom) = ⊥ := by
    ext a
    simp only [Submodule.mem_inf, RingHom.mem_ker, Ideal.mem_bot, hkerβ, Ideal.mem_comap]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : U0.topIso.hom.hom a ∈
          RingHom.ker ((iL.app U0).hom) ⊓ RingHom.ker ((iR.app U0).hom) := ⟨h1, h2⟩
      rw [hinf] at h3
      exact htop.injective (by rw [Ideal.mem_bot.mp h3, map_zero])
    · intro rfl
      exact ⟨by simp, by simp⟩
  have kerβ_sup : RingHom.ker (((jL ≫ iL) ∣_ U0).appTop.hom) =
      RingHom.ker ((iL ∣_ U0).appTop.hom) ⊔ RingHom.ker ((iR ∣_ U0).appTop.hom) := by
    simp only [hkerβ]
    rw [hK]
    exact comap_sup_bij (f := U0.topIso.hom.hom) htop _ _
  letI : Algebra Γ(U0, ⊤) Γ(T, ⊤) := t'.appTop.hom.toAlgebra
  haveI : Module.Flat Γ(U0, ⊤) Γ(T, ⊤) := by
    have h1 := (AlgebraicGeometry.flat_iff t').mp hflat_t' (isAffineOpen_top _)
      (isAffineOpen_top _) le_top
    rw [Stacks.Smooth.appLE_top_top] at h1
    rw [← RingHom.flat_algebraMap_iff]
    exact h1
  have hkerL := key (k := iL)
  have hkerR := key (k := iR)
  have hkerZ := key (k := jL ≫ iL)
  constructor
  · intro a haL haR
    have haL' : a ∈ Ideal.map t'.appTop.hom (RingHom.ker ((iL ∣_ U0).appTop.hom)) := by
      rw [← hkerL]
      exact RingHom.mem_ker.mpr haL
    have haR' : a ∈ Ideal.map t'.appTop.hom (RingHom.ker ((iR ∣_ U0).appTop.hom)) := by
      rw [← hkerR]
      exact RingHom.mem_ker.mpr haR
    have h3 : a ∈ Ideal.map t'.appTop.hom (RingHom.ker ((iL ∣_ U0).appTop.hom)) ⊓
        Ideal.map t'.appTop.hom (RingHom.ker ((iR ∣_ U0).appTop.hom)) := ⟨haL', haR'⟩
    have h4 : Ideal.map t'.appTop.hom
          (RingHom.ker ((iL ∣_ U0).appTop.hom) ⊓ RingHom.ker ((iR ∣_ U0).appTop.hom)) =
        Ideal.map t'.appTop.hom (RingHom.ker ((iL ∣_ U0).appTop.hom)) ⊓
          Ideal.map t'.appTop.hom (RingHom.ker ((iR ∣_ U0).appTop.hom)) :=
      Module.Flat.map_algebraMap_inf _ _
    rw [kerβ_inf, Ideal.map_bot] at h4
    rw [← h4] at h3
    exact Ideal.mem_bot.mp h3
  · intro a haZ
    have haZ' : a ∈ Ideal.map t'.appTop.hom
        (RingHom.ker (((jL ≫ iL) ∣_ U0).appTop.hom)) := by
      rw [← hkerZ]
      exact RingHom.mem_ker.mpr haZ
    rw [kerβ_sup, Ideal.map_sup] at haZ'
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp haZ'
    refine ⟨b, c, hbc.symm, ?_, ?_⟩
    · rw [← hkerL] at hb
      exact RingHom.mem_ker.mp hb
    · rw [← hkerR] at hc
      exact RingHom.mem_ker.mp hc

/-- A function that vanishes on the pullback of a subscheme vanishes on that of a smaller one. -/
theorem gluedGamma_zero_of_comp {V VL VZ T : Scheme.{0}} {j : VZ ⟶ VL} {i : VL ⟶ V} {k : VZ ⟶ V}
    (h : j ≫ i = k) (t : T ⟶ V) (a : Γ(T, ⊤)) (ha : (pullback.fst t i).appTop.hom a = 0) :
    (pullback.fst t k).appTop.hom a = 0 := by
  have e : pullback.fst t k = pullback.lift (pullback.fst t k) (pullback.snd t k ≫ j)
      (by rw [Category.assoc, h, pullback.condition]) ≫ pullback.fst t i := by
    rw [pullback.lift_fst]
  rw [e, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, ha, map_zero]

/-- Functions on an affine scheme map onto the functions on the pullback of a closed subscheme. -/
theorem gluedGamma_surjective {V VL T : Scheme.{0}} {i : VL ⟶ V} [IsClosedImmersion i] (t : T ⟶ V)
    [IsAffine T] : Function.Surjective (pullback.fst t i).appTop.hom :=
  Stacks.Pushout.surjective_appTop_of_isClosedImmersion _

end HodgeAtoms
