module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Restrict

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Ideal.extendedReesAlgebra
open scoped LaurentPolynomial

namespace HodgeAtoms

universe u

/-- A morphism is an isomorphism over an open `U` if some open immersion `i` into the source has
image the preimage of `U`, and `i` followed by the morphism is an open immersion with image `U`. -/
private theorem isIso_morphismRestrict_of_chart {X Y Z : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (i : Z ⟶ X) [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
    (hi : i.opensRange = f ⁻¹ᵁ U) (hif : (i ≫ f).opensRange = U) : IsIso (f ∣_ U) := by
  let e := IsOpenImmersion.isoOfRangeEq i (f ⁻¹ᵁ U).ι (by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun V : X.Opens => (V : Set X)) hi)
  let e' := IsOpenImmersion.isoOfRangeEq (i ≫ f) U.ι (by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun V : Y.Opens => (V : Set Y)) hif)
  have h : e.hom ≫ (f ∣_ U) = e'.hom := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [(Iso.eq_inv_comp e).2 h]
  infer_instance

/-- The spectrum of the extended Rees algebra of `J` maps isomorphically onto the affine line away
from `t = 0`. -/
private theorem isIso_extendedRees_restrict (R : CommRingCat.{u}) (J : Ideal R)
    (m : Spec (CommRingCat.of J.extendedReesAlgebra) ⟶ 𝔸(PUnit.{u + 1}; Spec R))
    (hbase : m ≫ (𝔸(PUnit.{u + 1}; Spec R) ↘ Spec R) =
      Spec.map (CommRingCat.ofHom (algebraMap R J.extendedReesAlgebra)))
    (hcoord : m.appTop (AffineSpace.coord (Spec R) PUnit.unit) =
      (Scheme.ΓSpecIso (CommRingCat.of J.extendedReesAlgebra)).inv (tInv J)) :
    IsIso (m ∣_ (𝔸(PUnit.{u + 1}; Spec R)).basicOpen (AffineSpace.coord (Spec R) PUnit.unit)) := by
  let g : MvPolynomial PUnit.{u + 1} R →+* J.extendedReesAlgebra :=
    MvPolynomial.eval₂Hom (algebraMap R J.extendedReesAlgebra) (fun _ => tInv J)
  let h : MvPolynomial PUnit.{u + 1} R →+* R[T;T⁻¹] :=
    (algebraMap J.extendedReesAlgebra R[T;T⁻¹]).comp g
  have hm : m = Spec.map (CommRingCat.ofHom g) ≫ (AffineSpace.SpecIso PUnit.{u + 1} R).inv := by
    refine AffineSpace.hom_ext ?_ fun k => ?_
    · rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, hbase]
      congr 1
      ext r : 2
      exact (MvPolynomial.eval₂Hom_C _ _ r).symm
    · rw [hcoord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.SpecIso_inv_appTop_coord]
      have hn := congrArg (fun a => a.hom (MvPolynomial.X k))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g))
      refine Eq.trans (congrArg _ ?_) hn
      exact (MvPolynomial.eval₂Hom_X' (algebraMap (R : Type u) J.extendedReesAlgebra)
        (fun _ => tInv J) k).symm
  let e := MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1}
  have hX : h (MvPolynomial.X PUnit.unit) = LaurentPolynomial.T (-1) := by
    change ((g (MvPolynomial.X PUnit.unit) : J.extendedReesAlgebra) : R[T;T⁻¹]) = _
    rw [show g (MvPolynomial.X PUnit.unit) = tInv J from MvPolynomial.eval₂Hom_X' _ _ _]
    exact coe_tInv J
  have hh : h = (LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom.comp
      (Polynomial.toLaurent.comp e.toRingEquiv.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · change ((g (MvPolynomial.C r) : J.extendedReesAlgebra) : R[T;T⁻¹]) = _
      rw [show g (MvPolynomial.C r) = algebraMap R J.extendedReesAlgebra r from
        MvPolynomial.eval₂Hom_C _ _ _]
      change LaurentPolynomial.C r =
        LaurentPolynomial.invert (Polynomial.toLaurent (e (MvPolynomial.C r)))
      rw [show e (MvPolynomial.C r) = Polynomial.C r from e.commutes r,
        Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    · refine hX.trans ?_
      change _ = LaurentPolynomial.invert (Polynomial.toLaurent (e (MvPolynomial.X k)))
      rw [show e (MvPolynomial.X k) = Polynomial.X by simp [e], Polynomial.toLaurent_X,
        LaurentPolynomial.invert_T]
  let : Algebra (MvPolynomial PUnit.{u + 1} R) R[T;T⁻¹] := h.toAlgebra
  have : IsLocalization.Away (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} R)
      R[T;T⁻¹] := by
    refine IsLocalization.Away.mk _ ?_ (fun z => ?_) (fun a b hab => ?_)
    · change IsUnit (h (MvPolynomial.X PUnit.unit))
      rw [hX]
      exact LaurentPolynomial.isUnit_T _
    · obtain ⟨n, q, hq⟩ := (LaurentPolynomial.invert (R := R) z).exists_T_pow
      refine ⟨n, e.symm q, ?_⟩
      change z * h (MvPolynomial.X PUnit.unit) ^ n = h (e.symm q)
      have h2 : h (e.symm q) = LaurentPolynomial.invert (Polynomial.toLaurent q) := by
        rw [hh]
        exact congrArg (fun p => LaurentPolynomial.invert (Polynomial.toLaurent p))
          (e.apply_symm_apply q)
      rw [h2, hq, map_mul, LaurentPolynomial.involutive_invert z, LaurentPolynomial.invert_T,
        hX, LaurentPolynomial.T_pow, mul_neg_one]
    · refine ⟨0, ?_⟩
      have hinj : Function.Injective h := by
        rw [hh]
        exact (LaurentPolynomial.invert (R := R)).injective.comp
          (Polynomial.toLaurent_injective.comp e.injective)
      rw [hinj hab]
  have : IsLocalization.Away (tInv J) R[T;T⁻¹] := by
    refine IsLocalization.Away.mk _ ?_ (fun z => ?_) (fun a b hab => ?_)
    · change IsUnit ((tInv J : J.extendedReesAlgebra) : R[T;T⁻¹])
      rw [coe_tInv]
      exact LaurentPolynomial.isUnit_T _
    · obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj
        (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} R) z
      refine ⟨n, g p, ?_⟩
      change z * ((tInv J : J.extendedReesAlgebra) : R[T;T⁻¹]) ^ n = h p
      rw [coe_tInv, ← hX]
      exact hp
    · exact ⟨0, by rw [Subtype.ext hab]⟩
  let i : Spec (CommRingCat.of R[T;T⁻¹]) ⟶ Spec (CommRingCat.of J.extendedReesAlgebra) :=
    Spec.map (CommRingCat.ofHom (algebraMap J.extendedReesAlgebra R[T;T⁻¹]))
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization (tInv J)
  have hih : i ≫ m = Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial PUnit.{u + 1} R) R[T;T⁻¹])) ≫
      (AffineSpace.SpecIso PUnit.{u + 1} R).inv := by
    rw [hm, ← Category.assoc, ← Spec.map_comp]
    rfl
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial PUnit.{u + 1} R) R[T;T⁻¹]))) :=
    IsOpenImmersion.of_isLocalization (MvPolynomial.X PUnit.unit)
  have : IsOpenImmersion (i ≫ m) := by rw [hih]; infer_instance
  have hpre : (AffineSpace.SpecIso PUnit.{u + 1} R).inv ⁻¹ᵁ
      (𝔸(PUnit.{u + 1}; Spec R)).basicOpen (AffineSpace.coord (Spec R) PUnit.unit) =
      PrimeSpectrum.basicOpen (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} R) := by
    rw [Scheme.preimage_basicOpen_top, AffineSpace.SpecIso_inv_appTop_coord]
    exact basicOpen_eq_of_affine _
  have hpre' : m ⁻¹ᵁ
      (𝔸(PUnit.{u + 1}; Spec R)).basicOpen (AffineSpace.coord (Spec R) PUnit.unit) =
      PrimeSpectrum.basicOpen (tInv J) := by
    rw [Scheme.preimage_basicOpen_top, hcoord]
    exact basicOpen_eq_of_affine _
  refine isIso_morphismRestrict_of_chart m _ i ?_ ?_
  · rw [hpre']
    ext1
    exact PrimeSpectrum.localization_away_comap_range R[T;T⁻¹] (tInv J)
  · let s := AffineSpace.SpecIso PUnit.{u + 1} R
    let t := Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial PUnit.{u + 1} R) R[T;T⁻¹]))
    have ht : t.opensRange =
        PrimeSpectrum.basicOpen (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} R) := by
      ext1
      exact PrimeSpectrum.localization_away_comap_range R[T;T⁻¹]
        (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} R)
    have htop : s.inv.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso _
    calc (i ≫ m).opensRange = (t ≫ s.inv).opensRange := by
            congr 1
          _ = s.inv ''ᵁ t.opensRange := Scheme.Hom.opensRange_comp _ _
          _ = s.inv ''ᵁ s.inv ⁻¹ᵁ (𝔸(PUnit.{u + 1}; Spec R)).basicOpen
              (AffineSpace.coord (Spec R) PUnit.unit) := by rw [ht, hpre]
          _ = _ := by
            rw [Scheme.Hom.image_preimage_eq_opensRange_inf, htop, top_inf_eq]

/-- Away from `t = 0` the deformation space is the affine line: the map to `𝔸¹_T` is an
isomorphism over the open where the coordinate is invertible. -/
private theorem isIso_deformationSpace_restrict {T : Scheme.{u}} (I : T.IdealSheafData) :
    IsIso ((Scheme.IdealSheafData.deformationSpace I).hom ∣_
      (𝔸(PUnit.{u + 1}; T)).basicOpen (AffineSpace.coord T PUnit.unit)) := by
  let d := Scheme.IdealSheafData.deformationSpace I
  let O := (𝔸(PUnit.{u + 1}; T)).basicOpen (AffineSpace.coord T PUnit.unit)
  let j (W : T.affineOpens) : 𝔸(PUnit.{u + 1}; Spec Γ(T, W.1)) ⟶ 𝔸(PUnit.{u + 1}; T) :=
    AffineSpace.map PUnit.{u + 1} W.2.fromSpec
  have hj (W : T.affineOpens) : IsOpenImmersion (j W) := by
    have := W.2.isOpenImmersion_fromSpec
    exact MorphismProperty.of_isPullback
      (AffineSpace.isPullback_map (n := PUnit.{u + 1}) W.2.fromSpec).flip this
  let k (W : T.affineOpens) : (j W ⁻¹ᵁ O : Scheme) ⟶ (O : Scheme) := j W ∣_ O
  have hk (W : T.affineOpens) : IsOpenImmersion (k W) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict (j W) O).flip (hj W)
  have hcov : ∀ x : (O : Scheme), ∃ W : T.affineOpens, x ∈ Set.range (k W) := by
    intro x
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := T) (x := (𝔸(PUnit.{u + 1}; T) ↘ T) (O.ι x)) (U := ⊤) trivial
    let W : T.affineOpens := ⟨U, hU⟩
    refine ⟨W, ?_⟩
    have hx : (𝔸(PUnit.{u + 1}; T) ↘ T) (O.ι x) ∈ Set.range W.2.fromSpec := by
      rw [W.2.range_fromSpec]
      exact hxU
    obtain ⟨p, hp⟩ := hx
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback
      (AffineSpace.isPullback_map (n := PUnit.{u + 1}) W.2.fromSpec) (O.ι x) p hp.symm
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_morphismRestrict (j W) O) x y hy.symm
    exact ⟨z, hz⟩
  have key (W : T.affineOpens) : IsIso (pullback.snd (d.hom ∣_ O) (k W)) := by
    obtain ⟨c, hc, hcoord⟩ := Scheme.IdealSheafData.exists_deformationSpace_chart I W
    let E := CommRingCat.of ↥(I.ideal W).extendedReesAlgebra
    let g : MvPolynomial PUnit.{u + 1} Γ(T, W.1) →+* E :=
      MvPolynomial.eval₂Hom (algebraMap Γ(T, W.1) (I.ideal W).extendedReesAlgebra)
        (fun _ => tInv (I.ideal W))
    let m : Spec E ⟶ 𝔸(PUnit.{u + 1}; Spec Γ(T, W.1)) :=
      Spec.map (CommRingCat.ofHom g) ≫ (AffineSpace.SpecIso PUnit.{u + 1} Γ(T, W.1)).inv
    have hbase : m ≫ (𝔸(PUnit.{u + 1}; Spec Γ(T, W.1)) ↘ Spec Γ(T, W.1)) =
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(T, W.1) (I.ideal W).extendedReesAlgebra)) := by
      rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
      congr 1
      ext r : 2
      exact MvPolynomial.eval₂Hom_C _ _ r
    have hmc : m.appTop (AffineSpace.coord (Spec Γ(T, W.1)) PUnit.unit) =
        (Scheme.ΓSpecIso E).inv (tInv (I.ideal W)) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord]
      have hn := congrArg (fun a => a.hom (MvPolynomial.X PUnit.unit))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g))
      refine hn.symm.trans (congrArg (Scheme.ΓSpecIso E).inv.hom ?_)
      exact MvPolynomial.eval₂Hom_X' (algebraMap Γ(T, W.1) (I.ideal W).extendedReesAlgebra)
        (fun _ => tInv (I.ideal W)) PUnit.unit
    have hsq : IsPullback c m d.hom (j W) := by
      have hw : c ≫ d.hom = m ≫ j W := by
        refine AffineSpace.hom_ext ?_ fun i => ?_
        · rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc m, hbase]
          exact hc.w
        · rw [hcoord i, Scheme.Hom.comp_appTop m, CommRingCat.comp_apply,
            AffineSpace.map_appTop_coord]
          exact hmc.symm
      refine IsPullback.of_bot ?_ hw
        (AffineSpace.isPullback_map (n := PUnit.{u + 1}) W.2.fromSpec)
      rw [hbase]
      exact hc
    have hiso : IsIso (m ∣_ (j W ⁻¹ᵁ O)) := by
      have hO : j W ⁻¹ᵁ O = (𝔸(PUnit.{u + 1}; Spec Γ(T, W.1))).basicOpen
          (AffineSpace.coord (Spec Γ(T, W.1)) PUnit.unit) := by
        refine (Scheme.preimage_basicOpen_top _ _).trans (congrArg _ ?_)
        exact AffineSpace.map_appTop_coord _ _
      rw [hO]
      exact isIso_extendedRees_restrict _ _ m hbase hmc
    have hpm : IsPullback ((m ⁻¹ᵁ (j W ⁻¹ᵁ O)).ι ≫ c) (m ∣_ (j W ⁻¹ᵁ O)) d.hom
        ((j W ⁻¹ᵁ O).ι ≫ j W) :=
      (isPullback_morphismRestrict m (j W ⁻¹ᵁ O)).flip.paste_horiz hsq
    have hd := (isPullback_morphismRestrict d.hom O).flip
    have hkι : k W ≫ O.ι = (j W ⁻¹ᵁ O).ι ≫ j W := morphismRestrict_ι _ _
    have hw : ((m ⁻¹ᵁ (j W ⁻¹ᵁ O)).ι ≫ c) ≫ d.hom = (m ∣_ (j W ⁻¹ᵁ O) ≫ k W) ≫ O.ι := by
      rw [Category.assoc (m ∣_ (j W ⁻¹ᵁ O)), hkι]
      exact hpm.w
    have hleft : IsPullback (hd.lift _ _ hw) (m ∣_ (j W ⁻¹ᵁ O)) (d.hom ∣_ O) (k W) := by
      refine IsPullback.of_right ?_ (hd.lift_snd _ _ hw) hd
      rw [hd.lift_fst, hkι]
      exact hpm
    have : pullback.snd (d.hom ∣_ O) (k W) = hleft.isoPullback.inv ≫ (m ∣_ (j W ⁻¹ᵁ O)) := by
      rw [Iso.eq_inv_comp, hleft.isoPullback_hom_snd]
    rw [this]
    infer_instance
  have : IsZariskiLocalAtTarget (MorphismProperty.isomorphisms Scheme.{u}) := inferInstance
  let 𝒰 : (O : Scheme).OpenCover :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) T.affineOpens _ k
      (fun x => ⟨(hcov x).choose, (hcov x).choose_spec⟩) hk
  exact (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒰).2
    key

/-- Away from the zero fibre the deformation space over `T` is the product of `T` with the affine
line of `B` away from `t = 0`: the square with the projection to `T` and the parameter is a
pullback over `B`. -/
@[blueprint "deformation_space_open_part_product"]
theorem isPullback_deformationSpace_openPart {B T : Scheme.{u}} (f : T ⟶ B)
    (I : T.IdealSheafData) :
    let d := Scheme.IdealSheafData.deformationSpace I
    let π := d.hom ≫ AffineSpace.map PUnit.{u + 1} f
    let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
    IsPullback ((π ⁻¹ᵁ G).ι ≫ d.hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) (π ∣_ G) f
      (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)) := by
  intro d π G
  let p := AffineSpace.map PUnit.{u + 1} f
  have hO : p ⁻¹ᵁ G = (𝔸(PUnit.{u + 1}; T)).basicOpen (AffineSpace.coord T PUnit.unit) := by
    refine (Scheme.preimage_basicOpen_top _ _).trans (congrArg _ ?_)
    exact AffineSpace.map_appTop_coord _ _
  have hiso : IsIso (d.hom ∣_ (p ⁻¹ᵁ G)) := by
    rw [hO]
    exact isIso_deformationSpace_restrict I
  have hp : IsPullback ((p ⁻¹ᵁ G).ι ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) (p ∣_ G) f
      (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)) :=
    (isPullback_morphismRestrict p G).flip.paste_horiz (AffineSpace.isPullback_map f).flip
  have hs : IsPullback (d.hom ∣_ (p ⁻¹ᵁ G)) (d.hom ∣_ (p ⁻¹ᵁ G) ≫ p ∣_ G) (p ∣_ G) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have h := hs.paste_horiz hp
  rw [Category.id_comp, ← Category.assoc, morphismRestrict_ι, Category.assoc, ← morphismRestrict_comp] at h
  exact h

end HodgeAtoms
