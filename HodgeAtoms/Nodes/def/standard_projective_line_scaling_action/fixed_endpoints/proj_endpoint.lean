module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "A" => MvPolynomial (Fin 2) (ULift.{u} ℤ)
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "𝒰" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → A) (fun j => isHomogeneous_X _ j) (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) (ULift.{u} ℤ))).openCover
local notation "q" => (pullback.snd (T).hom (P).hom ≫ π₂)
local notation "𝒱" => (𝒰).pullback₁ q

/-- After projection from the projective line base change to Proj, the scaling morphism fixes each coordinate endpoint. -/
@[blueprint "def.standard_projective_line_scaling_action.fixed_endpoints.proj_endpoint"]
theorem scalingActionEndpoint_fixed_proj (i : Fin 2) :
    ((T ◁ scalingActionEndpoint (B := S) i) ≫ (projectiveLineScalingMorphism (k := k) (index := index))).left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
      (snd T (𝟙_ (Over S)) ≫ scalingActionEndpoint (B := S) i).left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) := by
  classical
  show (T ◁ scalingActionEndpoint (B := S) i).left ≫
      (projectiveLineScalingMorphism (k := k) (index := index)).left ≫ π₂ =
    ((snd T (𝟙_ (Over S)) ≫ scalingActionEndpoint (B := S) i)).left ≫ π₂
  rw [Over.comp_left]
  have hα : (projectiveLineScalingMorphism (k := k) (index := index)).left ≫ π₂ =
    Scheme.Cover.glueMorphisms (𝒱) (scalingActionChartMap (k := k) (index := index))
      (scalingActionChartMap_overlap (k := k) (index := index)) := by
    rw [projectiveLineScalingMorphism]
    exact pullback.lift_snd _ _ _
  rw [hα]
  rw [Over.snd_left, ← Over.whiskerLeft_left_snd]
  set fε : A →+* Γ(S, ⊤) :=
    eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (fun j => if j = i then 1 else 0)
    with hfεdef
  have hfεX : fε (X i) = 1 := by simp [hfεdef]
  have hfε : Ideal.map fε (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hfεX]
    exact Ideal.mem_map_of_mem fε
      (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X _ i))
  have hε : scalingActionEndpoint (B := S) i =
      Over.homMk (pullback.lift (𝟙 S) (Proj.fromOfGlobalSections 𝒜 fε hfε) (terminal.hom_ext _ _))
        (by exact pullback.lift_fst _ _ _) := by
    rw [scalingActionEndpoint]
  have hεsec : (scalingActionEndpoint (B := S) i).left ≫ π₂ =
      Proj.fromOfGlobalSections 𝒜 fε hfε := by
    rw [hε]
    change (pullback.lift (𝟙 S) (Proj.fromOfGlobalSections 𝒜 fε hfε) (terminal.hom_ext _ _)) ≫ π₂ = _
    exact pullback.lift_snd _ _ _
  have hpre0 : Proj.fromOfGlobalSections 𝒜 fε hfε ⁻¹ᵁ Proj.basicOpen 𝒜 (X i) =
      (S).basicOpen (fε (X i)) :=
    Proj.fromOfGlobalSections_preimage_basicOpen (X := S) 𝒜 fε hfε Nat.zero_lt_one
      (isHomogeneous_X _ i)
  have hpre1 : (S).basicOpen (fε (X i)) = ⊤ := by
    rw [hfεX]
    exact Scheme.basicOpen_one S
  have hstep : ((S).basicOpen (fε (X i))).ι ≫ Proj.fromOfGlobalSections 𝒜 fε hfε =
      Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
        (Proj.basicOpen 𝒜 (X i)).ι := by
    apply (cancel_epi (Scheme.isoOfEq S hpre0).hom).mp
    simp only [← Category.assoc, Scheme.isoOfEq_hom_ι,
      ← Proj.fromOfGlobalSections_morphismRestrict (X := S) 𝒜 fε hfε Nat.zero_lt_one
        (isHomogeneous_X _ i), morphismRestrict_ι]
  have hkey : (Scheme.topIso S).hom ≫ Proj.fromOfGlobalSections 𝒜 fε hfε =
      (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
          (Proj.basicOpen 𝒜 (X i)).ι := by
    have hι : ((S).basicOpen (fε (X i))).ι =
        (Scheme.isoOfEq S hpre1).hom ≫ (Scheme.topIso S).hom :=
      (Scheme.isoOfEq_hom_ι S hpre1).symm
    rw [← hstep, hι]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hw : (scalingActionEndpoint (B := S) i).left ≫ π₂ =
      ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
          (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).hom) ≫
        Proj.awayι 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one := by
    have haw : Proj.awayι 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one =
        (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).inv ≫
          (Proj.basicOpen 𝒜 (X i)).ι := rfl
    rw [hεsec, haw]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← hkey]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let fac : S ⟶ (𝒰).X i := (Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
    Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
    (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).hom
  have hfac : (scalingActionEndpoint (B := S) i).left ≫ π₂ = fac ≫ (𝒰).f i := hw
  obtain ⟨l, hl1, hl2⟩ : ∃ l : (T ⊗ 𝟙_ (Over S)).left ⟶ (𝒱).X i,
      l ≫ (𝒱).f i = (T ◁ scalingActionEndpoint (B := S) i).left ∧
      l ≫ (𝒰).pullbackHom q i =
        pullback.snd (T).hom (𝟙_ (Over S)).hom ≫ fac := by
    refine ⟨pullback.lift (T ◁ scalingActionEndpoint (B := S) i).left
      (pullback.snd (T).hom (𝟙_ (Over S)).hom ≫ fac) ?_, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
    have hw2 := Over.whiskerLeft_left_snd (R := T) (scalingActionEndpoint (B := S) i)
    calc (T ◁ scalingActionEndpoint (B := S) i).left ≫ q =
        ((T ◁ scalingActionEndpoint (B := S) i).left ≫ pullback.snd (T).hom (P).hom) ≫ π₂ :=
        (Category.assoc _ _ _).symm
      _ = (pullback.snd (T).hom (𝟙_ (Over S)).hom ≫
            (scalingActionEndpoint (B := S) i).left) ≫ π₂ := by rw [hw2]
      _ = pullback.snd (T).hom (𝟙_ (Over S)).hom ≫
            ((scalingActionEndpoint (B := S) i).left ≫ π₂) := Category.assoc _ _ _
      _ = pullback.snd (T).hom (𝟙_ (Over S)).hom ≫ fac ≫ (𝒰).f i := by
          rw [hfac]
      _ = (pullback.snd (T).hom (𝟙_ (Over S)).hom ≫ fac) ≫ (𝒰).f i :=
        (Category.assoc _ _ _).symm
  have hchart : (𝒱).f i ≫ Scheme.Cover.glueMorphisms 𝒱
      (scalingActionChartMap (k := k) (index := index))
      (scalingActionChartMap_overlap (k := k) (index := index)) =
      scalingActionChartMap (k := k) (index := index) i :=
    Scheme.Cover.ι_glueMorphisms _ _ _ _
  have hstar : l ≫ scalingActionChartMap (k := k) (index := index) i =
      l ≫ (𝒰).pullbackHom q i ≫ (𝒰).f i := by
    classical
    have hchartMap : scalingActionChartMap (k := k) (index := index) i =
        ((𝒱).X i).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i)) ≫
            (𝒰).f i := rfl
    rw [hchartMap]
    let hT := TauCeti.DiagonalizableGroup.groupScheme_X_left k
      (TauCeti.SplitTorus.characterGroup index)
    let tA : HomogeneousLocalization.Away 𝒜 (X i) :=
      HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
        (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))
    let aV : Γ((𝒱).X i, ⊤) :=
      (((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index)
            (if i = 0 then 1 else -1))) 1)))
    let tV : Γ((𝒱).X i, ⊤) :=
      (((𝒰).pullbackHom q i).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA))
    let fV : A →+* Γ((𝒱).X i, ⊤) :=
      eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = i then 1 else aV * tV)
    have hρ : ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ))
        (hp : p ∈ 𝒜 (n • (1 : ℕ))),
        scalingActionChartRingMap (k := k) (index := index) i
          (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) = fV p := by
      intro n p hp
      have hlift : ∀ {R : Type u} [CommRing R]
          (f : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* R) (hf : f (X i) = 1)
          (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)) (hp : p ∈ 𝒜 (n • (1 : ℕ))),
          ((IsLocalization.Away.lift (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)) (g := f) (by simp [hf]) :
            Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)) →+* R).comp
              (algebraMap (HomogeneousLocalization.Away 𝒜 (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))
                (Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))) :
                HomogeneousLocalization.Away 𝒜 (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)) →+*
                  Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))))
              (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) = f p := by
        intro R _ f hf n p hp
        rw [RingHom.comp_apply]
        change IsLocalization.lift _ (Localization.mk p
          (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))) = _
        rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
        simp [hf]
      unfold scalingActionChartRingMap
      exact hlift _ (by simp) n p hp
    have htV : l.appTop.hom tV = 0 := by
      have hne : ∀ a : Fin 2, (1 - a) ≠ a := by decide
      have hf0 : fε (X (1 - i)) = 0 := by simp [hfεdef, hne i]
      have huψ : IsUnit ((((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε) (X i)) :=
        (S).toRingedSpace.isUnit_res_basicOpen (fε (X i))
      have htVdef : tV = ((𝒰).pullbackHom q i).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) := rfl
      have e1 : l.appTop.hom tV =
          (pullback.snd (T).hom (𝟙_ (Over S)).hom ≫ fac).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) := by
        rw [htVdef, ← hl2]
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]; rfl
      have hφ0 : (HomogeneousLocalization.Away.lift 𝒜
            (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
            huψ) tA = 0 := by
        show (HomogeneousLocalization.Away.lift 𝒜
              (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
              huψ)
            (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
              (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))) = 0
        erw [HomogeneousLocalization.Away.lift_mk]
        simp [hf0]
      have hfac0 : fac.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) = 0 := by
        have hnat : (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜
              (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
              huψ))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) =
            (Scheme.ΓSpecIso (CommRingCat.of Γ(S, (S).basicOpen (fε (X i))))).inv.hom
              ((HomogeneousLocalization.Away.lift 𝒜
                (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
                huψ) tA) :=
          by
            have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
                (HomogeneousLocalization.Away.lift 𝒜
                  (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
                  huψ))).symm) tA
            simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h2
        show ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
            Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
            (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).hom).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) = 0
        erw [TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 fε Nat.zero_lt_one
          (isHomogeneous_X _ i)]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.Hom.comp_appTop,
          CommRingCat.hom_comp, RingHom.comp_apply]
        simp [hnat, hφ0]
      have e3 : (pullback.snd (T).hom (𝟙_ (Over S)).hom ≫ fac).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) =
          (pullback.snd (T).hom (𝟙_ (Over S)).hom).appTop.hom
            (fac.appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA)) := by
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]; rfl
      rw [e1, e3, hfac0]
      simp
    have hψf : l.appTop.hom.comp fV =
        eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
          (fun j => if j = i then 1 else l.appTop.hom tV) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [fV]
      · intro j
        by_cases hj : j = i <;> simp [fV, hj, htV]
    have hscale : ∀ {R : Type u} [CommRing R] (c : ULift.{u} ℤ →+* R) (v w : Fin 2 → R)
        (s : R), (∀ j, w j = s * v j) → ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)),
        p.IsHomogeneous n → eval₂Hom c w p = s ^ n * eval₂Hom c v p := by
      intro R _ c v w s hw n p hp
      rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg := hp.degree_eq_sum_deg_support hd
      simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ j, d j = n := by
        rw [hdeg]
        exact (Finset.sum_subset (Finset.subset_univ _) (by simp)).symm
      rw [hsum]
      ring
    have hC : ∀ {R : Type u} [CommRing R] (f g : ULift.{u} ℤ →+* R), f = g := by
      intro R _ f g
      ext ⟨m⟩
      have e : (⟨m⟩ : ULift.{u} ℤ) = ((m : ℤ) : ULift.{u} ℤ) := by
        ext
        simp
      rw [e, map_intCast, map_intCast]
    have hother : ∀ a b : Fin 2, b ≠ a → b = 1 - a := by decide
    let L := Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))
    let cA : ULift.{u} ℤ →+* HomogeneousLocalization.Away 𝒜 (X i) :=
      (Int.castRingHom (HomogeneousLocalization.Away 𝒜 (X i))).comp
        (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom
    have hgen : ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ))
        (hp : p ∈ 𝒜 (n • (1 : ℕ))),
        HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp =
          eval₂Hom cA (fun j => if j = i then 1 else tA) p := by
      intro n p hp
      apply HomogeneousLocalization.val_injective
      let v : HomogeneousLocalization.Away 𝒜 (X i) →+* L := algebraMap _ _
      rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply,
        ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
      change Localization.mk p (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))) = _
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
      have hp' : p.IsHomogeneous n := by simpa using hp
      let e : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* L := algebraMap _ _
      have he : e = eval₂Hom (v.comp cA) (fun j => e (X j)) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [coe_eval₂Hom, eval₂_C]
          exact RingHom.congr_fun (hC (e.comp C) (v.comp cA)) a
        · intro j
          simp
      have hw : ∀ j, e (X j) = e (X i) * v (if j = i then 1 else tA) := by
        intro j
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          rw [hother i j hj]
          change _ = e (X i) * Localization.mk (X (1 - i)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))
          rw [Localization.mk_eq_mk', mul_comm]
          simp only [pow_one]
          exact (IsLocalization.mk'_spec L (X (1 - i)) (⟨X i, 1, by simp⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))).symm
      have key := hscale (v.comp cA) (fun j => v (if j = i then 1 else tA))
        (fun j => e (X j)) (e (X i)) hw n p hp'
      change e p = _
      rw [he, key, mul_comm, map_pow]
    have hφ : ∀ {R : Type u} [CommRing R] (φ : HomogeneousLocalization.Away 𝒜 (X i) →+* R)
        (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)) (hp : p ∈ 𝒜 (n • (1 : ℕ))),
        φ (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) =
          eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
            (fun j => if j = i then 1 else φ tA) p := by
      intro R _ φ n p hp
      rw [hgen n p hp, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom,
        hC (φ.comp cA) ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)]
      congr 2
      funext j
      split_ifs <;> simp
    have hsuff : (l ≫ ((𝒱).X i).toSpecΓ) ≫
        Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i)) =
        l ≫ (𝒰).pullbackHom q i := by
      apply AlgebraicGeometry.ext_to_Spec
      simp only [Scheme.Γ_map_op, Scheme.Hom.comp_appTop]
      erw [← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc,
        Scheme.Γ_map_op]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      obtain ⟨n, p, hp, rfl⟩ :=
        HomogeneousLocalization.Away.mk_surjective 𝒜 (isHomogeneous_X _ i) r
      change l.appTop.hom (scalingActionChartRingMap (k := k) (index := index) i
          (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp)) =
        ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv ≫
          (l ≫ (𝒰).pullbackHom q i).appTop).hom
          (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp)
      rw [hρ n p hp, ← RingHom.comp_apply, hψf, hφ]
      rfl
    calc l ≫ ((𝒱).X i).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i)) ≫
            (𝒰).f i =
        ((l ≫ ((𝒱).X i).toSpecΓ) ≫
          Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i))) ≫
            (𝒰).f i :=
      (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
      _ = (l ≫ (𝒰).pullbackHom q i) ≫ (𝒰).f i := congrArg (· ≫ (𝒰).f i) hsuff
      _ = l ≫ (𝒰).pullbackHom q i ≫ (𝒰).f i := Category.assoc _ _ _
  rw [← hl1]
  calc
    (l ≫ (𝒱).f i) ≫ Scheme.Cover.glueMorphisms 𝒱
        (scalingActionChartMap (k := k) (index := index))
        (scalingActionChartMap_overlap (k := k) (index := index)) =
      l ≫ scalingActionChartMap (k := k) (index := index) i :=
      (Category.assoc _ _ _).trans (congrArg (l ≫ ·) hchart)
    _ = l ≫ (𝒰).pullbackHom q i ≫ (𝒰).f i := hstar
    _ = (l ≫ (𝒱).f i) ≫ q :=
      (congrArg (l ≫ ·) (Scheme.Cover.pullbackHom_map 𝒰 q i)).trans (Category.assoc _ _ _).symm

end HodgeAtoms
