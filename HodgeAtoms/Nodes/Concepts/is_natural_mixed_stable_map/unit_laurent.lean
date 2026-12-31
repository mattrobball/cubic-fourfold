module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial

namespace HodgeAtoms

universe u

/-- If g is constant on units at each field point, then on every affine U over B and for each
unit v on U, g(uv) is represented in u by a Laurent polynomial over Γ(U) whose value under
every field specialization and every nonzero argument equals the specialized g(v). -/
theorem unitOrbit_laurent_on_spec
    {B : Scheme.{u}}
    (g : ∀ (U : Scheme.{u}), (U ⟶ B) → Γ(U, ⊤)ˣ → Γ(U, ⊤)ˣ)
    (nat : ∀ {U V : Scheme.{u}} (f : V ⟶ U) (b : U ⟶ B) (t : Γ(U, ⊤)ˣ),
      g V (f ≫ b) (Units.map f.appTop.hom.toMonoidHom t) =
        Units.map f.appTop.hom.toMonoidHom (g U b t))
    (field : ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ B)
      (t : Γ(Spec (CommRingCat.of K), ⊤)ˣ),
      g _ b t = g _ b 1)
    (U : Scheme.{u}) [IsAffine U] (b : U ⟶ B) (v : Γ(U, ⊤)ˣ) :
    ∃ p : LaurentPolynomial Γ(U, ⊤),
      (∀ t : Γ(U, ⊤)ˣ, (g U b (t * v) : Γ(U, ⊤)) = eval₂ (RingHom.id _) t p) ∧
      ∀ (K : Type u) [Field K] (f : Γ(U, ⊤) →+* K) (t : Kˣ),
        eval₂ f t p = f (g U b v) := by
  let R : Type u := Γ(U, ⊤)
  let L : Type u := LaurentPolynomial R
  let hC : R →+* L := LaurentPolynomial.C
  let fC : Spec (CommRingCat.of L) ⟶ U :=
    Spec.map (CommRingCat.ofHom hC) ≫ U.isoSpec.inv
  let T₀ : Lˣ := (LaurentPolynomial.isUnit_T (R := R) 1).unit
  let T : Γ(Spec (CommRingCat.of L), ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.toMonoidHom T₀
  let vC : Γ(Spec (CommRingCat.of L), ⊤)ˣ :=
    Units.map fC.appTop.hom.toMonoidHom v
  let q : Γ(Spec (CommRingCat.of L), ⊤)ˣ :=
    g (Spec (CommRingCat.of L)) (fC ≫ b) (T * vC)
  let p : L := (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
    (q : Γ(Spec (CommRingCat.of L), ⊤))
  have hInjIso : ∀ (D : Type u) [CommRing D]
      {x y : Γ(Spec (CommRingCat.of D), ⊤)},
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom x =
        (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom y → x = y := by
    intro D _ x y hxy
    let isoD := Scheme.ΓSpecIso (CommRingCat.of D)
    have hinv : ∀ z : Γ(Spec (CommRingCat.of D), ⊤),
        isoD.inv.hom (isoD.hom.hom z) = z := by
      intro z
      simp [isoD]
    calc
      x = isoD.inv.hom (isoD.hom.hom x) := (hinv x).symm
      _ = isoD.inv.hom (isoD.hom.hom y) := by rw [hxy]
      _ = y := hinv y
  have hInvU : ∀ s : R,
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (U.isoSpec.inv.appTop.hom s) = s := by
    intro s
    change (Scheme.ΓSpecIso Γ(U, ⊤)).hom.hom
      (U.isoSpec.inv.appTop.hom s) = s
    rw [Scheme.isoSpec_inv_appTop U]
    simp
  have hApp : ∀ (D : Type u) [CommRing D] (φ : R →+* D) (s : R),
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        ((Spec.map (CommRingCat.ofHom φ) ≫ U.isoSpec.inv).appTop.hom s) = φ s := by
    intro D _ φ s
    have hcompTop : (Spec.map (CommRingCat.ofHom φ) ≫ U.isoSpec.inv).appTop =
        U.isoSpec.inv.appTop ≫ (Spec.map (CommRingCat.ofHom φ)).appTop := rfl
    rw [hcompTop]
    change (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
      ((Spec.map (CommRingCat.ofHom φ)).appTop.hom
        (U.isoSpec.inv.appTop.hom s)) = φ s
    have hnat := congrArg
      (fun k : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of D =>
        k.hom (U.isoSpec.inv.appTop.hom s))
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
    have hnat' : (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        ((Spec.map (CommRingCat.ofHom φ)).appTop.hom
          (U.isoSpec.inv.appTop.hom s)) =
        φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
          (U.isoSpec.inv.appTop.hom s)) := by
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        RingHom.comp_apply] using hnat
    rw [hInvU s] at hnat'
    exact hnat'
  have hMap : ∀ (D : Type u) [CommRing D] (Φ : L →+* D)
      (y : Γ(Spec (CommRingCat.of L), ⊤)),
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        ((Spec.map (CommRingCat.ofHom Φ)).appTop.hom y) =
      Φ ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom y) := by
    intro D _ Φ y
    have hnat := congrArg
      (fun k : Γ(Spec (CommRingCat.of L), ⊤) ⟶ CommRingCat.of D => k.hom y)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ))
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply] using hnat
  have hFf : ∀ (D : Type u) [CommRing D] (Φ : L →+* D),
      Spec.map (CommRingCat.ofHom Φ) ≫ fC =
        Spec.map (CommRingCat.ofHom (Φ.comp hC)) ≫ U.isoSpec.inv := by
    intro D _ Φ
    dsimp only [fC]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hUnitImg : ∀ (D : Type u) [CommRing D] (Φ : L →+* D),
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        ((Units.map (Spec.map (CommRingCat.ofHom Φ)).appTop.hom.toMonoidHom (T * vC) :
          Γ(Spec (CommRingCat.of D), ⊤)ˣ) : Γ(Spec (CommRingCat.of D), ⊤)) =
      Φ (T₀ : L) * (Φ.comp hC) v := by
    intro D _ Φ
    let F := Spec.map (CommRingCat.ofHom Φ)
    have hTmap : (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
        (T : Γ(Spec (CommRingCat.of L), ⊤)) = (T₀ : L) := by
      simp [T]
    have hpushT : (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        (F.appTop.hom (T : Γ(Spec (CommRingCat.of L), ⊤))) = Φ (T₀ : L) := by
      rw [hMap D Φ (T : Γ(Spec (CommRingCat.of L), ⊤)), hTmap]
    have hvmap : (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        (F.appTop.hom (vC : Γ(Spec (CommRingCat.of L), ⊤))) = (Φ.comp hC) v := by
      have h1 : F.appTop.hom (vC : Γ(Spec (CommRingCat.of L), ⊤)) =
          (F ≫ fC).appTop.hom v := rfl
      rw [h1, hFf D Φ]
      exact hApp D (Φ.comp hC) v
    calc
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
          ((Units.map F.appTop.hom.toMonoidHom (T * vC) :
            Γ(Spec (CommRingCat.of D), ⊤)ˣ) : Γ(Spec (CommRingCat.of D), ⊤))
          = (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
              (F.appTop.hom ((T : Γ(Spec (CommRingCat.of L), ⊤)) *
                (vC : Γ(Spec (CommRingCat.of L), ⊤)))) := by
            simp [Units.coe_map, Units.val_mul]
      _ = Φ (T₀ : L) * (Φ.comp hC) v := by
            rw [map_mul, map_mul, hpushT, hvmap]
  have hPush : ∀ (D : Type u) [CommRing D] (Φ : L →+* D),
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        (g (Spec (CommRingCat.of D))
          ((Spec.map (CommRingCat.ofHom Φ)) ≫ (fC ≫ b))
          (Units.map (Spec.map (CommRingCat.ofHom Φ)).appTop.hom.toMonoidHom (T * vC)) :
          Γ(Spec (CommRingCat.of D), ⊤))
      = Φ p := by
    intro D _ Φ
    let F := Spec.map (CommRingCat.ofHom Φ)
    have hnatF := nat F (fC ≫ b) (T * vC)
    have hqimg : (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
        ((Units.map F.appTop.hom.toMonoidHom q :
          Γ(Spec (CommRingCat.of D), ⊤)ˣ) : Γ(Spec (CommRingCat.of D), ⊤)) = Φ p := by
      have h := hMap D Φ (q : Γ(Spec (CommRingCat.of L), ⊤))
      simpa [F, p, Units.coe_map] using h
    have hval := congrArg
      (fun u : Γ(Spec (CommRingCat.of D), ⊤)ˣ =>
        (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom
          (u : Γ(Spec (CommRingCat.of D), ⊤))) hnatF
    simpa [F, Units.coe_map] using hval.trans hqimg
  refine ⟨p, ?_, ?_⟩
  · intro t
    let Φt : L →+* R := LaurentPolynomial.eval₂ (RingHom.id R) t
    have hcompC : Φt.comp hC = RingHom.id R := by
      ext s
      change LaurentPolynomial.eval₂ (RingHom.id R) t
        (LaurentPolynomial.C s) = s
      rw [LaurentPolynomial.eval₂_C]
      rfl
    have hTval : Φt (T₀ : L) = (t : R) := by
      change LaurentPolynomial.eval₂ (RingHom.id R) t
        (LaurentPolynomial.T (1 : ℤ)) = (t : R)
      rw [LaurentPolynomial.eval₂_T]
      simp
    have hFt : Spec.map (CommRingCat.ofHom Φt) ≫ fC = U.isoSpec.inv := by
      rw [hFf (Γ(U, ⊤)) Φt, hcompC]
      change Spec.map (𝟙 (CommRingCat.of R)) ≫ U.isoSpec.inv = U.isoSpec.inv
      rw [Spec.map_id, Category.id_comp]
    have huD : Units.map (Spec.map (CommRingCat.ofHom Φt)).appTop.hom.toMonoidHom (T * vC) =
        Units.map U.isoSpec.inv.appTop.hom.toMonoidHom (t * v) := by
      apply Units.ext
      apply hInjIso (Γ(U, ⊤))
      have h1 := hUnitImg (Γ(U, ⊤)) Φt
      have hR : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
          ((Units.map U.isoSpec.inv.appTop.hom.toMonoidHom (t * v) :
            Γ(Spec (CommRingCat.of R), ⊤)ˣ) : Γ(Spec (CommRingCat.of R), ⊤)) =
          (t * v : R) := by
        simp [Units.coe_map, Units.val_mul, map_mul, hInvU]
      rw [h1, hR, hTval, hcompC]
      simp
    have hpush_t := hPush (Γ(U, ⊤)) Φt
    rw [← Category.assoc, hFt, huD] at hpush_t
    have hnatι : g (Spec Γ(U, ⊤)) (U.isoSpec.inv ≫ b)
        (Units.map U.isoSpec.inv.appTop.hom.toMonoidHom (t * v)) =
        Units.map U.isoSpec.inv.appTop.hom.toMonoidHom (g U b (t * v)) :=
      nat U.isoSpec.inv b (t * v)
    have hnatι_img := congrArg
      (fun u : Γ(Spec (CommRingCat.of R), ⊤)ˣ =>
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
          (u : Γ(Spec (CommRingCat.of R), ⊤))) hnatι
    have hR : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((Units.map U.isoSpec.inv.appTop.hom.toMonoidHom (g U b (t * v)) :
          Γ(Spec (CommRingCat.of R), ⊤)ˣ) : Γ(Spec (CommRingCat.of R), ⊤)) =
        (g U b (t * v) : Γ(U, ⊤)) := by
      simpa [R, Units.coe_map] using hInvU (g U b (t * v) : R)
    rw [← hR, ← hnatι_img]
    exact hpush_t
  · intro K _ f t
    let ΦK : L →+* K := LaurentPolynomial.eval₂ f t
    have hcompC : ΦK.comp hC = f := by
      ext s
      change LaurentPolynomial.eval₂ f t (LaurentPolynomial.C s) = f s
      rw [LaurentPolynomial.eval₂_C]
    have hTval : ΦK (T₀ : L) = (t : K) := by
      change LaurentPolynomial.eval₂ f t (LaurentPolynomial.T (1 : ℤ)) = (t : K)
      rw [LaurentPolynomial.eval₂_T]
      simp
    let fSpec : Spec (CommRingCat.of K) ⟶ U :=
      Spec.map (CommRingCat.ofHom f) ≫ U.isoSpec.inv
    have hFK : Spec.map (CommRingCat.ofHom ΦK) ≫ fC = fSpec := by
      rw [hFf K ΦK, hcompC]
    have hpushK := hPush K ΦK
    rw [← Category.assoc, hFK] at hpushK
    let uK : Γ(Spec (CommRingCat.of K), ⊤)ˣ :=
      Units.map (Spec.map (CommRingCat.ofHom ΦK)).appTop.hom.toMonoidHom (T * vC)
    let uV : Γ(Spec (CommRingCat.of K), ⊤)ˣ :=
      Units.map fSpec.appTop.hom.toMonoidHom v
    have hEqUnits : g (Spec (CommRingCat.of K)) (fSpec ≫ b) uK =
        g (Spec (CommRingCat.of K)) (fSpec ≫ b) uV := by
      have h1 := field K (fSpec ≫ b) uK
      have h2 := field K (fSpec ≫ b) uV
      exact h1.trans h2.symm
    have hEqImg := congrArg
      (fun u : Γ(Spec (CommRingCat.of K), ⊤)ˣ =>
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
          (u : Γ(Spec (CommRingCat.of K), ⊤))) hEqUnits
    have hnatK := nat fSpec b v
    have hnatKImg := congrArg
      (fun u : Γ(Spec (CommRingCat.of K), ⊤)ˣ =>
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
          (u : Γ(Spec (CommRingCat.of K), ⊤))) hnatK
    have hR : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Units.map fSpec.appTop.hom.toMonoidHom (g U b v) :
          Γ(Spec (CommRingCat.of K), ⊤)ˣ) : Γ(Spec (CommRingCat.of K), ⊤)) =
        f (g U b v) := by
      simpa [fSpec, Units.coe_map] using hApp K f (g U b v)
    have hchain : ΦK p = f (g U b v) := by
      rw [← hpushK, hEqImg, hnatKImg, hR]
    simpa [ΦK] using hchain

end HodgeAtoms
