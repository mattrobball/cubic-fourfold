module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.map
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import TauCeti.Algebra.Polynomial.Laurent.Basic

public noncomputable section

open scoped Classical RightActions

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A complex-algebra automorphism of the cohomology ring acts on the cohomological center
Chern-Gaussian series by acting coefficientwise on its Laurent input, provided it fixes the
central Chern classes. -/
theorem cohomologicalCenterChernGaussian_map (F : Type) [TopologicalSpace F]
    (σ : OrdinaryCohomologyRing F ℂ ≃ₐ[ℂ] OrdinaryCohomologyRing F ℂ)
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (hch : ∀ i, AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom (ch i).1 = (ch i).1)
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
        ((cohomologicalCenterChernGaussian F r hr j ch f).coeff k) =
      (cohomologicalCenterChernGaussian F r hr j ch
        (f.map (AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom))).coeff k := by
  let B := OrdinaryCohomologyRing F ℂ
  let A := LaurentPolynomial B
  let s : A →+* A := AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
  let sInv : A →+* A := AddMonoidAlgebra.mapRingHom ℤ σ.symm.toAlgHom.toRingHom
  have hσ_inv : σ.toAlgHom.toRingHom.comp σ.symm.toAlgHom.toRingHom = RingHom.id B := by
    apply RingHom.ext
    intro x
    change σ (σ.symm x) = x
    exact σ.apply_symm_apply x
  have hcomp : s.comp sInv = RingHom.id A := by
    dsimp only [s, sInv]
    rw [← AddMonoidAlgebra.mapRingHom_comp, hσ_inv, AddMonoidAlgebra.mapRingHom_id]
  have hsInv : ∀ b : A, s (sInv b) = b := by
    intro b
    have h := congrArg (fun φ : A →+* A => φ b) hcomp
    simpa using h
  have hsC (b : B) :
      s (LaurentPolynomial.C b) = LaurentPolynomial.C (σ.toAlgHom.toRingHom b) := by
    dsimp only [s]
    change AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
      (AddMonoidAlgebra.single (0 : ℤ) b) =
        AddMonoidAlgebra.single (0 : ℤ) (σ.toAlgHom.toRingHom b)
    rw [AddMonoidAlgebra.mapRingHom_single]
  have hs_algebraMap (c : ℂ) :
      s (algebraMap ℂ (LaurentPolynomial B) c) = algebraMap ℂ (LaurentPolynomial B) c := by
    rw [LaurentPolynomial.algebraMap_apply]
    rw [hsC (algebraMap ℂ B c)]
    have hc : σ.toAlgHom.toRingHom (algebraMap ℂ B c) = algebraMap ℂ B c := by
      change σ (algebraMap ℂ B c) = algebraMap ℂ B c
      exact σ.commutes c
    rw [hc]
  let R : Type := ↥(Subalgebra.center ℂ A)
  let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  letI left : Module R A := Module.compHom A scalar
  letI right : Module Rᵐᵒᵖ A :=
    Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let u : Aˣ := LaurentPolynomial.genericUnit B
  let z : Rˣ :=
    ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  let E := TrivSqZeroExt R A
  letI commRingE : CommRing E := @TrivSqZeroExt.commRing R A _ _ left right symmetric
  letI semiringE : Semiring E := commRingE.toSemiring
  letI monoidE : Monoid E := commRingE.toMonoid
  let incl : R →+* E := @TrivSqZeroExt.inlHom R A _ _ left right
  letI algR : Algebra ℂ R := @Subalgebra.algebra ℂ A _ _ _ (Subalgebra.center ℂ A)
  letI algC : @Algebra ℂ E _ commRingE.toSemiring :=
    @RingHom.toAlgebra ℂ E _ commRingE.toCommSemiring
      (@RingHom.comp ℂ R E _ _ commRingE.toNonAssocSemiring incl
        (@algebraMap ℂ R _ _ algR))
  letI algQ : @Algebra ℚ E _ commRingE.toSemiring :=
    @RingHom.toAlgebra ℚ E _ commRingE.toCommSemiring
      (@RingHom.comp ℚ ℂ E _ _ commRingE.toNonAssocSemiring
        (@algebraMap ℂ E _ commRingE.toSemiring algC) (@algebraMap ℚ ℂ _ _ _))
  letI tower : @IsScalarTower ℚ ℂ E _
      (@Algebra.toSMul ℂ E _ commRingE.toSemiring algC)
      (@Algebra.toSMul ℚ E _ commRingE.toSemiring algQ) :=
    @IsScalarTower.of_algebraMap_eq' ℚ ℂ E _ _ commRingE.toSemiring _ algC algQ rfl
  let sZ : R →+* R :=
    { toFun := fun x => ⟨s x.1, by
        rw [Subalgebra.mem_center_iff]
        intro b
        calc
          b * s x.1 = s (sInv b) * s x.1 := by rw [hsInv]
          _ = s (sInv b * x.1) := by rw [map_mul]
          _ = s (x.1 * sInv b) := by
              rw [Subalgebra.mem_center_iff.mp x.2 (sInv b)]
          _ = s x.1 * s (sInv b) := by rw [map_mul]
          _ = s x.1 * b := by rw [hsInv]
      ⟩
      map_one' := Subtype.ext (map_one s)
      map_mul' := fun x y => Subtype.ext (map_mul s x.1 y.1)
      map_zero' := Subtype.ext (map_zero s)
      map_add' := fun x y => Subtype.ext (map_add s x.1 y.1) }
  have hsZ_algebraMap (c : ℂ) : sZ (algebraMap ℂ R c) = algebraMap ℂ R c := by
    apply Subtype.ext
    change s (algebraMap ℂ A c) = algebraMap ℂ A c
    exact hs_algebraMap c
  have hsZ_ch (i : Fin r) : sZ (ch i) = ch i := by
    apply Subtype.ext
    exact hch i
  have hs_genericUnit : s (LaurentPolynomial.genericUnit B : A) =
      (LaurentPolynomial.genericUnit B : A) := by
    rw [LaurentPolynomial.genericUnit_val]
    change AddMonoidAlgebra.mapRingHom ℤ σ.toAlgHom.toRingHom
      (AddMonoidAlgebra.single (1 : ℤ) (1 : B)) =
        AddMonoidAlgebra.single (1 : ℤ) (1 : B)
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  have hsz : sZ (z : R) = (z : R) := by
    apply Subtype.ext
    change s (LaurentPolynomial.genericUnit B : A) =
      (LaurentPolynomial.genericUnit B : A)
    exact hs_genericUnit
  have hscalar (x : R) : s (scalar x) = scalar (sZ x) := rfl
  have hsmul_left (x : R) (a : A) : s (x •> a) = sZ x •> s a := by
    show s (scalar x • a) = scalar (sZ x) • s a
    rw [smul_eq_mul, smul_eq_mul, map_mul, hscalar x]
  have hsmul_right (x : R) (a : A) : s (a <• x) = s a <• sZ x := by
    show s (scalar x • a) = scalar (sZ x) • s a
    rw [smul_eq_mul, smul_eq_mul, map_mul, hscalar x]
  let ΦFun : E → E := fun x => (sZ x.1, s x.2)
  have hΦ_add (x y : E) : ΦFun (x + y) = ΦFun x + ΦFun y := by
    apply TrivSqZeroExt.ext
    · change sZ (x.1 + y.1) = sZ x.1 + sZ y.1
      exact map_add sZ x.1 y.1
    · change s (x.2 + y.2) = s x.2 + s y.2
      exact map_add s x.2 y.2
  have hΦ_mul (x y : E) : ΦFun (x * y) = ΦFun x * ΦFun y := by
    apply TrivSqZeroExt.ext
    · change sZ (x.1 * y.1) = sZ x.1 * sZ y.1
      exact map_mul sZ x.1 y.1
    · change s (TrivSqZeroExt.snd (x * y)) =
        TrivSqZeroExt.snd (ΦFun x * ΦFun y)
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul]
      change s (x.1 •> y.2 + x.2 <• y.1) =
        sZ x.1 •> s y.2 + s x.2 <• sZ y.1
      rw [map_add, hsmul_left x.1 y.2, hsmul_right y.1 x.2]
  have hΦ_one : ΦFun 1 = 1 := by
    apply TrivSqZeroExt.ext
    · change sZ 1 = 1
      exact map_one sZ
    · change s (0 : A) = 0
      exact map_zero s
  have hΦ_zero : ΦFun 0 = 0 := by
    apply TrivSqZeroExt.ext
    · change sZ (0 : R) = 0
      exact map_zero sZ
    · change s (0 : A) = 0
      exact map_zero s
  have hΦ_commutes (c : ℂ) : ΦFun (algebraMap ℂ E c) = algebraMap ℂ E c := by
    have hmap : algebraMap ℂ E = incl.comp (algebraMap ℂ R) :=
      RingHom.algebraMap_toAlgebra _
    rw [hmap, RingHom.comp_apply]
    change ΦFun (incl (algebraMap ℂ R c)) = incl (algebraMap ℂ R c)
    rw [show incl (algebraMap ℂ R c) = TrivSqZeroExt.inl (algebraMap ℂ R c) from
      TrivSqZeroExt.inlHom_apply R A (algebraMap ℂ R c)]
    change (sZ (algebraMap ℂ R c), s (0 : A)) = (algebraMap ℂ R c, 0)
    rw [hsZ_algebraMap c, map_zero s]
  let ΦRing : E →+* E :=
    { toFun := ΦFun
      map_one' := hΦ_one
      map_mul' := hΦ_mul
      map_zero' := hΦ_zero
      map_add' := hΦ_add }
  let Φ : E →ₐ[ℂ] E :=
    { toRingHom := ΦRing
      commutes' := hΦ_commutes }
  have hΦ_inl (x : R) : Φ (TrivSqZeroExt.inl x) = TrivSqZeroExt.inl (sZ x) := by
    change ΦFun (TrivSqZeroExt.inl x) = TrivSqZeroExt.inl (sZ x)
    change (sZ x, s (0 : A)) = (sZ x, (0 : A))
    rw [map_zero s]
  have hΦ_inr (a : A) : Φ (TrivSqZeroExt.inr a) = TrivSqZeroExt.inr (s a) := by
    change ΦFun (TrivSqZeroExt.inr a) = TrivSqZeroExt.inr (s a)
    change (sZ (0 : R), s a) = ((0 : R), s a)
    rw [map_zero sZ]
  have hΦ_snd (x : E) : TrivSqZeroExt.snd (Φ x) = s (TrivSqZeroExt.snd x) := by
    change s (TrivSqZeroExt.snd x) = s (TrivSqZeroExt.snd x)
    rfl
  have hΦ_sndHom (x : E) :
      TrivSqZeroExt.sndHom R A (Φ x) = s (TrivSqZeroExt.sndHom R A x) := by
    simpa only [TrivSqZeroExt.sndHom_apply] using hΦ_snd x
  let Z : Eˣ := Units.map incl.toMonoidHom z
  let C : Fin r → E := incl ∘ ch
  have hΦ_Z : Units.map Φ.toRingHom.toMonoidHom Z = Z := by
    apply Units.ext
    rw [Units.coe_map]
    change Φ (Z : E) = (Z : E)
    rw [show (Z : E) = incl (z : R) from Units.coe_map incl.toMonoidHom z]
    rw [show incl (z : R) = TrivSqZeroExt.inl (z : R) from
      TrivSqZeroExt.inlHom_apply R A (z : R)]
    rw [hΦ_inl (z : R), hsz]
  have hΦ_C : Φ ∘ C = C := by
    funext i
    change Φ (incl (ch i)) = incl (ch i)
    rw [show incl (ch i) = TrivSqZeroExt.inl (ch i) from
      TrivSqZeroExt.inlHom_apply R A (ch i)]
    rw [hΦ_inl (ch i), hsZ_ch i]
  have hkey : ∀ (g : LaurentSeries A),
      s (TrivSqZeroExt.sndHom R A
          ((@centerGaussianChernEvaluation E commRingE algC algQ tower r hr j Z C
            (g.map (TrivSqZeroExt.inrHom R A))).coeff k)) =
        TrivSqZeroExt.sndHom R A
          ((@centerGaussianChernEvaluation E commRingE algC algQ tower r hr j Z C
            ((g.map s).map (TrivSqZeroExt.inrHom R A))).coeff k) := by
    intro g
    let G : LaurentSeries E :=
      @centerGaussianChernEvaluation E commRingE algC algQ tower r hr j Z C
        (g.map (TrivSqZeroExt.inrHom R A))
    have hG : Φ (G.coeff k) =
        (@centerGaussianChernEvaluation E commRingE algC algQ tower r hr j Z C
          ((g.map (TrivSqZeroExt.inrHom R A)).map Φ)).coeff k := by
      have h := @centerGaussianChernEvaluation_map E E commRingE commRingE algC algQ tower
        algC algQ tower Φ r hr j Z C (g.map (TrivSqZeroExt.inrHom R A)) k
      rw [hΦ_Z, hΦ_C] at h
      exact h
    have hgseries : (g.map (TrivSqZeroExt.inrHom R A)).map Φ =
        (g.map s).map (TrivSqZeroExt.inrHom R A) := by
      apply HahnSeries.ext
      funext n
      simp only [HahnSeries.map_coeff, TrivSqZeroExt.inrHom_apply]
      rw [hΦ_inr, TrivSqZeroExt.inrHom_apply]
    rw [hgseries] at hG
    have hG' := congrArg (TrivSqZeroExt.sndHom R A) hG
    rw [hΦ_sndHom (G.coeff k)] at hG'
    exact hG'
  simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff]
  exact hkey f

end HodgeAtoms

