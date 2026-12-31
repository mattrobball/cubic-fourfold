module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom

public section

namespace HodgeAtoms

/-- Matrix lifting over a Novikov ring: if the coefficient-at-zero reduction of a matrix over
`NovikovSeries R C wt` is bijective over `R`, then the matrix itself is bijective over the
Novikov ring. -/
@[blueprint "HodgeAtoms.novikov_mulVec_bijective_of_coeffZero_bijective"]
theorem novikov_mulVec_bijective_of_coeffZero_bijective
    {R C : Type} [CommRing R] [AddCommMonoid C] (wt : C →+ ℝ)
    (hpos : ∀ q : C, q ≠ 0 → 0 < wt q)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J (TauCeti.NovikovSeries R C wt))
    (h : Function.Bijective (fun v : J → R => fun i => ∑ j, (M i j).coeff 0 * v j)) :
    Function.Bijective (Matrix.mulVec M) := by
  classical
  -- Unit reflection for Novikov series from `novikov_geometric_inverse`.
  have hunit : ∀ D : TauCeti.NovikovSeries R C wt, IsUnit (D.coeff 0) → IsUnit D := by
    intro D hD
    obtain ⟨c, hc⟩ := hD
    obtain ⟨-, -, -, -, -, y, -, -, -, hinv⟩ :=
      novikov_geometric_inverse wt hpos D c hc.symm
    simp only [sub_sub_cancel] at hinv
    exact isUnit_iff_exists_inv.mpr
      ⟨TauCeti.NovikovSeries.single 0 ((c⁻¹ : Rˣ) : R) * y, by
        rw [← mul_assoc, mul_comm D (TauCeti.NovikovSeries.single 0 ((c⁻¹ : Rˣ) : R)), hinv]⟩
  by_cases htriv : (0 : R) = 1
  · haveI : Subsingleton R := ⟨fun a b => by
      have ha : a = 0 := by
        calc a = a * 1 := (mul_one a).symm
        _ = a * 0 := by rw [← htriv]
        _ = 0 := mul_zero a
      have hb : b = 0 := by
        calc b = b * 1 := (mul_one b).symm
        _ = b * 0 := by rw [← htriv]
        _ = 0 := mul_zero b
      rw [ha, hb]⟩
    haveI : Subsingleton (TauCeti.NovikovSeries R C wt) :=
      ⟨fun a b => TauCeti.NovikovSeries.ext fun q => Subsingleton.elim _ _⟩
    refine ⟨fun a b _ => Subsingleton.elim a b,
      fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  · haveI : Nontrivial R := nontrivial_of_ne (0 : R) 1 htriv
    -- The reduced matrix over `R`.
    let M0 : Matrix I J R := Matrix.of fun i j => (M i j).coeff 0
    have hM0 : Function.Bijective (Matrix.mulVec M0) := h
    have hcard : Fintype.card I = Fintype.card J := by
      have hfin := LinearEquiv.finrank_eq (R := R)
        (LinearEquiv.ofBijective (Matrix.mulVecLin M0) hM0)
      rw [Module.finrank_pi, Module.finrank_pi] at hfin
      exact hfin.symm
    let e : I ≃ J := Fintype.equivOfCardEq hcard
    let N0 : Matrix J J R := M0.submatrix e.symm id
    let NB : Matrix J J (TauCeti.NovikovSeries R C wt) := M.submatrix e.symm id
    have hN0 : Function.Bijective (Matrix.mulVec N0) := by
      constructor
      · intro a b hab
        apply hM0.1
        funext i
        have h1 := congrFun hab (e i)
        simpa [N0, Matrix.mulVec, dotProduct] using h1
      · intro u
        obtain ⟨v, hv⟩ := hM0.2 (fun i => u (e i))
        refine ⟨v, ?_⟩
        funext a0
        have h1 := congrFun hv (e.symm a0)
        simpa [N0, Matrix.mulVec, dotProduct] using h1
    -- Identify `Matrix.toLin` for `Pi.basisFun` with `mulVec`.
    have hfun : ∀ {α : Type} [CommRing α] (A : Matrix J J α),
        ⇑(Matrix.toLin (Pi.basisFun α J) (Pi.basisFun α J) A) = Matrix.mulVec A := by
      intro α _ A
      funext v
      funext i
      simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        Finset.sum_ite_eq]
    have hdetN0 : IsUnit N0.det :=
      (Matrix.toLin_bijective_iff_isUnit_det (Pi.basisFun R J) (Pi.basisFun R J) N0).mp
        (by rw [hfun]; exact hN0)
    obtain ⟨q, hq⟩ := ESeries.exponentZeroRingHom (K := R) wt hpos
    have hdet0 : NB.det.coeff 0 = N0.det := by
      rw [← hq NB.det, RingHom.map_det]
      congr 1
      ext a b
      simp [NB, N0, M0, hq]
    have hdetB : IsUnit NB.det := hunit NB.det (by rw [hdet0]; exact hdetN0)
    have hNB : Function.Bijective (Matrix.mulVec NB) := by
      have h1 := (Matrix.toLin_bijective_iff_isUnit_det
        (Pi.basisFun (TauCeti.NovikovSeries R C wt) J)
        (Pi.basisFun (TauCeti.NovikovSeries R C wt) J) NB).mpr hdetB
      rwa [hfun] at h1
    constructor
    · intro a b hab
      apply hNB.1
      funext a0
      have h1 := congrFun hab (e.symm a0)
      simpa [NB, Matrix.mulVec, dotProduct] using h1
    · intro u
      obtain ⟨v, hv⟩ := hNB.2 (fun a0 => u (e.symm a0))
      refine ⟨v, ?_⟩
      funext i
      have h1 := congrFun hv (e i)
      simpa [NB, Matrix.mulVec, dotProduct] using h1

end HodgeAtoms
