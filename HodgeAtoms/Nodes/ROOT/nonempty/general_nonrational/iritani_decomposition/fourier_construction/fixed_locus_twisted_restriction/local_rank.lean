module

public import TauCeti.Algebra.Homology.ModuleCat.Exact
import Mathlib

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

/-- The rank test for a two-term complex with free cokernel. -/
theorem bigJFixed_local_rank {R : Type 1} [CommRing R] [Nontrivial R]
    (K : CochainComplex (ModuleCat.{1} R) ℤ) {a b n : ℕ}
    (ha : Nonempty (K.X (-1) ≅ ModuleCat.of R (ULift.{1} (Fin a) → R)))
    (hb : Nonempty (K.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin b) → R)))
    (hz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (K.X i))
    (hn : Nonempty (K.homology 0 ≅ ModuleCat.of R (ULift.{1} (Fin n) → R))) :
    (b : ℤ) - a = n ↔ IsZero (K.homology (-1)) := by
  have free (N : ModuleCat.{1} R) (r : ℕ)
      (h : Nonempty (N ≅ ModuleCat.of R (ULift.{1} (Fin r) → R))) :
      Module.Free R N ∧ Module.Finite R N ∧ Module.finrank R N = r := by
    let l := h.some.toLinearEquiv
    exact ⟨Module.Free.of_equiv l.symm, Module.Finite.equiv l.symm, by rw [l.finrank_eq]; simp⟩
  have hi := K.isIso_homologyι 0 1 (by norm_num) ((hz 1 (by decide) (by decide)).eq_of_tgt _ _)
  obtain ⟨fa, ma, ra⟩ := free _ a ha
  obtain ⟨fb, mb, rb⟩ := free _ b hb
  obtain ⟨fc, mc, rc⟩ := free (K.opcycles 0) n ⟨(asIso (K.homologyι 0)).symm ≪≫ hn.some⟩
  rw [← K.exactAt_iff_isZero_homology, K.exactAt_iff' (-2) (-1) 0 (by norm_num) (by norm_num),
    ShortComplex.exact_iff_mono _ (show K.d (-2) (-1) = 0 from
      (hz (-2) (by decide) (by decide)).eq_of_src _ _), ModuleCat.mono_iff_injective]
  let d := (K.d (-1) 0).hom
  let p := (K.pOpcycles 0).hom
  change _ ↔ Function.Injective d
  have hex : Function.Exact d p := K.moduleCat_exact_d_pOpcycles (by norm_num)
  letI : Module.Projective R (K.opcycles 0) := Module.Projective.of_free
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have ps (x) : p (s x) = x := DFunLike.congr_fun hs x
  let f := d.coprod s
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := (hex (y - s (p y))).mp (by rw [map_sub, ps, sub_self])
    exact ⟨(x, p y), by simp only [f, LinearMap.coprod_apply, hx, sub_add_cancel]⟩
  constructor
  · intro h
    let e := LinearEquiv.ofFinrankEq (R := R) (K.X (-1) × K.opcycles 0) (K.X 0)
      (by rw [Module.finrank_prod, ra, rc, rb]; omega)
    have inj := Module.End.injective_of_surjective R _ (f := e.symm.toLinearMap.comp f)
      (e.symm.surjective.comp surj)
    intro x y hxy
    exact congrArg Prod.fst (@inj (x, 0) (y, 0)
      (congrArg e.symm (show f (x, 0) = f (y, 0) by simp [f, hxy])))
  · intro hd
    have inj : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨u,v⟩ h
      change d x + s y = d u + s v at h
      have pd (z) : p (d z) = 0 := (hex _).mpr ⟨z, rfl⟩
      have h' := congrArg p h
      simp only [map_add, pd, ps, zero_add] at h'
      subst v
      rw [hd (add_right_cancel h)]
    have r := (LinearEquiv.ofBijective f ⟨inj, surj⟩).finrank_eq
    rw [Module.finrank_prod, ra, rc, rb] at r
    omega

end HodgeAtoms
