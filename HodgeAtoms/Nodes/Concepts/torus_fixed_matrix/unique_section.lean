module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.group_like
public import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Nilpotent.Lemmas

public noncomputable section

open CategoryTheory TensorProduct

universe u v w

namespace HodgeAtoms

variable {ι : Type v} {n : Type*} [Fintype n] [DecidableEq n] {A C : Type u} [CommRing A]
  [CommRing C]

local notation "G" => Multiplicative (ι →₀ ℤ)

/-- An idempotent function on a split torus that vanishes along the unit section is zero. -/
theorem torusIdempotent_eq_zero {R : Type u} [CommRing R] (e : MonoidAlgebra R G)
    (he : IsIdempotentElem e) (h0 : MonoidAlgebra.augmentation R G e = 0) : e = 0 := by
  have hc (g : G) : IsNilpotent (e.coeff g) := by
    refine nilpotent_iff_mem_prime.mpr fun P hP => ?_
    let q := Ideal.Quotient.mk P
    let e' := MonoidAlgebra.mapRingHom G q e
    have h1 : IsIdempotentElem e' := he.map (MonoidAlgebra.mapRingHom G q)
    have h2 : MonoidAlgebra.augmentation (R ⧸ P) G e' = 0 := by
      rw [MonoidAlgebra.augmentation_mapRingHom, h0, map_zero]
    have h3 : e' = 0 := by
      refine (IsIdempotentElem.iff_eq_zero_or_one.mp h1).resolve_right fun h => ?_
      rw [h, map_one] at h2
      exact one_ne_zero h2
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    rw [← MonoidAlgebra.coeff_mapRingHom q e g]
    exact congrArg (fun z => z.coeff g) h3
  have hn : IsNilpotent e := by
    have : e = ∑ g ∈ e.coeff.support, MonoidAlgebra.single g (e.coeff g) :=
      (MonoidAlgebra.sum_coeff_single e).symm
    rw [this]
    refine isNilpotent_sum fun g _ => ?_
    obtain ⟨k, hk⟩ := hc g
    exact ⟨k, by rw [MonoidAlgebra.single_pow, hk, MonoidAlgebra.single_zero]⟩
  obtain ⟨k, hk⟩ := hn
  rw [← he.pow_succ_eq k, pow_succ, hk, zero_mul]

/-- If ring homomorphisms out of a finite algebra are determined by their values on the base
and on the entries of a matrix, then the base and the entries generate the algebra. -/
theorem matrixEntries_generate {L : Type w} [CommRing L] (s : L →+* C) (hs : s.Finite)
    (g : Matrix n n C)
    (inj : ∀ (R : Type u) [CommRing R] (φ ψ : C →+* R),
      φ.comp s = ψ.comp s → g.map φ = g.map ψ → φ = ψ) :
    Subring.closure (Set.range s ∪ Set.range fun x : n × n => g x.1 x.2) = ⊤ := by
  let K := Subring.closure (Set.range s ∪ Set.range fun x : n × n => g x.1 x.2)
  let s' : L →+* K := s.codRestrict K fun a =>
    Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  have hfin : K.subtype.Finite := RingHom.Finite.of_comp_finite (f := s') hs
  have hepi : Epi (CommRingCat.ofHom K.subtype) := by
    refine ⟨fun {R} a b hab => ?_⟩
    have hab' (x : K) : a.hom x = b.hom x :=
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom hab) x
    refine CommRingCat.hom_ext (inj R a.hom b.hom (RingHom.ext fun x => hab' (s' x)) ?_)
    ext i j
    exact hab' ⟨g i j, Subring.subset_closure (Or.inr ⟨(i, j), rfl⟩)⟩
  have hsurj := RingHom.surjective_of_epi_of_finite (CommRingCat.ofHom K.subtype) hfin
  refine (Subring.eq_top_iff' K).mpr fun c => ?_
  obtain ⟨x, rfl⟩ := hsurj c
  exact x.2

/-- Over a split torus, two sections of a finite unramified algebra which agree along the unit
section agree. -/
theorem torusSection_unique {R : Type u} [CommRing R] {L : Type w} [CommRing L]
    (s : L →+* C) (hs : s.Finite) (hu : s.FormallyUnramified) (φ ψ : C →+* MonoidAlgebra R G)
    (h : φ.comp s = ψ.comp s)
    (h1 : (MonoidAlgebra.augmentation R G).comp φ = (MonoidAlgebra.augmentation R G).comp ψ) :
    φ = ψ := by
  algebraize [s, φ.comp s]
  have : Module.Finite L C := hs
  have : Algebra.FormallyUnramified L C := hu
  let f : C →ₐ[L] MonoidAlgebra R G := { φ with commutes' := fun x => rfl }
  let k : C →ₐ[L] MonoidAlgebra R G :=
    { ψ with commutes' := fun x => (RingHom.congr_fun h x).symm }
  let F : C ⊗[L] C →ₐ[L] MonoidAlgebra R G := Algebra.TensorProduct.lift f k
    fun _ _ => Commute.all _ _
  let t := Algebra.FormallyUnramified.elem L C
  have ht : IsIdempotentElem (F t) :=
    (Algebra.FormallyUnramified.isIdempotentElem_elem L C).map F
  have hε (x : C ⊗[L] C) : MonoidAlgebra.augmentation R G (F x) =
      MonoidAlgebra.augmentation R G (φ (Algebra.TensorProduct.lmul' L x)) := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      have : F (x ⊗ₜ[L] y) = φ x * ψ y := Algebra.TensorProduct.lift_tmul _ _ _ _ _
      rw [this, Algebra.TensorProduct.lmul'_apply_tmul, map_mul, map_mul, map_mul]
      exact congrArg _ (RingHom.congr_fun h1 y).symm
  have hF : F t = 1 := by
    refine (sub_eq_zero.mp (torusIdempotent_eq_zero (1 - F t) ht.one_sub ?_)).symm
    rw [map_sub, map_one, hε, Algebra.FormallyUnramified.lmul_elem, map_one, map_one, sub_self]
  refine RingHom.ext fun c => ?_
  have hc := congrArg F (Algebra.FormallyUnramified.one_tmul_mul_elem (R := L) c)
  rw [map_mul, map_mul] at hc
  change F _ * F t = F _ * F t at hc
  rw [hF, mul_one, mul_one, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, map_one, one_mul, mul_one] at hc
  exact hc.symm

end HodgeAtoms
