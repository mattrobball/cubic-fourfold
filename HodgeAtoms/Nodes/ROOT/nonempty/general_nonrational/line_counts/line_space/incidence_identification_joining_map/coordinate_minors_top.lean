module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a commutative ring `R` and an `R`-algebra `A`, homogeneous coordinates of an `A`-point of
the complement of the diagonal have `2×2` minors
generating the unit ideal. -/
@[blueprint "incidence_coordinate_minors_top"]
theorem incidence_coordinate_minors_top
    {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A]
    (x y : Fin 6 → A)
    (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of R))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of R) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of R))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    ∀ (g : Spec (CommRingCat.of A) ⟶ Uopen.toScheme),
      g ≫ Uopen.ι ≫ pullback.fst _ _ = projectiveCoordinatePoint (R := R) x hx →
      g ≫ Uopen.ι ≫ pullback.snd _ _ = projectiveCoordinatePoint (R := R) y hy →
      Ideal.span (Set.range fun p : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} =>
        x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1) = ⊤ := by
  classical
  dsimp only
  let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of R))
  let toBaseP5 : P5 ⟶ Spec (CommRingCat.of R) :=
    ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of R))
  let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
  let diag : P5 ⟶ Prod := pullback.diagonal toBaseP5
  let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
    isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
  intro g hfst hsnd
  by_contra hne
  obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
  let B := A ⧸ m
  let _ : Field B := Ideal.Quotient.field m
  let π : A →ₐ[R] B := Ideal.Quotient.mkₐ R m
  let x' : Fin 6 → B := fun k => π (x k)
  let y' : Fin 6 → B := fun k => π (y k)
  have hx' : Ideal.span (Set.range x') = ⊤ := by
    have hmap : Ideal.map π.toRingHom (Ideal.span (Set.range x)) = ⊤ := by
      rw [hx, Ideal.map_top]
    rw [Ideal.map_span, ← Set.range_comp] at hmap
    exact hmap
  have hy' : Ideal.span (Set.range y') = ⊤ := by
    have hmap : Ideal.map π.toRingHom (Ideal.span (Set.range y)) = ⊤ := by
      rw [hy, Ideal.map_top]
    rw [Ideal.map_span, ← Set.range_comp] at hmap
    exact hmap
  have hcross : ∀ i j : Fin 6, x' i * y' j = x' j * y' i := by
    intro i j
    by_cases hij : i = j
    · subst hij; ring
    · have hmem : x i * y j - x j * y i ∈ m :=
        hle (Ideal.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)
      have hzero : π (x i * y j - x j * y i) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      simp only [map_sub, map_mul] at hzero
      exact sub_eq_zero.mp hzero
  have hunit_scale : ∃ u : Bˣ, ∀ k : Fin 6, y' k = (u : B) * x' k := by
    have h1x : (1 : B) ∈ Ideal.span (Set.range x') := by rw [hx']; trivial
    have h1y : (1 : B) ∈ Ideal.span (Set.range y') := by rw [hy']; trivial
    rw [Ideal.mem_span_range_iff_exists_fun] at h1x h1y
    obtain ⟨a, ha⟩ := h1x
    obtain ⟨c, hc⟩ := h1y
    let uval : B := ∑ i, a i * y' i
    let vval : B := ∑ i, c i * x' i
    have hu_mul (k : Fin 6) : uval * x' k = y' k := by
      calc
        uval * x' k = ∑ i, a i * (x' k * y' i) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, a i * (x' i * y' k) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hcross k i]
        _ = (∑ i, a i * x' i) * y' k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = y' k := by
          have : ∑ i, a i * x' i = 1 := by simpa [smul_eq_mul] using ha
          rw [this, one_mul]
    have hv_mul (k : Fin 6) : vval * y' k = x' k := by
      calc
        vval * y' k = ∑ i, c i * (x' i * y' k) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, c i * (x' k * y' i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hcross i k]
        _ = (∑ i, c i * y' i) * x' k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = x' k := by
          have : ∑ i, c i * y' i = 1 := by simpa [smul_eq_mul] using hc
          rw [this, one_mul]
    have huv : uval * vval = 1 := by
      calc
        uval * vval = ∑ i, a i * (vval * y' i) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, a i * x' i := by refine Finset.sum_congr rfl fun i _ => by rw [hv_mul i]
        _ = 1 := by simpa [smul_eq_mul] using ha
    refine ⟨⟨uval, vval, huv, mul_comm uval vval ▸ huv⟩, fun k => (hu_mul k).symm⟩
  obtain ⟨u, hu⟩ := hunit_scale
  have hnat : ∀ (z : Fin 6 → A) (hz : Ideal.span (Set.range z) = ⊤)
      (hz' : Ideal.span (Set.range (fun k => π (z k))) = ⊤),
      Spec.map (CommRingCat.ofHom π.toRingHom) ≫ projectiveCoordinatePoint (R := R) z hz =
        projectiveCoordinatePoint (R := R) (fun k => π (z k)) hz' := by
    intro z hz hz'
    apply pullback.hom_ext
    · dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
    · dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Proj.fromOfGlobalSections_naturality]
      have hring :
          (Spec.map (CommRingCat.ofHom π.toRingHom)).appTop.hom.comp
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp
              (eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) z)) =
          (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp
            (eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) (fun k => π (z k))) := by
        have hΓ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom π.toRingHom)
        have hΓ' : (Spec.map (CommRingCat.ofHom π.toRingHom)).appTop.hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom =
            (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp π.toRingHom :=
          congrArg CommRingCat.Hom.hom hΓ.symm
        rw [← RingHom.comp_assoc, hΓ', RingHom.comp_assoc]
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro k; simp
      have hcongr : ∀ {f₁ f₂ : MvPolynomial (Fin 6) (ULift ℤ) →+* Γ(Spec (CommRingCat.of B), ⊤)}
          (_ : f₁ = f₂) (h₁ h₂),
          Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 6) (ULift ℤ)) f₁ h₁ =
            Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 6) (ULift ℤ)) f₂ h₂ := by
        rintro _ _ rfl _ _; rfl
      exact hcongr hring _ _
  have hscale :
      projectiveCoordinatePoint (R := R) y' hy' = projectiveCoordinatePoint (R := R) x' hx' := by
    apply pullback.hom_ext
    · simp [projectiveCoordinatePoint]
    · simp only [projectiveCoordinatePoint, pullback.lift_snd]
      let f_x := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp
        (eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) x')
      let f_y := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp
        (eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) y')
      let c : Γ(Spec (CommRingCat.of B), ⊤)ˣ :=
        u.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
      have hhom : ∀ n, ∀ a ∈ homogeneousSubmodule (Fin 6) (ULift ℤ) n, f_y a = c ^ n * f_x a := by
        intro n a ha
        change (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
            (eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) y' a) =
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (u : B)) ^ n *
            (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
              (eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) x' a)
        rw [← map_pow, ← map_mul]
        congr 1
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdeg : ∑ k : Fin 6, d k = n := by
          have hwt : (Finsupp.weight (1 : Fin 6 → ℕ)) d = n := ha (MvPolynomial.mem_support_iff.mp hd)
          rw [Finsupp.weight_apply, Finsupp.sum] at hwt
          rw [← Finset.sum_subset (Finset.subset_univ d.support)]
          · simpa using hwt
          · intro k _ hk
            exact Finsupp.notMem_support_iff.mp hk
        have hprod : ∏ k : Fin 6, y' k ^ d k = (u : B) ^ n * ∏ k : Fin 6, x' k ^ d k := by
          calc
            ∏ k : Fin 6, y' k ^ d k
              = ∏ k : Fin 6, ((u : B) ^ d k * x' k ^ d k) := by
                refine Finset.prod_congr rfl fun k _ => by rw [hu k, mul_pow]
            _ = (∏ k : Fin 6, (u : B) ^ d k) * ∏ k : Fin 6, x' k ^ d k :=
                Finset.prod_mul_distrib
            _ = (u : B) ^ (∑ k : Fin 6, d k) * ∏ k : Fin 6, x' k ^ d k := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ = (u : B) ^ n * ∏ k : Fin 6, x' k ^ d k := by rw [hdeg]
        rw [hprod]
        ring
      have heq := TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
        (homogeneousSubmodule (Fin 6) (ULift ℤ)) f_x f_y c hhom (by
          rw [eq_top_iff, ← Ideal.map_top (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom, ← hx',
            Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          have hX := Ideal.mem_map_of_mem f_x
            (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule (Fin 6) (ULift ℤ))
              Nat.zero_lt_one (isHomogeneous_X (ULift ℤ) i))
          simpa [f_x] using hX)
      exact heq
  let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom π.toRingHom)
  have hdiag : q ≫ g ≫ Uopen.ι = projectiveCoordinatePoint (R := R) x' hx' ≫ diag := by
    apply pullback.hom_ext
    · dsimp only [diag]
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.diagonal_fst,
        Category.comp_id, hfst]
      exact hnat x hx hx'
    · dsimp only [diag]
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.diagonal_snd,
        Category.comp_id, hsnd]
      exact (hnat y hy hy').trans hscale
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  let pt : Spec (CommRingCat.of B) := ⟨I, hI.isPrime⟩
  have hin : (q ≫ g ≫ Uopen.ι).base pt ∈ Set.range diag.base := by
    rw [hdiag]
    exact ⟨(projectiveCoordinatePoint (R := R) x' hx').base pt, rfl⟩
  have hout : (q ≫ g ≫ Uopen.ι).base pt ∈ (Set.range diag.base)ᶜ := by
    have hmem : Uopen.ι.base ((q ≫ g).base pt) ∈ Uopen.ι.opensRange := Set.mem_range_self _
    rw [Uopen.opensRange_ι] at hmem
    simpa [Uopen] using hmem
  exact hout hin

end HodgeAtoms
