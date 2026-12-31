module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.scalar_matrix_entries
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Analysis.Complex.Convex
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Let `G` be a family of additive subgroups of a commutative ring, indexed by the integers, with
`1 ∈ G 0` and `G a * G b ⊆ G (a + b)`. If the `(l, j)` entry of a square matrix lies in
`G (d j + 2 - d l)`, then the coefficient of `T^(n-i)` in its characteristic polynomial lies in
`G (2 * i)`. -/
theorem charpoly_coeff_mem_of_graded {C J : Type*} [CommRing C] [Fintype J] [DecidableEq J]
    (G : ℤ → AddSubgroup C) (h1 : (1 : C) ∈ G 0)
    (hmul : ∀ {a b : ℤ} {x y : C}, x ∈ G a → y ∈ G b → x * y ∈ G (a + b))
    (d : J → ℤ) (N : Matrix J J C) (hN : ∀ l j, N l j ∈ G (d j + 2 - d l))
    (i : ℕ) (hi : i ≤ Fintype.card J) :
    N.charpoly.coeff (Fintype.card J - i) ∈ G (2 * (i : ℤ)) := by
  let P : ℤ → AddSubgroup (Polynomial C) := fun w =>
    { carrier := {p | ∀ a : ℕ, p.coeff a ∈ G (w - 2 * a)}
      add_mem' := fun hp hq a => by
        rw [Polynomial.coeff_add]
        exact add_mem (hp a) (hq a)
      zero_mem' := fun a => by
        rw [Polynomial.coeff_zero]
        exact zero_mem _
      neg_mem' := fun hp a => by
        rw [Polynomial.coeff_neg]
        exact neg_mem (hp a) }
  have hC : ∀ {w : ℤ} {c : C}, c ∈ G w → Polynomial.C c ∈ P w := by
    intro w c hc a
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h
      simpa using hc
    · exact zero_mem _
  have hX : (Polynomial.X : Polynomial C) ∈ P 2 := by
    intro a
    rw [Polynomial.coeff_X]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  have hP1 : (1 : Polynomial C) ∈ P 0 := by
    simpa using hC h1
  have hPmul : ∀ {a b : ℤ} {p q : Polynomial C}, p ∈ P a → q ∈ P b → p * q ∈ P (a + b) := by
    intro a b p q hp hq n
    rw [Polynomial.coeff_mul]
    refine sum_mem fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h := hmul (hp x.1) (hq x.2)
    have hw : a - 2 * (x.1 : ℤ) + (b - 2 * (x.2 : ℤ)) = a + b - 2 * (n : ℤ) := by
      rw [← hx']
      push_cast
      ring
    rwa [hw] at h
  have hprod : ∀ (s : Finset J) (f : J → Polynomial C) (w : J → ℤ),
      (∀ j ∈ s, f j ∈ P (w j)) → ∏ j ∈ s, f j ∈ P (∑ j ∈ s, w j) := by
    intro s f w
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using hP1
    | insert j s hj ih =>
      intro h
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact hPmul (h j (Finset.mem_insert_self _ _))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
  have hentry : ∀ l j, N.charmatrix l j ∈ P (d j + 2 - d l) := by
    intro l j
    by_cases hlj : l = j
    · subst hlj
      rw [Matrix.charmatrix_apply_eq]
      have h2 : d l + 2 - d l = 2 := by ring
      refine sub_mem (by rw [h2]; exact hX) (hC (hN l l))
    · rw [Matrix.charmatrix_apply_ne _ _ _ hlj]
      exact neg_mem (hC (hN l j))
  have hdet : N.charpoly ∈ P (2 * (Fintype.card J : ℤ)) := by
    rw [Matrix.charpoly, Matrix.det_apply]
    refine sum_mem fun σ _ => ?_
    have h := hprod Finset.univ (fun j => N.charmatrix (σ j) j)
      (fun j => d j + 2 - d (σ j)) (fun j _ => hentry _ _)
    have hsum : ∑ j, (d j + 2 - d (σ j)) = 2 * (Fintype.card J : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ d]
      simp
      ring
    rw [hsum] at h
    rw [Units.smul_def]
    exact zsmul_mem h _
  have h := hdet (Fintype.card J - i)
  have hw : 2 * (Fintype.card J : ℤ) - 2 * ((Fintype.card J - i : ℕ) : ℤ) = 2 * (i : ℤ) := by
    rw [Nat.cast_sub hi]
    ring
  rwa [hw] at h

/-- Let `wt` be an integer weight on pairs of a curve exponent and a monomial exponent which is
additive and vanishes at zero. If the `(l, j)` entry of a square matrix of Novikov series over
power series has only monomials of weight `d j + 2 - d l`, then the coefficient of `T^(n-i)` in
its characteristic polynomial has only monomials of weight `2 * i`. -/
theorem charpoly_coeff_novikov_homogeneous {K I M J : Type*} [CommRing K] [AddCommMonoid M]
    {e : M →+ ℝ} [Fintype J] [DecidableEq J]
    (wt : M → (I →₀ ℕ) → ℤ) (hwt0 : wt 0 0 = 0)
    (hwtadd : ∀ β β' x y, wt (β + β') (x + y) = wt β x + wt β' y)
    (d : J → ℤ) (N : Matrix J J (TauCeti.NovikovSeries (MvPowerSeries I K) M e))
    (hN : ∀ l j β ex, ((N l j).coeff β) ex ≠ 0 → wt β ex = d j + 2 - d l)
    (i : ℕ) (hi : i ≤ Fintype.card J) :
    ∀ β ex, ((N.charpoly.coeff (Fintype.card J - i)).coeff β) ex ≠ 0 → wt β ex = 2 * (i : ℤ) := by
  let G : ℤ → AddSubgroup (TauCeti.NovikovSeries (MvPowerSeries I K) M e) := fun w =>
    { carrier := {q | ∀ β ex, (q.coeff β) ex ≠ 0 → wt β ex = w}
      add_mem' := fun {x y} hx hy β ex h => by
        rw [TauCeti.NovikovSeries.coeff_add] at h
        change MvPowerSeries.coeff ex (x.coeff β + y.coeff β) ≠ 0 at h
        rw [map_add] at h
        by_cases hx0 : MvPowerSeries.coeff ex (x.coeff β) = 0
        · rw [hx0, zero_add] at h
          exact hy β ex h
        · exact hx β ex hx0
      zero_mem' := fun β ex h => by
        rw [TauCeti.NovikovSeries.coeff_zero] at h
        exact absurd rfl h
      neg_mem' := fun {x} hx β ex h => by
        rw [TauCeti.NovikovSeries.coeff_neg] at h
        change MvPowerSeries.coeff ex (-x.coeff β) ≠ 0 at h
        rw [map_neg, neg_ne_zero] at h
        exact hx β ex h }
  have h1 : (1 : TauCeti.NovikovSeries (MvPowerSeries I K) M e) ∈ G 0 := by
    classical
    intro β ex h
    rw [TauCeti.NovikovSeries.coeff_one] at h
    split_ifs at h with hβ
    · subst hβ
      change MvPowerSeries.coeff ex (1 : MvPowerSeries I K) ≠ 0 at h
      rw [MvPowerSeries.coeff_one] at h
      split_ifs at h with hex
      · rw [hex, hwt0]
      · exact absurd rfl h
    · exact absurd rfl h
  have hmul : ∀ {a b : ℤ} {x y : TauCeti.NovikovSeries (MvPowerSeries I K) M e},
      x ∈ G a → y ∈ G b → x * y ∈ G (a + b) := by
    classical
    intro a b x y hx hy β ex h
    change MvPowerSeries.coeff ex ((x * y).coeff β) ≠ 0 at h
    rw [TauCeti.NovikovSeries.coeff_mul, map_sum] at h
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [MvPowerSeries.coeff_mul] at hpne
    obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
    have hpβ : p.1 + p.2 = β :=
      ((TauCeti.NovikovSeries.finite_setOf_add_eq x y β).mem_toFinset.mp hp).1
    have hqex : q.1 + q.2 = ex := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [← hpβ, ← hqex, hwtadd, hx p.1 q.1 (left_ne_zero_of_mul hqne),
      hy p.2 q.2 (right_ne_zero_of_mul hqne)]
  exact charpoly_coeff_mem_of_graded G h1 hmul d N (fun l j β ex h => hN l j β ex h) i hi

/-- Let `ι : W → X` be an injective linear map of vector spaces over a field `k`, let `C` be a
commutative `k`-algebra and let `ψ : X → X ⊗ C` be `k`-linear. If `N` and `N'` are the matrices of
`ψ` on the images of two bases of `W`, then `N` and `N'` have the same characteristic
polynomial. -/
theorem charpoly_eq_of_basis_matrices {k W X C J J' : Type*} [Field k]
    [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X] [CommRing C] [Algebra k C]
    [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J']
    (ι : W →ₗ[k] X) (hι : Function.Injective ι) (ψ : X →ₗ[k] X ⊗[k] C)
    (b : Module.Basis J k W) (b' : Module.Basis J' k W)
    (N : Matrix J J C) (N' : Matrix J' J' C)
    (hN : ∀ j, ψ (ι (b j)) = ∑ l, ι (b l) ⊗ₜ[k] N l j)
    (hN' : ∀ j, ψ (ι (b' j)) = ∑ l, ι (b' l) ⊗ₜ[k] N' l j) :
    N'.charpoly = N.charpoly := by
  obtain ⟨g, hg⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hι)
  have hgι : ∀ w, g (ι w) = w := fun w => LinearMap.congr_fun hg w
  let Φ : J → X ⊗[k] C →ₗ[k] C := fun m =>
    (TensorProduct.lid k C).toLinearMap ∘ₗ LinearMap.rTensor C ((b.coord m) ∘ₗ g)
  have hΦ : ∀ m x c, Φ m (x ⊗ₜ[k] c) = b.repr (g x) m • c := by
    intro m x c
    simp [Φ]
  let P : Matrix J J' C := (b.toMatrix b').map (algebraMap k C)
  let Q : Matrix J' J C := (b'.toMatrix b).map (algebraMap k C)
  have hPQ : P * Q = 1 := by
    simp only [P, Q]
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hQP : Q * P = 1 := by
    simp only [P, Q]
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hΦb : ∀ m t c, Φ m (ι (b t) ⊗ₜ[k] c) = if t = m then c else 0 := by
    intro m t c
    rw [hΦ, hgι, b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  have hcomm : N * P = P * N' := by
    ext m j
    have h1 : Φ m (ψ (ι (b' j))) = ∑ l, b.repr (b' j) l • N m l := by
      conv_lhs => rw [← b.sum_repr (b' j)]
      simp only [map_sum, map_smul, hN, hΦb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : Φ m (ψ (ι (b' j))) = ∑ l, b.repr (b' l) m • N' l j := by
      rw [hN', map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hΦ, hgι]
    simp only [Matrix.mul_apply, P, Matrix.map_apply, Module.Basis.toMatrix_apply]
    rw [Finset.sum_congr rfl fun l _ => mul_comm (N m l) _]
    simpa only [Algebra.smul_def] using h1.symm.trans h2
  have hcard : Fintype.card J' = Fintype.card J :=
    Fintype.card_congr (b'.indexEquiv b)
  have hN'eq : Q * (N * P) = N' := by
    rw [hcomm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hNeq : (N * P) * Q = N := by
    rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have h := Matrix.charpoly_mul_comm_of_le Q (N * P) (by rw [hcard])
  rw [hN'eq, hNeq, hcard, Nat.sub_self, pow_zero, one_mul] at h
  exact h

/-- Let `W` be `A_Y` or `V_Y`. If the matrix of `κ_Y` on `W ⊗ Ĉ_Y` in a cohomologically
homogeneous basis has entries in `R_Y`, homogeneous of degree `d_j + 2 - d_k`, then each
coefficient of `T^(n-i)` in its characteristic polynomial lies in `R_Y` and is homogeneous of
degree `2 * i`. The characteristic polynomial in every other `ℂ`-basis of `W` then also has its
coefficients in `R_Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_entries_restricted.characteristic_coefficient_grading"]
theorem characteristicCoefficientGrading
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
      change IsProper Y.structureMap
      exact IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
      change SmoothOfRelativeDimension d Y.structureMap
      infer_instance
    let k : {i : Fin (s + 1) // m < i.val} → ℕ := fun i => Classical.choose (hdeg i.val i.property)
    let hk : ∀ i, 2 ≤ k i := fun i => (Classical.choose_spec (hdeg i.val i.property)).1
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
    let I := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap A
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries I ℂ) M energy
    let RY : Subring Cbar :=
      (coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk).finiteHomogeneous
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let HC' : ℕ → Type := fun r =>
      ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
    let compareC (r : ℕ) :
        ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) ≃ₗ[ℂ]
          Singular.Cohomology ℂ T r :=
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (bettiHcCochainIso ℂ T))).toLinearEquiv
    let uliftC (r : ℕ) : HC' r ≃ₗ[ℂ] Singular.Cohomology ℂ T r :=
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
        (compareC r)
    let toX : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ] X := DirectSum.congrLinearEquiv (fun r => uliftC r)
    let homogeneous : Cbar → ℤ → Prop := fun q w =>
      ∀ β ex, (q.coeff β) ex ≠ 0 →
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β +
          2 * (ex none : ℤ) +
          ∑ r : {i : Fin (s + 1) // m < i.val},
            (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) = w
    let IsMatrix : ∀ (W : Submodule ℂ (⨁ r : ℕ, HC' r)) (J : Type) [Fintype J],
        Module.Basis J ℂ W → Matrix J J Cbar → Prop := fun W J _ b N =>
      ∀ j, κ (toX (b j : ⨁ r : ℕ, HC' r) ⊗ₜ[ℂ] (1 : Cbar)) =
        ∑ l, toX (b l : ⨁ r : ℕ, HC' r) ⊗ₜ[ℂ] N l j
    ∀ W : Submodule ℂ (⨁ r : ℕ, HC' r),
      (W = (hodgeClassSpaces Y).1.1 ∨ W = (hodgeClassSpaces Y).1.2) →
      ∀ (J : Type) [Fintype J] (b : Module.Basis J ℂ W) (dJ : J → ℕ) (N : Matrix J J Cbar),
        (∀ j, ∃ x : HC' (dJ j), (b j : ⨁ r : ℕ, HC' r) = DirectSum.of _ (dJ j) x) →
        IsMatrix W J b N →
        (∀ l j, N l j ∈ RY ∧ homogeneous (N l j) ((dJ j : ℤ) + 2 - dJ l)) →
        (∀ i : ℕ, i ≤ Fintype.card J →
          N.charpoly.coeff (Fintype.card J - i) ∈ RY ∧
            homogeneous (N.charpoly.coeff (Fintype.card J - i)) (2 * (i : ℤ))) ∧
        ∀ (J' : Type) [Fintype J'] (b' : Module.Basis J' ℂ W) (N' : Matrix J' J' Cbar),
          IsMatrix W J' b' N' → ∀ i : ℕ, N'.charpoly.coeff i ∈ RY := by
  intro d
  have hsmooth : SmoothOfRelativeDimension d Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  have : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
    change IsProper Y.structureMap
    exact IsProjective.isProper (f := Y.structureMap)
  have : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
    change SmoothOfRelativeDimension d Y.structureMap
    infer_instance
  intro k hk T X I M energy Cbar RY κ HC' compareC uliftC toX homogeneous IsMatrix
    W hW J _ b dJ N hhom hMat hentries
  refine ⟨fun i hi => ⟨charpoly_coeff_mem_of_entries RY N (fun l j => (hentries l j).1) _, ?_⟩, ?_⟩
  · exact charpoly_coeff_novikov_homogeneous
      (fun β ex => 2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β +
        2 * (ex none : ℤ) +
        ∑ r : {i : Fin (s + 1) // m < i.val}, (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ))
      (by simp)
      (fun β β' x y => by
        simp only [map_add, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
        ring)
      (fun j => (dJ j : ℤ)) N (fun l j β ex h => (hentries l j).2 β ex h) i hi
  · intro J' _ b' N' hN' i
    obtain ⟨ψ, hψ⟩ := exists_linear_restrict_one (k := ℂ) (X := X) (C := Cbar) κ
    have hinj : Function.Injective (toX.toLinearMap ∘ₗ W.subtype) :=
      toX.injective.comp W.injective_subtype
    have hchar := charpoly_eq_of_basis_matrices (toX.toLinearMap ∘ₗ W.subtype) hinj ψ b b' N N'
      (fun j => (hψ _).trans (hMat j)) (fun j => (hψ _).trans (hN' j))
    rw [hchar]
    exact charpoly_coeff_mem_of_entries RY N (fun l j => (hentries l j).1) i

end HodgeAtoms
