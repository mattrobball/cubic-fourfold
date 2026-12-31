module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.Algebra.MonoidAlgebra.Grading
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.graded_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import TauCeti.Algebra.MonoidAlgebra.Grading

/-!
# Sums, constants and quotients of weight functions

Functions of a fixed weight are closed under addition, constants have weight zero, and a quotient of
weight functions on an integral affine scheme is a weight function.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable {K : Type u} [Field K] {V : Over (Spec (CommRingCat.of K))}
  [ModObj (multiplicativeGroupScheme K).X V]

/-- Every function on a spectrum is given by an element of the ring. -/
private theorem exists_specIso_inv_eq (C : Type u) [CommRing C]
    (s : Γ(Spec (CommRingCat.of C), ⊤)) : ∃ c, s = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c :=
  ⟨(Scheme.ΓSpecIso (CommRingCat.of C)).hom s,
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id s).symm⟩

/-- A sum of functions of weight `d` has weight `d`. -/
theorem IsWeightFunction.add {d : ℤ} {a b : Γ(V.left, ⊤)} (ha : IsWeightFunction K V d a)
    (hb : IsWeightFunction K V d b) : IsWeightFunction K V d (a + b) := by
  refine isWeightFunction_iff.mpr fun C _ _ t v c hc => ?_
  obtain ⟨c₁, h₁⟩ := exists_specIso_inv_eq C (v.left.appTop a)
  obtain ⟨c₂, h₂⟩ := exists_specIso_inv_eq C (v.left.appTop b)
  have h₃ : c = c₁ + c₂ := by
    refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of C)).inv).1 ?_
    exact hc.symm.trans ((map_add v.left.appTop.hom a b).trans
      ((congrArg₂ (· + ·) h₁ h₂).trans
        (map_add (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom c₁ c₂).symm))
  refine (map_add (t • v).left.appTop.hom a b).trans ?_
  refine (congrArg₂ (· + ·) (isWeightFunction_iff.mp ha C t v c₁ h₁)
    (isWeightFunction_iff.mp hb C t v c₂ h₂)).trans ?_
  rw [h₃, mul_add]
  exact (map_add (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom _ _).symm

/-- The functions pulled back from the base field have weight zero. -/
theorem isWeightFunction_const (k : Γ(Spec (CommRingCat.of K), ⊤)) :
    IsWeightFunction K V 0 (Scheme.Hom.appTop (Y := Spec (CommRingCat.of K)) V.hom k) := by
  refine isWeightFunction_iff.mpr fun C _ _ t v c hc => ?_
  have h1 : ∀ x : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V,
      x.left.appTop (Scheme.Hom.appTop (Y := Spec (CommRingCat.of K)) V.hom k) =
        Scheme.Hom.appTop (Y := Spec (CommRingCat.of K))
          ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K))).hom k := fun x => by
    refine Eq.trans ?_ (congrArg (fun f : _ ⟶ Spec (CommRingCat.of K) => f.appTop k) (Over.w x))
    exact (ConcreteCategory.congr_hom
      (Scheme.Hom.comp_appTop (Z := Spec (CommRingCat.of K)) x.left V.hom) k).symm
  rw [zpow_zero, Units.val_one, one_mul]
  exact (h1 (t • v)).trans ((h1 v).symm.trans hc)

/-- The zero function has every weight. -/
theorem isWeightFunction_zero (d : ℤ) : IsWeightFunction K V d (0 : Γ(V.left, ⊤)) := by
  refine isWeightFunction_iff.mpr fun C _ _ t v c hc => ?_
  have h1 : c = 0 := by
    refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of C)).inv).1 ?_
    exact hc.symm.trans ((map_zero v.left.appTop.hom).trans
      (map_zero (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom).symm)
  rw [h1, mul_zero]
  exact (map_zero (t • v).left.appTop.hom).trans
    (map_zero (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom).symm

/-- The unit function has weight zero. -/
theorem isWeightFunction_one : IsWeightFunction K V 0 (1 : Γ(V.left, ⊤)) := by
  have h := isWeightFunction_const (V := V) (1 : Γ(Spec (CommRingCat.of K), ⊤))
  rwa [map_one] at h

/-- Powers of a weight function. -/
theorem IsWeightFunction.pow {d : ℤ} {a : Γ(V.left, ⊤)} (ha : IsWeightFunction K V d a) (k : ℕ) :
    IsWeightFunction K V (k * d) (a ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact isWeightFunction_one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

/-- A homomorphism from a monoid algebra to the functions on `V` that sends every monomial `x` to a
function of weight `wt x`, and the constants to constants, sends combinations of monomials of weight
`d` to functions of weight `d`. -/
theorem isWeightFunction_of_mem_gradeBy {S : Type*} [AddCommMonoid S] (wt : S → ℤ)
    (h : AddMonoidAlgebra K S →+* Γ(V.left, ⊤))
    (hc : ∀ c, h (algebraMap K _ c) = Scheme.Hom.appTop (Y := Spec (CommRingCat.of K)) V.hom
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c))
    (hw : ∀ x, IsWeightFunction K V (wt x) (h (AddMonoidAlgebra.single x 1))) {d : ℤ}
    {a : AddMonoidAlgebra K S} (ha : a ∈ AddMonoidAlgebra.gradeBy K wt d) :
    IsWeightFunction K V d (h a) := by
  classical
  rw [AddMonoidAlgebra.gradeBy_eq_supported, AddMonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    exact (show wt x = d from hx) ▸ hw x
  | zero =>
    rw [map_zero]
    exact isWeightFunction_zero d
  | add a b _ _ ha hb =>
    rw [map_add]
    exact ha.add hb
  | smul c a _ ha =>
    rw [Algebra.smul_def, map_mul, hc]
    have h1 := (isWeightFunction_const (V := V) ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)).mul ha
    rwa [zero_add] at h1

/-- On an integral affine scheme with an affine good quotient, a quotient of weight functions is a
weight function. -/
theorem IsWeightFunction.of_mul (V Q : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
    [IsIntegral V.left] [IsAffine Q.left] [actV : ModObj (multiplicativeGroupScheme K).X V]
    (q : V ⟶ Q) (hq : actV.smul ≫ q = snd (multiplicativeGroupScheme K).X V ≫ q)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X V Q actV q hq) {d e : ℤ}
    {a m : Γ(V.left, ⊤)} (hm : IsWeightFunction K V e m) (hm₀ : m ≠ 0)
    (h : IsWeightFunction K V (d + e) (a * m)) : IsWeightFunction K V d a := by
  let alg : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, h𝒜, -, hw⟩ := exists_weight_grading K V Q q (congrArg CommaMorphism.left hq) hgood
    fun _ => rfl
  exact (hw d a).mp (mem_graded_of_mul_mem 𝒜 ((hw e m).mpr hm)
    (fun y hy => (mul_eq_zero.mp hy).resolve_right hm₀) ((hw _ _).mpr h))

end HodgeAtoms
