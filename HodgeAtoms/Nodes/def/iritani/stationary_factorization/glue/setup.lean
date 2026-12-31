module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Data.Finsupp.Weight

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped Classical

namespace HodgeAtoms

/-- The ambient additive group of effective numerical curve classes on a smooth projective
complex variety. -/
abbrev glueCurveGroup (Z : SmoothProjectiveComplexVariety) : Type :=
  oneCycleGroup Z.over.left ⧸
    (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.over.left,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Z.over.hom L).ker)

/-- The admissible exponent cone on a finite set of bulk variables: curve class in `D` and
nonnegative loop power. -/
def glueCone {N : Type*} [AddCommGroup N] (D : AddSubmonoid N) {B : Type*}
    (U : Finset B) : AddSubmonoid ((N × ℤ) × (U →₀ ℕ)) where
  carrier := {g | g.1.1 ∈ D ∧ 0 ≤ g.1.2}
  zero_mem' := ⟨D.zero_mem, le_rfl⟩
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨D.add_mem ha1 hb1, ?_⟩
    change 0 ≤ a.1.2 + b.1.2
    omega

/-- Membership in the admissible exponent cone. -/
theorem glueCone_mem {N : Type*} [AddCommGroup N] (D : AddSubmonoid N) {B : Type*}
    (U : Finset B) (g : (N × ℤ) × (U →₀ ℕ)) :
    g ∈ glueCone D U ↔ g.1.1 ∈ D ∧ 0 ≤ g.1.2 := Iff.rfl

/-- The weight on exponent data for a finite set of bulk variables, from a curve-class grading
`ν` and bulk weights `w`. -/
noncomputable def glueWeight {N : Type*} [AddCommGroup N] {B : Type*}
    (ν : N →+ ℤ) (w : B → ℤ) (U : Finset B) :
    ((N × ℤ) × (U →₀ ℕ)) →+ ℤ :=
  (ν.comp ((AddMonoidHom.fst N ℤ).comp (AddMonoidHom.fst (N × ℤ) (U →₀ ℕ)))) +
    ((-2 : ℤ) • ((AddMonoidHom.snd N ℤ).comp (AddMonoidHom.fst (N × ℤ) (U →₀ ℕ)))) +
    ((Finsupp.weight (R := ℕ) (fun u : U => w u.1)).comp
      (AddMonoidHom.snd (N × ℤ) (U →₀ ℕ)))

/-- Evaluation formula for `glueWeight`. -/
theorem glueWeight_apply {N : Type*} [AddCommGroup N] {B : Type*}
    (ν : N →+ ℤ) (w : B → ℤ) (U : Finset B) (g : (N × ℤ) × (U →₀ ℕ)) :
    glueWeight ν w U g =
      ν g.1.1 - 2 * g.1.2 + g.2.sum (fun u c => (c : ℤ) * w u.1) := by
  simp [glueWeight, Finsupp.weight_apply]
  ring

/-- Weight compatibility under an order embedding of bulk variables preserving the underlying
elements. -/
theorem glueWeight_embDomain {N : Type*} [AddCommGroup N] {B : Type*} [LinearOrder B]
    (ν : N →+ ℤ) (w : B → ℤ) {U₁ U₂ : Finset B}
    (ι : U₁ ↪o U₂) (hι : ∀ u, (ι u).1 = u.1)
    (g : (N × ℤ) × (U₁ →₀ ℕ)) :
    glueWeight ν w U₂ (g.1, g.2.embDomain ι.toEmbedding) = glueWeight ν w U₁ g := by
  rw [glueWeight_apply, glueWeight_apply]
  congr 1
  rw [Finsupp.embDomain_eq_mapDomain]
  rw [Finsupp.sum_mapDomain_index_inj ι.toEmbedding.injective]
  refine Finsupp.sum_congr fun u _ => ?_
  simp [hι u]

end HodgeAtoms
