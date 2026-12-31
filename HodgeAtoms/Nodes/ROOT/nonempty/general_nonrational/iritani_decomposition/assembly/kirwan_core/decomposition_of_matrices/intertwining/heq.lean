module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import Mathlib.Basic.Logic.Basic

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

/-- An element of an additive submonoid of a fixed additive monoid made from the same ambient
point is heterogeneously equal across an equality of the submonoids. -/
theorem heq_subtype_of_val_eq {M : Type*} [AddCommMonoid M] {s s' : AddSubmonoid M}
    (hss : s = s') {a b : M} (h : a = b) {ha : a ∈ s} {hb : b ∈ s'} :
    HEq (⟨a, ha⟩ : s) (⟨b, hb⟩ : s') := by
  subst hss h
  rfl

/-- An equality of points carrying an equality of their completion algebras is the
heterogeneous equality that the completion equivalence transports. -/
theorem eqToIso_toAlgEquiv_apply_of_heq_single {A B : AlgCat ℂ} (h : A = B) {a : ↥A} {b : ↥B}
    (hab : HEq a b) : (eqToIso h).toAlgEquiv a = b := by
  subst h
  exact eq_of_heq hab

/-- The equivalence of a transitivity of completion algebra equalities is the composition of the
equivalences. -/
theorem eqToIso_trans_toAlgEquiv {A0 D R0 : AlgCat ℂ} (hAD : A0 = D) (hDR : D = R0) (x : ↥A0) :
    (eqToIso hDR).toAlgEquiv ((eqToIso hAD).toAlgEquiv x) =
      (eqToIso (hAD.trans hDR)).toAlgEquiv x := by
  cases hAD
  cases hDR
  have hfun : (eqToIso (rfl : A0 = A0)).toAlgEquiv = AlgEquiv.refl := by
    ext y
    rfl
  change (eqToIso (rfl : A0 = A0)).toAlgEquiv ((eqToIso (rfl : A0 = A0)).toAlgEquiv x) =
    (eqToIso (rfl : A0 = A0)).toAlgEquiv x
  simp only [hfun]
  rfl

/-- The generators of the completion of two equal cone-bulk completion packages, and their
applications to heterogeneously equal curve monoid points, are heterogeneously equal. The two
packages are variables and the equality is substituted by `cases`. -/
theorem laurentConeBulkGenerators_transport {Λ : Type} [AddCommGroup Λ] (du : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 du) (d : {a : ℕ // 0 < a} → ℕ)
    {p q : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
      @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        QW inferInstance degQ eQ d}
    (h : p = q) :
    HEq (laurentConeBulkGenerators du laur p.1 p.2.1 p.2.2.1 d p.2.2.2).1
        (laurentConeBulkGenerators du laur q.1 q.2.1 q.2.2.1 d q.2.2.2).1 ∧
    HEq (laurentConeBulkGenerators du laur p.1 p.2.1 p.2.2.1 d p.2.2.2).2.1
        (laurentConeBulkGenerators du laur q.1 q.2.1 q.2.2.1 d q.2.2.2).2.1 ∧
    (∀ (j : p.1) (c : q.1), HEq j c →
      HEq ((laurentConeBulkGenerators du laur p.1 p.2.1 p.2.2.1 d p.2.2.2).2.2.1 j)
          ((laurentConeBulkGenerators du laur q.1 q.2.1 q.2.2.1 d q.2.2.2).2.2.1 c)) ∧
    (∀ k, HEq ((laurentConeBulkGenerators du laur p.1 p.2.1 p.2.2.1 d p.2.2.2).2.2.2 k)
          ((laurentConeBulkGenerators du laur q.1 q.2.1 q.2.2.1 d q.2.2.2).2.2.2 k)) := by
  cases h
  refine ⟨HEq.rfl, HEq.rfl, fun j c hjc => ?_, fun k => HEq.rfl⟩
  rw [eq_of_heq hjc]

/-- The algebra equivalence induced by an equality of completion algebras is the same as the
one induced, after promoting the algebras to `AlgCat` objects by the coercion, by the equality
of those objects. -/
theorem intertwining_congrArg_algCat_of_toAlgEquiv {A B : AlgCat ℂ} (h : A = B) :
    (eqToIso (congrArg (fun A : AlgCat ℂ => AlgCat.of ℂ (A : Type)) h)).toAlgEquiv =
      (eqToIso h).toAlgEquiv := by
  cases h
  rfl

end HodgeAtoms
