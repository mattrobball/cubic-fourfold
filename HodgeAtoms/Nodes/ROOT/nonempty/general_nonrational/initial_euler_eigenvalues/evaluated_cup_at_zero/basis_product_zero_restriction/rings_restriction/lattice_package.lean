module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.lattice_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.embedding_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.rings_restriction.lattice_value.api

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

set_option maxSynthPendingDepth 3 in
set_option cleanup.letToHave false in
/-- If the image of an element restricts to zero in a package of coefficient rings, then so it does
in any rings equal to that package. -/
theorem coneBulkZeroRestriction_of_package
    {R : Type} [CommRing R] {d : {k : ℕ // 0 < k} → ℕ}
    {S₀ : Type} [CommRing S₀] [Algebra R S₀] {G₀ : ℤ → Submodule R S₀}
    {M₀ : Type} [AddCommMonoid M₀] {deg₀ : M₀ →+ ℤ} {wt₀ : M₀ →+ ℝ}
    (src : ConeBulkCompletionData R S₀ G₀ M₀ deg₀ wt₀ d)
    {S : Type} [CommRing S] [Algebra R S] {G : ℤ → Submodule R S}
    {N : Type} [AddCommMonoid N] (QW : AddSubmonoid N) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ)
    (tgt : ConeBulkCompletionData R S G QW degQ eQ d)
    (f : { f : src.algebra ⟶ tgt.algebra // Function.Injective f })
    (Good : degreewiseBulkCoordinateCompletion src.quotData → Prop)
    (key : ∀ y : src.algebra, Good ((eqToIso src.algebra_eq).toAlgEquiv y) →
      coneBulkZeroRestriction tgt ((eqToIso tgt.algebra_eq).toAlgEquiv (f.1.hom y)) = 0)
    {P₁ P₂ P₃ : Type*} (a : P₁) (b : P₂) (c₀ : P₃) (L RXt : AlgCat R)
    (g : { f : RXt ⟶ tgt.algebra // Function.Injective f })
    (E : Σ (_ R_X R_Xt T : AlgCat R), P₁ × P₂ × { f : R_X ⟶ T // Function.Injective f } ×
      { f : R_Xt ⟶ T // Function.Injective f } × P₃)
    (p : Σ (_ R_X R_Xt T : AlgCat R), { f : R_X ⟶ T // Function.Injective f } ×
      { f : R_Xt ⟶ T // Function.Injective f })
    (hp : p = ⟨L, src.algebra, RXt, tgt.algebra, f, g⟩)
    (hE : E = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, a, b, p.2.2.2.2.1, p.2.2.2.2.2, c₀⟩)
    (T : Σ (QW : AddSubmonoid N) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
      ConeBulkCompletionData R S G QW degQ eQ d)
    (hT : T = ⟨QW, degQ, eQ, tgt⟩)
    (hA : E.2.2.2.1 = coneBulkCompletedAlgebra T.2.2.2) (y : E.2.1)
    (h : E.2.1 = degreewiseBulkCoordinateCompletion src.quotData)
    (hy : Good ((eqToIso h).toAlgEquiv y)) :
    coneBulkZeroRestriction T.2.2.2
      ((eqToIso hA).toAlgEquiv (E.2.2.2.2.2.2.1.1.hom y)) = 0 := by
  subst hp hE hT
  exact key y hy

set_option maxSynthPendingDepth 3 in
set_option cleanup.letToHave false in
/-- The lattice coefficient rings are a package in which the restriction vanishes on every element
represented by cone tensors with no coefficient at a curve class killed by the substitution. -/
theorem blowupLatticePackage_exists
    (A : Type) [AddCommGroup A] (R : Type) [CommRing R]
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW : ∀ q ∈ QW, q.2 2 = 0)
    (hfib : (0, ![1, -1, 0]) ∈ QW ∧ (0, ![0, 1, 0]) ∈ QW)
    (degL : (A × (Fin 3 → ℤ)) →+ ℤ)
    (r : ℕ) (hr : 2 ≤ r) (s : ℕ) (hs : 0 < (s : ℤ)) (degA : ℤ) (hdegA : degA < 0)
    (hcompat : ∀ v : A × (Fin 3 → ℤ),
      degL ((blowupSubstitutionCoordinates A s).1 v) +
        (blowupSubstitutionCoordinates A s).2 v * degA = degL v)
    (hg1 : degL (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1))
    (hg2 : degL (0, ![0, 0, 1]) = 2)
    (eQW : QW →+ ℝ) (hpos : ∀ q : QW, q ≠ 0 → 0 < eQW q) (hnn : ∀ q : QW, 0 ≤ eQW q)
    (hfin : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
    (d : {a : ℕ // 0 < a} → ℕ)
    (φX : (A × (Fin 3 → ℤ)) →+ ℝ) (hφX : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])}, x ≠ 0 → 0 < φX x)
    (φXt : (A × (Fin 3 → ℤ)) →+ ℝ) (hφXt : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])}, x ≠ 0 → 0 < φXt x)
    (CX : AddSubmonoid (A × (Fin 3 → ℤ))) (hCX : CX = QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])})
    (hwX : ∀ c : CX, 0 ≤ (φX.comp CX.subtype) c)
    (laur : LaurentGradedCompletionData R 2 degA)
    (hlaur : laur = laurentGradedCompletion R 2 (by omega) degA hdegA)
    (src : ConeBulkCompletionData R (Polynomial R) (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      CX (degL.comp CX.subtype) (φX.comp CX.subtype) d)
    (hsrc : src = coneBulkGradedCompletion R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      CX (degL.comp CX.subtype) (φX.comp CX.subtype) hwX d) :
    letI := laur.2.1
    letI := laur.2.2.1
    ∃ (tgt : @ConeBulkCompletionData R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 QW
        inferInstance (degL.comp QW.subtype) eQW d) (L RXt : AlgCat R)
      (f : { f : src.algebra ⟶ tgt.algebra // Function.Injective f })
      (g : { f : RXt ⟶ tgt.algebra // Function.Injective f }),
      tgt = @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
        QW inferInstance (degL.comp QW.subtype) eQW hnn d ∧
      (blowupLatticeCoefficientRings A R QW hQW hfib degL r hr s hs degA hdegA hcompat hg1 hg2
        eQW hpos hnn hfin d φX hφX φXt hφXt).1 = ⟨L, src.algebra, RXt, tgt.algebra, f, g⟩ ∧
      ∀ y : src.algebra, (∀ (w : ℤ) (n : ℕ), ∃ z,
          (∀ c : CX, (blowupSubstitutionCoordinates A s).1 c.1 = 0 →
            coneTensorCoefficient (S := Polynomial R) d c (0, ∅) z = 0) ∧
          (src.quotData.quotientTower w).limπ n (degreewiseCompletionComponent src.quotData
              ((eqToIso src.algebra_eq).toAlgEquiv y) w) =
            (src.quotData.quotientTower w).limπ n (degreewiseCompletionComponent src.quotData
              (degreewiseCompletionCanonicalMap src.quotData z) w)) →
        coneBulkZeroRestriction tgt ((eqToIso tgt.algebra_eq).toAlgEquiv (f.1.hom y)) = 0 := by
  obtain ⟨CXt, hCXt⟩ : ∃ C : AddSubmonoid (A × (Fin 3 → ℤ)),
      C = QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])} :=
    ⟨_, rfl⟩
  have hwXt : ∀ c : CXt, 0 ≤ (φXt.comp CXt.subtype) c := by
    intro c
    by_cases hc : (c : A × (Fin 3 → ℤ)) = 0
    · exact (congrArg φXt hc).trans (map_zero φXt) |>.ge
    · exact (hφXt c.1 (hCXt ▸ c.2) hc).le
  have hG := mem_gradeBy_two_iff R
  obtain ⟨srcXt, hsrcXt⟩ : ∃ s : ConeBulkCompletionData R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) CXt (degL.comp CXt.subtype)
      (φXt.comp CXt.subtype) d, s = coneBulkGradedCompletion R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      CXt (degL.comp CXt.subtype) (φXt.comp CXt.subtype) hwXt d := ⟨_, rfl⟩
  have hv := blowupLatticeCoefficientRings_val_of_src A R QW hQW hfib degL r hr s hs degA hdegA hcompat
    hg1 hg2 eQW hpos hnn hfin d φX hφX φXt hφXt CX hCX CXt hCXt hG hwX hwXt laur hlaur
    src hsrc srcXt hsrcXt
  have hk := blowupLatticeEmbeds_zeroRestriction R QW hQW hfib degL r hr s hs degA hdegA hcompat hg1 hg2
    eQW hpos hnn hfin d CX hCX CXt hCXt φX φXt laur (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) hG src
    srcXt
  exact ⟨_, _, _, _, _, rfl, hv, hk⟩

end HodgeAtoms
