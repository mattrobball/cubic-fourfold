module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperGrading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings






@[blueprint "cone_bulk_super_parity_involutive"]
theorem coneBulkSuperParityMap_involutive (R : Type) [CommRing R]
    (d : PNat → ℕ) :
    Function.Involutive (coneBulkSuperParityMap R d) := by
  intro x
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a b
    rw [coneBulkSuperParityMap_tmul, coneBulkSuperParityMap_tmul]
    rw [CliffordAlgebra.involute_involute]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- The native exterior grade involution is involutive. -/
theorem natConeBulkSuperParityMap_involutive (R : Type) [CommRing R] (d : PNat → ℕ) :
    Function.Involutive (natBulkSuperParityMap R d) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [natBulkSuperParityMap_tmul, natBulkSuperParityMap_tmul,
      CliffordAlgebra.involute_involute]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem natConeBulkSuperParityMap_preservesGrading
    (R : Type) [CommRing R] (d : PNat → ℕ)
    (w : ℤ) (b : NatBulkSuperPolynomialAlgebra R d)
    (hb : b ∈ (natConeBulkSuperGrading R d).piece w) :
    natBulkSuperParityMap R d b ∈ (natConeBulkSuperGrading R d).piece w := by
  let E := {a : PNat // Even (d a)}
  let O := {a : PNat // Odd (d a)}
  let B :=
    (MvPolynomial.basisMonomials E R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
  have hbasis : ∀ mb, natBulkSuperParityMap R d (B mb) =
      ((-1 : R) ^ mb.2.card) • B mb := fun mb => by
    rw [show B mb = (MvPolynomial.basisMonomials E R) mb.1 ⊗ₜ[R]
        (Finsupp.basisSingleOne.ExteriorAlgebra) mb.2 from
      Module.Basis.tensorProduct_apply _ _ _ _]
    rw [natBulkSuperParityMap_tmul]
    simp [TauCeti.ExteriorAlgebra.involute_basis]
  rw [natConeBulkSuperGrading_piece] at hb ⊢
  refine Submodule.iSup_induction
    (fun p : ZMod 2 => CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p))
    (motive := fun x => natBulkSuperParityMap R d x ∈
      ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)) hb ?_ ?_ ?_
  · intro p x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨mb, hmb, rfl⟩
      rw [hbasis]
      exact (⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).smul_mem _
        ((le_iSup (fun q : ZMod 2 =>
          CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, q)) p)
          (Submodule.subset_span ⟨mb, hmb, rfl⟩))
    · rw [map_zero]; exact (⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).zero_mem
    · intro u v _ _ hu hv; rw [map_add]; exact
        (⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact
        (⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).smul_mem c hu
  · rw [map_zero]; exact (⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).zero_mem
  · intro u v hu hv; rw [map_add]; exact
      (⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).add_mem hu hv

theorem natConeBulkSuperParityMap_preservesFiltration
    (R : Type) [CommRing R] (d : PNat → ℕ)
    (n : ℕ) (b : NatBulkSuperPolynomialAlgebra R d)
    (hb : b ∈ (superPolyBulkFiltration R d).1 n) :
    natBulkSuperParityMap R d b ∈ (superPolyBulkFiltration R d).1 n := by
  let E := {a : PNat // Even (d a)}
  let O := {a : PNat // Odd (d a)}
  let B :=
    (MvPolynomial.basisMonomials E R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
  have hbasis : ∀ mb, natBulkSuperParityMap R d (B mb) =
      ((-1 : R) ^ mb.2.card) • B mb := fun mb => by
    rw [show B mb = (MvPolynomial.basisMonomials E R) mb.1 ⊗ₜ[R]
        (Finsupp.basisSingleOne.ExteriorAlgebra) mb.2 from
      Module.Basis.tensorProduct_apply _ _ _ _]
    rw [natBulkSuperParityMap_tmul]
    simp [TauCeti.ExteriorAlgebra.involute_basis]
  have hrepr : ∀ (x : NatBulkSuperPolynomialAlgebra R d) (mb : (E →₀ ℕ) × Finset O),
      B.repr (natBulkSuperParityMap R d x) mb =
        (-1 : R) ^ mb.2.card * B.repr x mb := by
    intro x mb
    conv_lhs => rw [← B.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
      ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, hbasis,
      smul_comm (B.repr x _), map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single mb]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot
      simp [Finsupp.notMem_support_iff.mp hnot]
  have hfiltration := (superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 n
  refine (hfiltration (natBulkSuperParityMap R d b)).2 fun mb hmb => ?_
  let i : (E →₀ ℕ) × Finset O := mb
  have hz : B.repr b i = 0 := (hfiltration b).1 hb mb hmb
  calc
    _ = (-1 : R) ^ i.2.card * B.repr b i := hrepr b i
    _ = 0 := by rw [hz, mul_zero]

/-- Casting the parity indices commutes with the exterior grade involution. -/
theorem bulkSuperParityAlgEquiv_map_involute (R : Type) [CommRing R] (d : PNat → ℕ)
    (x : NatBulkSuperPolynomialAlgebra R d) :
    bulkSuperParityAlgEquiv R d (natBulkSuperParityMap R d x) =
      coneBulkSuperParityMap R d (bulkSuperParityAlgEquiv R d x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [natBulkSuperParityMap_tmul, bulkSuperParityAlgEquiv_tmul,
      bulkSuperParityAlgEquiv_tmul, coneBulkSuperParityMap_tmul]
    congr 1
    exact ExteriorAlgebra.map_involute _ b

theorem coneBulkSuperParityMap_preservesGrading
    (R : Type) [CommRing R] (d : PNat → ℕ) (w : ℤ) (b : ConeBulkSuperPoly R d)
    (hb : b ∈ (coneBulkSuperGrading R d).piece w) :
    coneBulkSuperParityMap R d b ∈ (coneBulkSuperGrading R d).piece w := by
  rw [coneBulkSuperGrading_piece] at hb ⊢
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hb
  rw [AlgEquiv.toLinearMap_apply, ← bulkSuperParityAlgEquiv_map_involute]
  exact Submodule.mem_map_of_mem
    (natConeBulkSuperParityMap_preservesGrading R d w x hx)

theorem coneBulkSuperParityMap_preservesFiltration
    (R : Type) [CommRing R] (d : PNat → ℕ) (n : ℕ) (b : ConeBulkSuperPoly R d)
    (hb : b ∈ coneBulkSuperFiltration R d n) :
    coneBulkSuperParityMap R d b ∈ coneBulkSuperFiltration R d n := by
  rw [mem_coneBulkSuperFiltration] at hb ⊢
  let e := bulkSuperParityAlgEquiv R d
  have h := bulkSuperParityAlgEquiv_map_involute R d (e.symm b)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [← h, AlgEquiv.symm_apply_apply]
  exact natConeBulkSuperParityMap_preservesFiltration R d n (e.symm b) hb

end HodgeAtoms
