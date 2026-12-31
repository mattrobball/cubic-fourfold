module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Derivation
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Etale.Basic
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Node.Differential
import TauCeti.RingTheory.FittingIdeal.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_persistence

public section

open TauCeti TauCeti.NodeAlgebra IsLocalRing

namespace HodgeAtoms

/-- Compare two formally étale node charts on a common local ring. If their
branch cotangent scalars have nontrivial product, the node persists. -/
theorem bigJFixed_etale_node {R : Type*} [CommRing R] (a : R)
    {B : Type*} [CommRing B] [IsLocalRing B] [Algebra R B] [IsLocalHom (algebraMap R B)]
    [Algebra (NodeAlgebra R a) B] [IsScalarTower R (NodeAlgebra R a) B]
    [Algebra.FormallyEtale (NodeAlgebra R a) B] [Module.Flat (NodeAlgebra R a) B]
    (φ : NodeAlgebra R a →ₐ[R] B) (hφ : φ.toRingHom.FormallyEtale)
    (hn : ∀ i, residue B (algebraMap (NodeAlgebra R a) B (coord a i)) = 0)
    (w : Fin 2 → ResidueField B) (hw : w 0 * w 1 ≠ 1)
    (hd : ∀ (D : Derivation R B (ResidueField B)) i,
      D (φ (coord a i)) = w i * D (algebraMap (NodeAlgebra R a) B (coord a i))) :
    a = 0 := by
  let A := NodeAlgebra R a
  let f := algebraMap A B
  let x := fun i => f (coord a i)
  have : Module.Finite B Ω[B⁄R] :=
    .equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B)
  have fit (g : A →ₐ[R] B) (hg : g.toRingHom.FormallyEtale) :
      fittingIdeal B Ω[B⁄R] 1 = Ideal.span {g (coord a 0), g (coord a 1)} := by
    let : Algebra A B := g.toRingHom.toAlgebra
    have : IsScalarTower R A B := .of_algebraMap_eq fun r => (g.commutes r).symm
    have : Algebra.FormallyEtale A B := hg
    rw [IsBaseChange.fittingIdeal_eq_map (KaehlerDifferential.isBaseChange_of_formallyEtale R A B),
      fittingIdeal_differential_one, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  have mem (i : Fin 2) : φ (coord a i) ∈ Ideal.span {x 0, x 1} := by
    have h : fittingIdeal B Ω[B⁄R] 1 = Ideal.span {x 0, x 1} :=
      fit (IsScalarTower.toAlgHom R A B) (RingHom.formallyEtale_algebraMap.mpr (inferInstance : Algebra.FormallyEtale A B))
    rw [← h, fit φ hφ]
    apply Ideal.subset_span
    fin_cases i <;> simp
  obtain ⟨b, c, hx⟩ := Ideal.mem_span_pair.mp (mem 0)
  obtain ⟨d, e, hy⟩ := Ideal.mem_span_pair.mp (mem 1)
  have tangent (v : Fin 2 → ResidueField B) :
      ∃ D : Derivation R B (ResidueField B), ∀ i, D (x i) = v i := by
    have hv : v ∈ DerivationValues a := by
      rw [mem_derivationValues_iff]
      simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (NodeAlgebra R a) B (ResidueField B),
        ResidueField.algebraMap_eq, hn, zero_mul, add_zero]
    let D := (derivationEquivValues a).symm ⟨v, hv⟩
    refine ⟨D.extendOfFormallyEtale B, fun i => ?_⟩
    change D.extendOfFormallyEtale B (algebraMap A B (coord a i)) = _
    rw [Derivation.extendOfFormallyEtale_algebraMap, derivationEquivValues_symm_apply]
  have calcD (D : Derivation R B (ResidueField B)) (r s : B) (i : Fin 2)
      (h : r * x 0 + s * x 1 = φ (coord a i)) :
      residue B r * D (x 0) + residue B s * D (x 1) = w i * D (x i) := by
    have h' := congrArg D h
    rw [map_add, D.leibniz, D.leibniz, hd] at h'
    have hx' (j) : residue B (x j) = 0 := hn j
    simpa only [Algebra.smul_def, ResidueField.algebraMap_eq, hx', zero_mul, add_zero] using h'
  obtain ⟨D, hD⟩ := tangent ![1, 0]
  obtain ⟨E, hE⟩ := tangent ![0, 1]
  have hb : residue B b = w 0 := by simpa [hD] using calcD D b c 0 hx
  have hc : residue B c = 0 := by simpa [hE] using calcD E b c 0 hx
  have he : residue B e = w 1 := by simpa [hE] using calcD E d e 1 hy
  refine bigJFixed_node_persistence a (B := B) ?_ hn b c d e ?_ ?_
  · rw [← IsScalarTower.algebraMap_eq]
    infer_instance
  · simpa only [map_add, map_mul, hb, hc, he, zero_mul, add_zero] using hw
  · change (b*x 0 + c*x 1) * (d*x 0 + e*x 1) = f (coord a 0) * f (coord a 1)
    rw [hx, hy, ← map_mul, ← map_mul, coord_zero_mul_coord_one, φ.commutes]
    exact IsScalarTower.algebraMap_apply R A B a

end HodgeAtoms
