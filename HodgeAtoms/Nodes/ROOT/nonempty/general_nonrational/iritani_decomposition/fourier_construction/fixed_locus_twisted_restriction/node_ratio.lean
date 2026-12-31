module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parameter_ratio
public import TauCeti.RingTheory.Node.Jacobian.Locus
import StacksFrontier.RingTheory.Flat.QuotientMap

public section
open TauCeti NodeAlgebra
namespace HodgeAtoms

/-- A function of the base in the coordinate ideal on a flat node
neighbourhood is a multiple of the smoothing parameter locally at each
test point through the origin. -/
theorem bigJFixed_node_ratio {R B S : Type} [CommRing R] [CommRing B] [CommRing S]
    (t u : R) (f : NodeAlgebra R t →+* B) (hf : f.Flat)
    (hu : f (algebraMap R _ u) ∈ Ideal.span {f (coord t 0), f (coord t 1)})
    (q : B →+* S) (hx : q (f (coord t 0)) = 0) (hy : q (f (coord t 1)) = 0)
    (p : Ideal S) (hp : p ≠ ⊤) :
    ∃ a r : R, q (f (algebraMap R _ a)) ∉ p ∧ a * u = r * t := by
  let J := (jacobianIdeal t).map f
  have hJ : J = Ideal.span {f (coord t 0), f (coord t 1)} := by
    unfold J
    rw [jacobianIdeal_def,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  let e := (jacobianQuotientEquiv t).symm
  let φ := (Ideal.quotientMap J f Ideal.le_comap_map).comp e.toRingHom
  have hφ : φ.Flat := RingHom.Flat.comp (.of_bijective e.bijective)
    (Stacks.RingHom.flat_quotientMap f hf _)
  have H (z : R) : φ (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk J (f (algebraMap R _ z)) := by
    unfold φ
    rw [RingHom.comp_apply]
    change Ideal.quotientMap J f _ ((jacobianQuotientEquiv t).symm _) = _
    rw [jacobianQuotientEquiv_symm_mk]
    rfl
  have hq : J ≤ RingHom.ker q := by
    rw [hJ,Ideal.span_le]
    intro x h
    rcases h with rfl|h
    · exact hx
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hy
  let v := Ideal.Quotient.lift J q hq
  have hv : p.comap v ≠ ⊤ := by
    rw [Ne,Ideal.eq_top_iff_one,Ideal.mem_comap,map_one,← Ideal.eq_top_iff_one]
    exact hp
  obtain ⟨a,r,ha,hr⟩ := bigJFixed_parameter_ratio t u φ hφ
    (by rw [H,Ideal.Quotient.eq_zero_iff_mem,hJ]; exact hu) _ hv
  rw [H] at ha
  exact ⟨a,r,ha,hr⟩
end HodgeAtoms
