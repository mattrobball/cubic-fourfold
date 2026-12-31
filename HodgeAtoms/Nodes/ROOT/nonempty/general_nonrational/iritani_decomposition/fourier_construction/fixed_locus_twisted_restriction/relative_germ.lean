module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_germ
import Mathlib.Tactic.Ring

public section
open IsLocalRing
namespace HodgeAtoms

/-- A tame periodic automorphism over a base ring which is the identity
modulo a proper extended ideal acts trivially on the local ring itself. -/
theorem bigJFixed_relative_germ {A R : Type*} [CommRing A] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (p : A →+* R) (J : Ideal A)
    (hJ : J.map p ≠ ⊤) (f : R →+* R) (hf : ∀ a, f (p a) = p a)
    (res : ∀ x, f x - x ∈ J.map p)
    (N : ℕ) (unit : IsUnit (N : R)) (period : ∀ x, f^[N] x = x) :
    f = RingHom.id R := by
  let I := J.map p
  have cot (x) (hx : x ∈ I) : f x - x ∈ I ^ 2 := by
    change x ∈ Submodule.span R (p '' (J : Set A)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,_,rfl⟩ := hx
      rw [hf,sub_self]; exact zero_mem _
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add,add_sub_add_comm]
      exact add_mem hu hv
    | smul r y hy ih =>
      change y ∈ I at hy
      rw [smul_eq_mul,map_mul,show f r * f y - r * y = f r * (f y - y) + (f r - r) * y by ring]
      exact add_mem ((I ^ 2).mul_mem_left _ ih) (by rw [sq]; exact Ideal.mul_mem_mul (res r) hy)
  ext x
  change f x = x
  apply sub_eq_zero.mp
  change f x - x ∈ (⊥ : Ideal R)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing I hJ, Submodule.mem_iInf]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    exact bigJFixed_torsion_step I f n (bigJFixed_tangent_power I f res cot n) x ih N unit (period x)

end HodgeAtoms
