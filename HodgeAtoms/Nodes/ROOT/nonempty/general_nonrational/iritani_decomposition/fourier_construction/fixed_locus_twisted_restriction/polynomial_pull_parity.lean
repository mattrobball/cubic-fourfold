module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coord_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public section
namespace HodgeAtoms
open AlgebraicTopology.Singular
set_option quotPrecheck false in
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom

/-- Ordinary polynomial pullback commutes with parity and preserves each sign. -/
theorem bigJFixed_polynomial_pull_parity {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (p : Polynomial (OrdinaryCohomologyRing Y ℂ)) :
    let g := (ordinaryCohomologyPullback ℂ f).toRingHom
    (p.map θ(Y)).map g = (p.map g).map θ(X) ∧
      ∀ d : ℕ, p.map θ(Y) = (-1 : ℂ)^d • p →
        (p.map g).map θ(X) = (-1 : ℂ)^d • p.map g := by
  intro g
  have nat : (p.map θ(Y)).map g = (p.map g).map θ(X) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro a
    change ordinaryCohomologyPullback ℂ f (ordinaryCohomologyParity Y a) =
      ordinaryCohomologyParity X (ordinaryCohomologyPullback ℂ f a)
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | of n a =>
      rw [ordinaryCohomologyParity_of, map_smul, ordinaryCohomologyPullback_of,
        ordinaryCohomologyParity_of]
  refine ⟨nat, fun d h => ?_⟩
  rw [← nat, h]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map]
  exact map_smul (ordinaryCohomologyPullback ℂ f) _ _

end HodgeAtoms
