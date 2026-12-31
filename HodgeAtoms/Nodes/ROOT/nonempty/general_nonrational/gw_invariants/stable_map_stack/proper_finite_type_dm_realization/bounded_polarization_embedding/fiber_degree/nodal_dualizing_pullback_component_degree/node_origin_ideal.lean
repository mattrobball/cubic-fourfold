module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.MvPolynomial.Ideal

public section

open IsLocalRing MvPolynomial

namespace HodgeAtoms

/-- On an étale chart of the plane the two coordinates generate the maximal ideal of the local
ring at every point over the origin. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_origin_ideal"]
theorem maximalIdeal_localization_eq_span_coordinates {K E : Type*} [Field K] [CommRing E]
    [Algebra (MvPolynomial (Fin 2) K) E] [Algebra.Etale (MvPolynomial (Fin 2) K) E]
    (w : Ideal E) [w.IsPrime]
    (hX : ∀ j : Fin 2, algebraMap (MvPolynomial (Fin 2) K) E (X j) ∈ w) :
    maximalIdeal (Localization.AtPrime w) =
      Ideal.span {algebraMap E (Localization.AtPrime w) (algebraMap (MvPolynomial (Fin 2) K) E (X 0)),
        algebraMap E (Localization.AtPrime w) (algebraMap (MvPolynomial (Fin 2) K) E (X 1))} := by
  let P := MvPolynomial (Fin 2) K
  let p : Ideal P := w.comap (algebraMap P E)
  have hp : p.IsPrime := Ideal.comap_isPrime (algebraMap P E) w
  have hpvars : p = Ideal.span {X 0, X 1} := by
    rw [← idealOfVars_fin_two K]
    refine ((isMaximal_idealOfVars (Fin 2) K).eq_of_le hp.ne_top ?_).symm
    rw [idealOfVars_fin_two, Ideal.span_le]
    rintro x (rfl | rfl)
    · exact hX 0
    · exact hX 1
  let Ew := Localization.AtPrime w
  letI : Algebra (Localization.AtPrime p) Ew :=
    (Localization.localRingHom p w (algebraMap P E) rfl).toAlgebra
  have : IsScalarTower P (Localization.AtPrime p) Ew := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [RingHom.algebraMap_toAlgebra, Localization.localRingHom_to_map]
    exact IsScalarTower.algebraMap_apply P E Ew x
  have : w.LiesOver p := ⟨rfl⟩
  rw [← Algebra.IsUnramifiedAt.map_eq P p w, hpvars, Ideal.map_span, Set.image_pair,
    IsScalarTower.algebraMap_apply P E Ew, IsScalarTower.algebraMap_apply P E Ew]

end HodgeAtoms
