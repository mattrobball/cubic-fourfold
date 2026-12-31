module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.RegularSmooth.RegularImpliesSmooth
public import Mathlib.Algebra.Field.ULift

public section

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.dedekind_finite_type_smooth_rel_dim_one.regular_finite_type_smooth.regular_local_ring_smooth_at"]
theorem regular_local_ring_smooth_at
    (k B : Type*) [Field k] [CharZero k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B]
    (p : Ideal B) [p.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) :
    Algebra.IsSmoothAt k p := by
  let K := ULift.{u_2} k
  let S := ULift.{u_1} B
  let : Algebra K S := ULift.algebra' k S
  let : IsScalarTower k K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k S :=
    Algebra.FiniteType.of_surjective (ULift.algEquiv (R := k) (A := B)).symm.toAlgHom
      (ULift.algEquiv (R := k) (A := B)).symm.surjective
  have : Algebra.FiniteType K S := Algebra.FiniteType.of_restrictScalars_finiteType k K S
  let q : Ideal S := p.comap (ULift.ringEquiv : S ≃+* B).toRingHom
  let e : Localization.AtPrime q ≃ₐ[k] Localization.AtPrime p :=
    Localization.localAlgEquiv q p (ULift.algEquiv (R := k) (A := B)) rfl
  have : IsRegularLocalRing (Localization.AtPrime p) := hreg
  have : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm
  have : PerfectField K := PerfectField.of_ringEquiv (ULift.ringEquiv : K ≃+* k).symm
  have : Algebra.IsSmoothAt K q :=
    Algebra.IsSmoothAt.of_isRegularLocalRing_of_perfectField (k := K) (S := S) q
  have : Algebra.FormallySmooth k K :=
    Algebra.FormallySmooth.of_equiv (ULift.algEquiv (R := k) (A := k)).symm
  have : Algebra.FormallySmooth k (Localization.AtPrime q) :=
    Algebra.FormallySmooth.comp k K (Localization.AtPrime q)
  exact Algebra.FormallySmooth.of_equiv e
