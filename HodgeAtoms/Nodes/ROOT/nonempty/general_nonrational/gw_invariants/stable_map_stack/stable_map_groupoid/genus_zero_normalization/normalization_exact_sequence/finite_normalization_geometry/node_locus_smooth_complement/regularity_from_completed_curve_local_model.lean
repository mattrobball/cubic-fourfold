module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement

noncomputable section

universe u

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.regularity_from_completed_curve_local_model"]
theorem regularity_from_completed_curve_local_model
    {k : Type u} [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (ρ : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [LocallyOfFiniteType ρ] [QuasiCompact ρ] [IsReduced D]
    {x : D} (hx : IsClosed ({x} : Set D)) :
    letI : (ρ x).asIdeal.IsPrime := (ρ x).isPrime
    letI : Algebra k (D.presheaf.stalk x) :=
      RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (ρ x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (ρ x).asIdeal))))
    let C := AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
      (D.presheaf.stalk x)
    letI : IsNoetherianRing (CommRingCat.of k) := inferInstance
    letI : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of k))) :=
      isLocallyNoetherian_Spec.mpr inferInstance
    letI : LocallyOfFinitePresentation ρ :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType).2 ‹LocallyOfFiniteType ρ›
    Nonempty (AlgEquiv k C (PowerSeries k)) → x ∈ ρ.smoothLocus := by
  dsimp only
  rintro ⟨e⟩
  letI : (ρ x).asIdeal.IsPrime := (ρ x).isPrime
  letI : Algebra k (D.presheaf.stalk x) :=
    RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
      ((Spec.stalkIso (CommRingCat.of k) (ρ x)).inv.hom.comp
        (algebraMap k (Localization.AtPrime (ρ x).asIdeal))))
  have : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of k))) :=
    isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hC : IsRegularLocalRing
      (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
        (D.presheaf.stalk x)) :=
    IsRegularLocalRing.of_ringEquiv (R := PowerSeries k)
      ({ toEquiv := e.toEquiv, map_mul' := e.map_mul', map_add' := e.map_add' } :
        AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
          (D.presheaf.stalk x) ≃+* PowerSeries k).symm
  have hR : IsRegularLocalRing (D.presheaf.stalk x) :=
    (TauCeti.AdicCompletion.isRegularLocalRing_iff le_rfl).mp hC
  exact (Scheme.mem_smoothLocus_iff_isRegularAt ρ x).mpr hR

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement
