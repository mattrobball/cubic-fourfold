module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.RestrictMeromorphic
public import StacksFrontier.RingTheory.Flat.HenselianFlatFiniteColimit
public import Oka.Topology.Sheaves.Stalks
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.graph_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.minor_pair_of_linearIndependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_algebra_lift_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_algebra_lift_coordinates_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_power_three_basis_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.chart_vertical_submodule_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.chart_form_section_coefficients_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.basis_of_ringEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.basis_stalk_repr_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.dual_number_eval_coeff_snd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.closed_point_residue_field_equiv_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.closed_point_residue_field_equiv_base_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.lift_mem_homogeneousSubmodule_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_power_three_map_eq_zero

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

local notation "BinaryPolynomial" => MvPolynomial (Fin 2) ℂ

/-- On the chart spectrum at the prime of `gℂ`, construct the chart-to-stalk ring map and
the stalk-to-localized-ring isomorphism compatible with `gℂ`. -/
@[blueprint "fano_graph_section_stalk_eval"]
theorem fano_graph_section_stalk_eval
    {G : Scheme} [G.Over (Spec (CommRingCat.of ℂ))] (x : G)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (gℂ : A →ₐ[ℂ] ℂ)
    (r : IsLocalRing.ResidueField (G.presheaf.stalk x) ≃+* ℂ)
    (hr : ∀ c : ℂ, r (IsLocalRing.residue (G.presheaf.stalk x)
      (algebraMap ℂ (G.presheaf.stalk x) c)) = c)
    (y : Spec (CommRingCat.of A))
    [hy_prime : y.asIdeal.IsPrime]
    (hy_asIdeal : y.asIdeal = RingHom.ker (gℂ : A →+* ℂ))
    (fchart : Spec (CommRingCat.of A) ⟶ G)
    [fchart.IsOver (Spec (CommRingCat.of ℂ))]
    (hxf : fchart y = x)
    (fRing : G.presheaf.stalk (fchart y) ≃+*
      (Spec (CommRingCat.of A)).presheaf.stalk y)
    (hfRing_apply : ∀ z, fRing z = fchart.stalkMap y z) :
    letI hDlocA : Algebra A ((Spec (CommRingCat.of A)).presheaf.stalk y) :=
      (AlgebraicGeometry.StructureSheaf.toStalk A y).hom.toAlgebra
    letI hDlocC : Algebra ℂ ((Spec (CommRingCat.of A)).presheaf.stalk y) :=
      AlgebraicGeometry.Scheme.stalkBaseAlgebra ℂ (Spec (CommRingCat.of A)) y
    ∃ (χA : A →+* G.presheaf.stalk x)
      (toDlocEquiv : G.presheaf.stalk x ≃+*
        (Spec (CommRingCat.of A)).presheaf.stalk y),
      (∀ a : A, χA a =
        (G.presheaf.stalkCongr (Inseparable.of_eq hxf)).commRingCatIsoToRingEquiv
          (fRing.symm (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y) a))) ∧
      (∀ a : A, toDlocEquiv (χA a) =
        algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y) a) ∧
      (∀ a : A, r (IsLocalRing.residue (G.presheaf.stalk x) (χA a)) = gℂ a)
 := by
  classical
  let Dloc := (Spec (CommRingCat.of A)).presheaf.stalk y
  letI hDlocAlg : Algebra A Dloc :=
    (AlgebraicGeometry.StructureSheaf.toStalk A y).hom.toAlgebra
  letI hDlocC : Algebra ℂ Dloc :=
    AlgebraicGeometry.Scheme.stalkBaseAlgebra ℂ (Spec (CommRingCat.of A)) y
  haveI hDlocLoc : IsLocalization y.asIdeal.primeCompl Dloc :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk A y
  let Rf := G.presheaf.stalk (fchart y)
  let eCongR : Rf ≃+* G.presheaf.stalk x :=
    (G.presheaf.stalkCongr (Inseparable.of_eq hxf)).commRingCatIsoToRingEquiv
  let χA : A →+* G.presheaf.stalk x :=
    eCongR.toRingHom.comp (fRing.symm.toRingHom.comp (algebraMap A Dloc))
  have hχ_base : ∀ c : ℂ,
      χA (algebraMap ℂ A c) = algebraMap ℂ (G.presheaf.stalk x) c := by
    intro c
    change eCongR (fRing.symm (algebraMap A Dloc (algebraMap ℂ A c))) =
      algebraMap ℂ (G.presheaf.stalk x) c
    have hconst : algebraMap A Dloc (algebraMap ℂ A c) = algebraMap ℂ Dloc c := by
      change (AlgebraicGeometry.StructureSheaf.toStalk A y).hom (algebraMap ℂ A c) =
        Scheme.baseRingToStalk ℂ (Spec (CommRingCat.of A)) y c
      rw [Scheme.baseRingToStalk_apply]
      change (Spec (CommRingCat.of A)).presheaf.germ (C := CommRingCat) ⊤ y trivial
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap ℂ A c)) =
        (Spec (CommRingCat.of A)).presheaf.germ (C := CommRingCat) ⊤ y trivial
          (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (CommRingCat.of A)) c)
      congr 1
      rw [TauCeti.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_Spec_apply]
      rfl
    rw [hconst]
    have hfconst : fRing (algebraMap ℂ Rf c) = algebraMap ℂ Dloc c := by
      rw [hfRing_apply]
      exact AlgebraicGeometry.Scheme.Hom.stalkMap_algebraMap ℂ fchart y c
    have hfsymm : fRing.symm (algebraMap ℂ Dloc c) = algebraMap ℂ Rf c := by
      apply fRing.injective
      rw [fRing.apply_symm_apply, hfconst]
    rw [hfsymm]
    change (G.presheaf.stalkCongr (Inseparable.of_eq hxf)).hom
      (algebraMap ℂ (G.presheaf.stalk (fchart y)) c) = _
    have hbase : algebraMap ℂ (G.presheaf.stalk (fchart y)) c =
        G.presheaf.germ (C := CommRingCat) ⊤ (fchart y) trivial
          (Scheme.Modules.baseRingToGlobalSections ℂ G c) :=
      AlgebraicGeometry.Scheme.baseRingToStalk_apply ℂ G (fchart y) c
    have hbase2 : algebraMap ℂ (G.presheaf.stalk x) c =
        G.presheaf.germ (C := CommRingCat) ⊤ x trivial
          (Scheme.Modules.baseRingToGlobalSections ℂ G c) :=
      AlgebraicGeometry.Scheme.baseRingToStalk_apply ℂ G x c
    rw [hbase, hbase2]
    exact TopCat.Presheaf.stalkCongr_hom_germ (C := CommRingCat) (G.presheaf)
      (Inseparable.of_eq hxf) ⊤ trivial trivial
      (Scheme.Modules.baseRingToGlobalSections ℂ G c)
  let hring : A →+* ℂ :=
    r.toRingHom.comp ((IsLocalRing.residue (G.presheaf.stalk x)).comp χA)
  have hring_C : ∀ c : ℂ, hring (algebraMap ℂ A c) = c := by
    intro c
    change r (IsLocalRing.residue (G.presheaf.stalk x)
      (χA (algebraMap ℂ A c))) = c
    rw [hχ_base c]
    exact hr c
  let toDlocEquiv : G.presheaf.stalk x ≃+* Dloc := eCongR.symm.trans fRing
  have htoDloc_χ : ∀ a : A, toDlocEquiv (χA a) = algebraMap A Dloc a := by
    intro a
    change fRing (eCongR.symm (eCongR (fRing.symm (algebraMap A Dloc a)))) =
      algebraMap A Dloc a
    rw [eCongR.symm_apply_apply, fRing.apply_symm_apply]
  have hker : RingHom.ker hring = y.asIdeal := by
    ext a
    rw [RingHom.mem_ker]
    change r (IsLocalRing.residue (G.presheaf.stalk x) (χA a)) = 0 ↔ a ∈ y.asIdeal
    constructor
    · intro h
      have hres : IsLocalRing.residue (G.presheaf.stalk x) (χA a) = 0 := by
        apply r.injective
        simpa using h
      have hmemG : χA a ∈ IsLocalRing.maximalIdeal (G.presheaf.stalk x) :=
        (IsLocalRing.residue_eq_zero_iff (χA a)).mp hres
      have hnonunitχ : ¬ IsUnit (χA a) :=
        (mem_nonunits_iff).mp ((IsLocalRing.mem_maximalIdeal (χA a)).mp hmemG)
      by_contra hnotmem
      have huD : IsUnit (algebraMap A Dloc a) := by
        rw [IsLocalization.AtPrime.isUnit_to_map_iff Dloc y.asIdeal a]
        exact hnotmem
      have huχ : IsUnit (χA a) := by
        have hu' : IsUnit (toDlocEquiv (χA a)) := by
          rw [htoDloc_χ a]
          exact huD
        have hu'' := hu'.map toDlocEquiv.symm.toRingHom
        simpa using hu''
      exact hnonunitχ huχ
    · intro ha
      have hnonunitD : ¬ IsUnit (algebraMap A Dloc a) := by
        rw [IsLocalization.AtPrime.isUnit_to_map_iff Dloc y.asIdeal a]
        exact fun h => h ha
      have hnonunitχ : ¬ IsUnit (χA a) := by
        intro hu
        apply hnonunitD
        have hu' : IsUnit (toDlocEquiv (χA a)) := hu.map toDlocEquiv.toRingHom
        rwa [htoDloc_χ a] at hu'
      have hmemG : χA a ∈ IsLocalRing.maximalIdeal (G.presheaf.stalk x) :=
        (IsLocalRing.mem_maximalIdeal (χA a)).mpr ((mem_nonunits_iff).mpr hnonunitχ)
      have hres : IsLocalRing.residue (G.presheaf.stalk x) (χA a) = 0 :=
        (IsLocalRing.residue_eq_zero_iff (χA a)).mpr hmemG
      change r (IsLocalRing.residue (G.presheaf.stalk x) (χA a)) = 0
      rw [hres, map_zero]
  have hring_eq : hring = (gℂ : A →+* ℂ) := by
    have hker_eq : RingHom.ker hring = RingHom.ker (gℂ : A →+* ℂ) := by
      rw [hker, hy_asIdeal]
    apply RingHom.ext
    intro a
    let c : ℂ := gℂ a
    have hdiff : a - algebraMap ℂ A c ∈ RingHom.ker hring := by
      rw [hker_eq, RingHom.mem_ker]
      have hcomm : gℂ (algebraMap ℂ A c) = c := gℂ.commutes c
      change gℂ (a - algebraMap ℂ A c) = 0
      rw [map_sub, hcomm, sub_self]
    rw [RingHom.mem_ker, map_sub] at hdiff
    have hc : hring (algebraMap ℂ A c) = c := hring_C c
    have hval : hring a = c := sub_eq_zero.mp (by rw [hc] at hdiff; exact hdiff)
    change hring a = c
    exact hval
  have hχ_eval : ∀ a : A,
      r (IsLocalRing.residue (G.presheaf.stalk x) (χA a)) = gℂ a := by
    intro a
    have h := congrArg (fun f : A →+* ℂ => f a) hring_eq
    change r (IsLocalRing.residue (G.presheaf.stalk x) (χA a)) = gℂ a at h
    exact h
  have hχA_form : ∀ a : A, χA a =
      (G.presheaf.stalkCongr (Inseparable.of_eq hxf)).commRingCatIsoToRingEquiv
        (fRing.symm (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y) a)) := by
    intro a
    rfl
  refine ⟨χA, toDlocEquiv, hχA_form, htoDloc_χ, hχ_eval⟩
end HodgeAtoms
