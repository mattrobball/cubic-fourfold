module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_germ
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Fiber
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.ModuleSpecialization.StalkLengths
import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.LocalUniqueness

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_germ
public import StacksFrontier.AlgebraicGeometry.F6Rank89.StalkDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
public section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace HodgeAtoms

/-- For a periodic symmetry fixing an effective Cartier divisor,
triviality at a generization forces triviality near the divisor point
if the period is a unit. -/
theorem bigJFixed_section_specialization {X S : Scheme.{0}} (p : X ⟶ S) [IsLocallyNoetherian X]
    (e : X ⟶ X) (he : e ≫ p = p) {D : Scheme.{0}} (j : D ⟶ X) [IsClosedImmersion j]
    (hj : Stacks.Divisors.IsEffectiveCartierDivisor j.ker) (h : j ≫ e = j) (y : D)
    (N : ℕ) (period : End.of e ^ N = 1) (unit : IsUnit (N : X.presheaf.stalk (j y)))
    (w : X) (hw : w ⤳ j y) (fix : X.fromSpecStalk w ≫ e = X.fromSpecStalk w) :
    ∃ U : X.Opens, j y ∈ U ∧ U.ι ≫ e = U.ι := by
  let x := j y
  have hx : e x = x := congrArg (fun a : D ⟶ X => a y) h
  let R := X.presheaf.stalk x
  let f : R ⟶ R := (X.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom ≫ e.stalkMap x
  have fac : Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ e :=
    bigJFixed_germ_projection e x hx
  have fib : f ≫ j.stalkMap y = j.stalkMap y := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp,Category.assoc,fac,← Category.assoc]
    change (Spec.map (j.stalkMap y) ≫ X.fromSpecStalk (j y)) ≫ e =
      Spec.map (j.stalkMap y) ≫ X.fromSpecStalk (j y)
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,h]
  let q := X.presheaf.stalkSpecializes hw
  have eq : f ≫ q = q := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp,Category.assoc,fac,← Category.assoc]
    have hq : Spec.map q ≫ X.fromSpecStalk x = X.fromSpecStalk w :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk hw
    rw [hq,fix]
  obtain ⟨t,reg,kt⟩ := Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor
    j.ker hj (j y)
  rw [Stacks.AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion] at kt
  have survives : q.hom t ≠ 0 := by
    let := q.hom.toAlgebra
    let P := (maximalIdeal (X.presheaf.stalk w)).comap q.hom
    have : IsLocalization.AtPrime (X.presheaf.stalk w) P :=
      TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hw
    intro hz
    obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (X.presheaf.stalk w) t).mp hz
    have zero : (m : R) = 0 := reg.2 (hm.trans (zero_mul t).symm)
    exact m.property (show (m : R) ∈ P by rw [zero]; exact P.zero_mem)
  have idf : f = 𝟙 _ := by
    apply CommRingCat.hom_ext
    refine bigJFixed_section_germ f.hom q.hom t ?_ survives ?_ ?_ N unit
      (bigJFixed_germ_iterate (End.of e) x (End.of f) fac N period)
    · apply le_maximalIdeal (RingHom.ker_ne_top (j.stalkMap y).hom)
      rw [kt]
      exact Ideal.subset_span (Set.mem_singleton _)
    · intro a
      rw [← kt,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom fib) a
    · intro a
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) a
  obtain ⟨U,hu,eq⟩ := Stacks.AlgebraicGeometry.exists_open_eq_of_stalkMap_eq p p (𝟙 X) e
    (Category.id_comp _) he (p x) x x rfl rfl rfl hx (by
      rw [Scheme.Hom.stalkMap_id]
      exact idf.symm) (Or.inr (Or.inr (Or.inl inferInstance)))
  exact ⟨U,hu,eq.symm.trans (Category.comp_id _)⟩

end HodgeAtoms
