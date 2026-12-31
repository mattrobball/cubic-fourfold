module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_algebra_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.reciprocal_overlap
import Mathlib.Tactic.Ring

public section

open TauCeti Polynomial

namespace HodgeAtoms.Stack

universe u

variable {A : Type u} [CommRing A]

/-- Chart of the smooth (`a`-)side of the collision model is isomorphic to the base affine
line after inverting the smoothing parameter `a`: `x = a * s`. The equivalence of the two
localizations of `A[x]` at the image of `a` sends `x` to `a * s`; its inverse sends `s` to
`x / a`. This is the chart isomorphism behind "the models are isomorphic where `(x, a)` is
the unit ideal" for the smooth chart. -/
theorem markExpansionModel_awayChart1Equiv (a : A) :
    ∃ e : Localization.Away (Polynomial.C a : Polynomial A) ≃ₐ[A]
        Localization.Away (Polynomial.C a : Polynomial A),
      e (algebraMap (Polynomial A) _ Polynomial.X) =
        algebraMap (Polynomial A) _ (Polynomial.C a * Polynomial.X) ∧
      e (algebraMap (Polynomial A) _ Polynomial.X *
          IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) =
        algebraMap (Polynomial A) _ Polynomial.X := by
  have hkey : algebraMap (Polynomial A) (Localization.Away (Polynomial.C a : Polynomial A))
        (Polynomial.C a * Polynomial.X) * IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) =
      algebraMap (Polynomial A) (Localization.Away (Polynomial.C a : Polynomial A)) Polynomial.X := by
    rw [map_mul, mul_comm (algebraMap (Polynomial A) _ (Polynomial.C a))
        (algebraMap (Polynomial A) _ Polynomial.X),
      mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  let f0 : Polynomial A →ₐ[A] Localization.Away (Polynomial.C a : Polynomial A) :=
    Polynomial.aeval (algebraMap (Polynomial A) _ (Polynomial.C a * Polynomial.X))
  have hf0_unit : IsUnit (f0 (Polynomial.C a)) := by
    have h : f0 (Polynomial.C a) =
        algebraMap (Polynomial A) (Localization.Away (Polynomial.C a : Polynomial A)) (Polynomial.C a) := by
      have ht : algebraMap A (Localization.Away (Polynomial.C a : Polynomial A)) a =
          algebraMap (Polynomial A) (Localization.Away (Polynomial.C a : Polynomial A)) (Polynomial.C a) := by
        rw [IsScalarTower.algebraMap_apply A (Polynomial A)
            (Localization.Away (Polynomial.C a : Polynomial A)) a, Polynomial.algebraMap_eq]
      simp only [f0, Polynomial.aeval_C]
      exact ht
    rw [h]
    exact IsLocalization.Away.algebraMap_isUnit (Polynomial.C a : Polynomial A)
  let f : Localization.Away (Polynomial.C a : Polynomial A) →ₐ[A]
      Localization.Away (Polynomial.C a : Polynomial A) :=
    IsLocalization.Away.liftAlgHom (Polynomial.C a) hf0_unit
  let g0 : Polynomial A →ₐ[A] Localization.Away (Polynomial.C a : Polynomial A) :=
    Polynomial.aeval (algebraMap (Polynomial A) _ Polynomial.X *
      IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A))
  have hg0_unit : IsUnit (g0 (Polynomial.C a)) := by
    have h : g0 (Polynomial.C a) = algebraMap A _ a := by
      simp only [g0, Polynomial.aeval_C]
    rw [h]
    have ht : algebraMap A (Localization.Away (Polynomial.C a : Polynomial A)) a =
        algebraMap (Polynomial A) (Localization.Away (Polynomial.C a : Polynomial A)) (Polynomial.C a) := by
      rw [IsScalarTower.algebraMap_apply A (Polynomial A)
          (Localization.Away (Polynomial.C a : Polynomial A)) a, Polynomial.algebraMap_eq]
    rw [ht]
    exact IsLocalization.Away.algebraMap_isUnit (Polynomial.C a : Polynomial A)
  let g : Localization.Away (Polynomial.C a : Polynomial A) →ₐ[A]
      Localization.Away (Polynomial.C a : Polynomial A) :=
    IsLocalization.Away.liftAlgHom (Polynomial.C a) hg0_unit
  have ht : algebraMap A (Localization.Away (Polynomial.C a : Polynomial A)) a =
      algebraMap (Polynomial A) (Localization.Away (Polynomial.C a : Polynomial A))
        (Polynomial.C a) := by
    rw [IsScalarTower.algebraMap_apply A (Polynomial A)
        (Localization.Away (Polynomial.C a : Polynomial A)) a, Polynomial.algebraMap_eq]
  have hf_Ca : f (algebraMap (Polynomial A) _ (Polynomial.C a)) =
      algebraMap (Polynomial A) _ (Polynomial.C a) := by
    simp [f, f0, ht]
  have hg_Ca : g (algebraMap (Polynomial A) _ (Polynomial.C a)) =
      algebraMap (Polynomial A) _ (Polynomial.C a) := by
    simp [g, g0, ht]
  have hf_X : f (algebraMap (Polynomial A) _ Polynomial.X) =
      algebraMap (Polynomial A) _ (Polynomial.C a * Polynomial.X) := by
    simp [f, f0]
  have hg_X : g (algebraMap (Polynomial A) _ Polynomial.X) =
      algebraMap (Polynomial A) _ Polynomial.X *
        IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := by
    simp [g, g0]
  have hf_inv : f (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) =
      IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := by
    have h1 : algebraMap (Polynomial A) _ (Polynomial.C a) *
        f (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) = 1 := by
      rw [← hf_Ca, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc f (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A))
        = f (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) * 1 := (mul_one _).symm
      _ = f (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) *
            (algebraMap (Polynomial A) _ (Polynomial.C a) *
              IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) := by
            rw [IsLocalization.Away.mul_invSelf]
      _ = (f (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) *
            algebraMap (Polynomial A) _ (Polynomial.C a)) *
            IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := by rw [mul_assoc]
      _ = 1 * IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := by
            rw [mul_comm (f (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)))
              (algebraMap (Polynomial A) _ (Polynomial.C a)), h1]
      _ = IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := one_mul _
  have hg_inv : g (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) =
      IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := by
    have h1 : algebraMap (Polynomial A) _ (Polynomial.C a) *
        g (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) = 1 := by
      rw [← hg_Ca, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc g (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A))
        = g (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) * 1 := (mul_one _).symm
      _ = g (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) *
            (algebraMap (Polynomial A) _ (Polynomial.C a) *
              IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) := by
            rw [IsLocalization.Away.mul_invSelf]
      _ = (g (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) *
            algebraMap (Polynomial A) _ (Polynomial.C a)) *
            IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := by rw [mul_assoc]
      _ = 1 * IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := by
            rw [mul_comm (g (IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)))
              (algebraMap (Polynomial A) _ (Polynomial.C a)), h1]
      _ = IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A) := one_mul _
  have hfg : f.comp g = AlgHom.id A (Localization.Away (Polynomial.C a : Polynomial A)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.C a : Polynomial A))
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    show f (g (algebraMap (Polynomial A) _ Polynomial.X)) =
      algebraMap (Polynomial A) _ Polynomial.X
    rw [hg_X, map_mul, hf_X, hf_inv, hkey]
  have hgf : g.comp f = AlgHom.id A (Localization.Away (Polynomial.C a : Polynomial A)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.C a : Polynomial A))
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    show g (f (algebraMap (Polynomial A) _ Polynomial.X)) =
      algebraMap (Polynomial A) _ Polynomial.X
    rw [hf_X, map_mul, map_mul, hg_Ca, hg_X, ← mul_assoc,
      mul_comm (algebraMap (Polynomial A) _ (Polynomial.C a))
        (algebraMap (Polynomial A) _ Polynomial.X),
      mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf_X, ?_⟩
  show f (algebraMap (Polynomial A) _ Polynomial.X *
    IsLocalization.Away.invSelf (Polynomial.C a : Polynomial A)) =
      algebraMap (Polynomial A) _ Polynomial.X
  rw [map_mul, hf_X, hf_inv, hkey]

/-- The nodal chart `Spec (A[x, y]/(xy - a)) ⟶ Spec A[x]` is an isomorphism after inverting
the `x`-coordinate: over `D(x)` the localizations of the node algebra at `coord 0` and of
`A[x]` at `X` coincide, with `coord 0 ↦ X` and `coord 1 ↦ a / X`. This is the chart
isomorphism behind "the models are isomorphic where `(x, a)` is the unit ideal" for the
nodal chart. -/
theorem markExpansionModel_awayCoord0Equiv (a : A) :
    ∃ e : Localization.Away (Polynomial.X : Polynomial A) ≃ₐ[A]
        Localization.Away (NodeAlgebra.coord a 0),
      e (algebraMap (Polynomial A) _ Polynomial.X) =
        algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0) ∧
      e (algebraMap A _ a * IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) =
        algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1) := by
  have ha_mul_invSelf :
      algebraMap A (Localization.Away (NodeAlgebra.coord a 0)) a *
        IsLocalization.Away.invSelf (NodeAlgebra.coord a 0) =
      algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
        (NodeAlgebra.coord a 1) := by
    have h : algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
          (NodeAlgebra.coord a 0) *
        algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
          (NodeAlgebra.coord a 1) =
        algebraMap A (Localization.Away (NodeAlgebra.coord a 0)) a := by
      rw [← map_mul, NodeAlgebra.coord_zero_mul_coord_one,
        IsScalarTower.algebraMap_apply A (NodeAlgebra A a)
          (Localization.Away (NodeAlgebra.coord a 0)) a]
    calc algebraMap A (Localization.Away (NodeAlgebra.coord a 0)) a *
          IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)
        = (algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
            (NodeAlgebra.coord a 0) *
          algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
            (NodeAlgebra.coord a 1)) *
            IsLocalization.Away.invSelf (NodeAlgebra.coord a 0) := by rw [← h]
      _ = (algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
            (NodeAlgebra.coord a 0) *
          IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)) *
          algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
            (NodeAlgebra.coord a 1) := by
          rw [mul_assoc, mul_comm (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1))
              (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)), ← mul_assoc]
      _ = 1 * algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
            (NodeAlgebra.coord a 1) := by
          rw [IsLocalization.Away.mul_invSelf]
      _ = algebraMap (NodeAlgebra A a) (Localization.Away (NodeAlgebra.coord a 0))
            (NodeAlgebra.coord a 1) := one_mul _
  let f0 : Polynomial A →ₐ[A] Localization.Away (NodeAlgebra.coord a 0) :=
    Polynomial.aeval (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0))
  have hf0_unit : IsUnit (f0 Polynomial.X) := by
    simp only [f0, Polynomial.aeval_X]
    exact IsLocalization.Away.algebraMap_isUnit (NodeAlgebra.coord a 0)
  let f : Localization.Away (Polynomial.X : Polynomial A) →ₐ[A]
      Localization.Away (NodeAlgebra.coord a 0) :=
    IsLocalization.Away.liftAlgHom Polynomial.X hf0_unit
  let g0 : NodeAlgebra A a →ₐ[A] Localization.Away (Polynomial.X : Polynomial A) :=
    NodeAlgebra.lift a (algebraMap (Polynomial A) _ Polynomial.X)
      (algebraMap A _ a * IsLocalization.Away.invSelf (Polynomial.X : Polynomial A))
      (by rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one])
  have hg0_unit : IsUnit (g0 (NodeAlgebra.coord a 0)) := by
    simp only [g0, NodeAlgebra.lift_coord_zero]
    exact IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial A)
  let g : Localization.Away (NodeAlgebra.coord a 0) →ₐ[A]
      Localization.Away (Polynomial.X : Polynomial A) :=
    IsLocalization.Away.liftAlgHom (NodeAlgebra.coord a 0) hg0_unit
  have hf_X : f (algebraMap (Polynomial A) _ Polynomial.X) =
      algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0) := by
    simp [f, f0]
  have hg_coord0 : g (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0)) =
      algebraMap (Polynomial A) _ Polynomial.X := by
    simp [g, g0]
  have hg_coord1 : g (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1)) =
      algebraMap A _ a * IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := by
    simp [g, g0]
  have hf_inv : f (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) =
      IsLocalization.Away.invSelf (NodeAlgebra.coord a 0) := by
    have h1 : algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0) *
        f (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) = 1 := by
      rw [← hf_X, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc f (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A))
        = f (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) * 1 := (mul_one _).symm
      _ = f (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) *
            (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0) *
              IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)) := by
            rw [IsLocalization.Away.mul_invSelf]
      _ = (f (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) *
            algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0)) *
            IsLocalization.Away.invSelf (NodeAlgebra.coord a 0) := by rw [mul_assoc]
      _ = 1 * IsLocalization.Away.invSelf (NodeAlgebra.coord a 0) := by
            rw [mul_comm (f (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)))
              (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0)), h1]
      _ = IsLocalization.Away.invSelf (NodeAlgebra.coord a 0) := one_mul _
  have hg_inv : g (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)) =
      IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := by
    have h1 : algebraMap (Polynomial A) _ Polynomial.X *
        g (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)) = 1 := by
      rw [← hg_coord0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc g (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0))
        = g (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)) * 1 := (mul_one _).symm
      _ = g (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)) *
            (algebraMap (Polynomial A) _ Polynomial.X *
              IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) := by
            rw [IsLocalization.Away.mul_invSelf]
      _ = (g (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)) *
            algebraMap (Polynomial A) _ Polynomial.X) *
            IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := by rw [mul_assoc]
      _ = 1 * IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := by
            rw [mul_comm (g (IsLocalization.Away.invSelf (NodeAlgebra.coord a 0)))
              (algebraMap (Polynomial A) _ Polynomial.X), h1]
      _ = IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := one_mul _
  have hfg : f.comp g = AlgHom.id A (Localization.Away (NodeAlgebra.coord a 0)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (NodeAlgebra.coord a 0))
    apply NodeAlgebra.hom_ext a
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      show f (g (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0))) =
        algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0)
      rw [hg_coord0, hf_X]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      show f (g (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1))) =
        algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1)
      rw [hg_coord1, map_mul, AlgHom.commutes, hf_inv, ha_mul_invSelf]
  have hgf : g.comp f = AlgHom.id A (Localization.Away (Polynomial.X : Polynomial A)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    show g (f (algebraMap (Polynomial A) _ Polynomial.X)) =
      algebraMap (Polynomial A) _ Polynomial.X
    rw [hf_X, hg_coord0]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf_X, by
    show f (algebraMap A _ a * IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) = _
    rw [map_mul, AlgHom.commutes, hf_inv, ha_mul_invSelf]⟩

/-- Over `a = 0` (so the collision fibre sits over `x = 0`), the `x`-chart of the
exceptional divisor of the collision model is a copy of the affine line: the quotient of
the node algebra by the first coordinate is the polynomial ring in the second coordinate.
The second conjunct records what the other affine chart of the fibre is over the overlap:
the localization at `coord 1` is identified with `A[1/X]` by the inversion of the
coordinate (`nodeCoordOneAwayReciprocalEquiv` at `a = 0`), with `coord 0 ↦ 0` and
`coord 1 ↦ X⁻¹`. Together these are the two affine charts of the exceptional projective
line, glued by the inversion of the coordinate. -/
theorem markExpansionModel_exceptionalFibreProjectiveLine :
    Nonempty ((NodeAlgebra A 0 ⧸ Ideal.span {NodeAlgebra.coord (0 : A) (0 : Fin 2)}) ≃ₐ[A] Polynomial A) ∧
    ∃ e : Localization.Away (NodeAlgebra.coord (0 : A) 1) ≃ₐ[A]
        Localization.Away (Polynomial.X : Polynomial A),
      e (algebraMap (NodeAlgebra A 0) _ (NodeAlgebra.coord (0 : A) 0)) =
        algebraMap A _ 0 * algebraMap (Polynomial A) _ Polynomial.X ∧
      e (algebraMap (NodeAlgebra A 0) _ (NodeAlgebra.coord (0 : A) 1)) =
        IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := by
  constructor
  · let I : Ideal (NodeAlgebra A 0) := Ideal.span {NodeAlgebra.coord (0 : A) (0 : Fin 2)}
    let φ : NodeAlgebra A 0 →ₐ[A] Polynomial A :=
      NodeAlgebra.lift (0 : A) (0 : Polynomial A) Polynomial.X (by simp)
    have hI : ∀ c : NodeAlgebra A 0, c ∈ I → φ c = 0 := by
      intro c hc
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      rw [map_mul, NodeAlgebra.lift_coord_zero, mul_zero]
    let φbar : (NodeAlgebra A 0 ⧸ I) →ₐ[A] Polynomial A :=
      Ideal.Quotient.liftₐ I φ hI
    let ψ : Polynomial A →ₐ[A] (NodeAlgebra A 0 ⧸ I) :=
      Polynomial.aeval (Ideal.Quotient.mkₐ A I (NodeAlgebra.coord (0 : A) 1))
    have happ : ∀ c : NodeAlgebra A 0,
        φbar (Ideal.Quotient.mkₐ A I c) = φ c :=
      fun c ↦ AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I φ hI) c
    have h1 : φbar.comp ψ = AlgHom.id A (Polynomial A) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      show φbar (ψ Polynomial.X) = Polynomial.X
      have hψ : ψ Polynomial.X = Ideal.Quotient.mkₐ A I (NodeAlgebra.coord (0 : A) 1) := by
        simp [ψ]
      rw [hψ, happ]
      exact NodeAlgebra.lift_coord_one _ _ _ _
    have h2 : ψ.comp φbar = AlgHom.id A (NodeAlgebra A 0 ⧸ I) := by
      apply Ideal.Quotient.algHom_ext
      apply NodeAlgebra.hom_ext 0
      · simp only [AlgHom.comp_apply, AlgHom.id_apply]
        show ψ (φbar (Ideal.Quotient.mkₐ A I (NodeAlgebra.coord (0 : A) (0 : Fin 2)))) =
          Ideal.Quotient.mkₐ A I (NodeAlgebra.coord (0 : A) (0 : Fin 2))
        rw [happ, NodeAlgebra.lift_coord_zero, map_zero]
        have h3 : Ideal.Quotient.mkₐ A I (NodeAlgebra.coord (0 : A) (0 : Fin 2)) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton_self (NodeAlgebra.coord (0 : A) (0 : Fin 2)))
        rw [h3]
      · simp only [AlgHom.comp_apply, AlgHom.id_apply]
        show ψ (φbar (Ideal.Quotient.mkₐ A I (NodeAlgebra.coord (0 : A) 1))) =
          Ideal.Quotient.mkₐ A I (NodeAlgebra.coord (0 : A) 1)
        rw [happ, NodeAlgebra.lift_coord_one]
        simp [ψ]
    exact ⟨AlgEquiv.ofAlgHom φbar ψ h1 h2⟩
  · exact nodeCoordOneAwayReciprocalEquiv 0

/-- The old mark `x = 0`, pulled back along the second collision chart `x ↦ a * s`, is the
section `s = 0` of the smooth chart. -/
theorem markExpansionModel_oldMarkLift (a : A) :
    (Polynomial.aeval (0 : A)).comp (Polynomial.aeval (Polynomial.C a * Polynomial.X)) =
      Polynomial.aeval (0 : A) := by
  apply Polynomial.algHom_ext
  simp

/-- The new mark `x = a`, pulled back along the second collision chart `x ↦ a * s`, is the
section `s = 1` of the smooth chart. -/
theorem markExpansionModel_newMarkLift (a : A) :
    (Polynomial.aeval (1 : A)).comp (Polynomial.aeval (Polynomial.C a * Polynomial.X)) =
      Polynomial.aeval a := by
  apply Polynomial.algHom_ext
  simp

/-- The two lifted marks in the smooth chart lie in disjoint closed subschemes: the ideal
generated by the old mark's coordinate `s` and the ideal generated by `s - 1` (the new
mark) comaximize to the unit ideal. In characteristic two the second generator is `s + 1`,
and the comaximality still holds. -/
theorem markExpansionModel_marksComaximal (A : Type u) [CommRing A] :
    (Ideal.span {Polynomial.X} : Ideal (Polynomial A)) ⊔ Ideal.span {Polynomial.X - 1} = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
    ⟨Polynomial.X, Ideal.mem_span_singleton_self _, 1 - Polynomial.X, ?_, by ring⟩)
  rw [Ideal.mem_span_singleton']
  exact ⟨-1, by ring⟩

end HodgeAtoms.Stack
