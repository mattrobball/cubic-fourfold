module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_substitution_zero

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators DirectSum

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The first coefficient in `z⁻¹` of the fundamental solution at a point `u` is obtained from the one
at the point whose coordinates are the bulk variables by substituting `u`. -/
theorem descendantFirstCoefficient_substitution
    {K Λ : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ k, (degree k : ZMod 2) = p k)
    (hδ : ∀ k, (δ k : ZMod 2) = p k)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : K → 𝒮(p,e,LaurentSeries ℂ))
    (hu0 : ∀ a, ((u a).coeff 0).coeff 0 = 0)
    (hupar : ∀ a d m, ((u a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p a)
    (desc₀ desc : Matrix K K (𝒮(p,e,PowerSeries (LaurentSeries ℂ))))
    (h₀ : IsDescendantPowerSeriesEvaluation Y b degree p D e exponent character
      (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a)) desc₀)
    (h : IsDescendantPowerSeriesEvaluation Y b degree p D e exponent character u desc)
    (B C : Matrix K K (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (hB : ∀ i j d m (k z : ℤ), ((((B i j).coeff d).coeff m).coeff k).coeff z =
      if z = 0 then (PowerSeries.coeff 1 (((desc₀ i j).coeff d).coeff m)).coeff k else 0)
    (hC : ∀ i j d m (k z : ℤ), ((((C i j).coeff d).coeff m).coeff k).coeff z =
      if z = 0 then (PowerSeries.coeff 1 (((desc i j).coeff d).coeff m)).coeff k else 0) :
    ∀ i j, IsLoopBulkSubstitution p e u (B i j) (C i j) := by
  let az_of (M : Matrix K K (𝒮(p,e,PowerSeries (LaurentSeries ℂ)))) (i j : K) :
      𝒮(p,e,LaurentSeries ℂ) :=
    { coeff := fun d =>
        { coeff := fun m => PowerSeries.coeff 1 (((M i j).coeff d).coeff m)
          coeff_eq_zero_of_not_oddSquarefree := fun hm => by
            rw [((M i j).coeff d).coeff_eq_zero_of_not_oddSquarefree hm]
            simp }
      finite_lt := fun C' =>
        Set.Finite.subset ((M i j).finite_lt C') fun d hd =>
          ⟨fun hzero => hd.1 (TauCeti.SuperMvPowerSeries.ext (funext fun m => by
              have h0 : ((M i j).coeff d).coeff m = 0 := by
                rw [hzero]
                exact TauCeti.SuperMvPowerSeries.coeff_zero m
              show PowerSeries.coeff 1 (((M i j).coeff d).coeff m) =
                (0 : TauCeti.SuperMvPowerSeries p
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))).coeff m
              rw [h0]
              simp [TauCeti.SuperMvPowerSeries.coeff_zero])),
            hd.2⟩ }
  intro i j
  rw [isLoopBulkSubstitution_iff]
  intro z
  by_cases hz : z = 0
  · subst hz
    have haz : ∀ (d : ↥D) (m : K →₀ ℕ) (k : ℤ), (((az_of desc₀ i j).coeff d).coeff m).coeff k =
        (PowerSeries.coeff 1 (((desc₀ i j).coeff d).coeff m)).coeff k := fun d m k => rfl
    have hbz : ∀ (d : ↥D) (m : K →₀ ℕ) (k : ℤ), (((az_of desc i j).coeff d).coeff m).coeff k =
        (PowerSeries.coeff 1 (((desc i j).coeff d).coeff m)).coeff k := fun d m k => rfl
    refine ⟨az_of desc₀ i j, az_of desc i j, fun d m k => ⟨?_, ?_⟩,
      novikovSuperSubstitution_firstCoefficient Y b δ hb degree p hp hδ D e hpos hfin exponent
        hexpD character u hu0 hupar desc₀ desc h₀ h i j (az_of desc₀ i j) (az_of desc i j)
        haz hbz⟩
    · show (PowerSeries.coeff 1 (((desc₀ i j).coeff d).coeff m)).coeff k =
        ((((B i j).coeff d).coeff m).coeff k).coeff (0 : ℤ)
      rw [hB i j d m k 0, ite_eq_left rfl]
    · show (PowerSeries.coeff 1 (((desc i j).coeff d).coeff m)).coeff k =
        ((((C i j).coeff d).coeff m).coeff k).coeff (0 : ℤ)
      rw [hC i j d m k 0, ite_eq_left rfl]
  · refine ⟨0, 0, fun d m k => ⟨?_, ?_⟩, ?_⟩
    · show (((0 : 𝒮(p,e,LaurentSeries ℂ)).coeff d).coeff m).coeff k =
        ((((B i j).coeff d).coeff m).coeff k).coeff z
      rw [hB i j d m k z, ite_eq_right hz]
      rfl
    · show (((0 : 𝒮(p,e,LaurentSeries ℂ)).coeff d).coeff m).coeff k =
        ((((C i j).coeff d).coeff m).coeff k).coeff z
      rw [hC i j d m k z, ite_eq_right hz]
      rfl
    · rw [NovikovSuperSubstitution_def]
      dsimp only
      intro d₀ n
      have hzero : ∀ t : ↥D × (K →₀ ℕ),
          ((0 : 𝒮(p,e,LaurentSeries ℂ)).coeff t.1).coeff t.2 *
            (((TauCeti.NovikovSeries.single t.1 1) *
              ((t.2.support.sort.map fun a => u a ^ t.2 a).prod)).coeff d₀).coeff n = 0 :=
        fun t => by
          simp only [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
            zero_mul]
      have hs : Function.support (fun t : ↥D × (K →₀ ℕ) =>
          ((0 : 𝒮(p,e,LaurentSeries ℂ)).coeff t.1).coeff t.2 *
            (((TauCeti.NovikovSeries.single t.1 1) *
              ((t.2.support.sort.map fun a => u a ^ t.2 a).prod)).coeff d₀).coeff n) = ∅ :=
        Function.support_eq_empty_iff.mpr (funext hzero)
      refine ⟨hs ▸ Set.finite_empty, ?_⟩
      show (((0 : 𝒮(p,e,LaurentSeries ℂ)).coeff d₀).coeff n) = _
      rw [finsum_eq_zero_of_forall_eq_zero hzero]
      simp

end HodgeAtoms
