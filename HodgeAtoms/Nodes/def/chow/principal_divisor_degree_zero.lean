module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm
public import TauCeti.AlgebraicGeometry.Birational.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Divisor
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal

/-!
# The degree of a principal divisor on a proper curve over a field is zero (Stacks 02RU)

Let `K` be a field and `X` an integral scheme of dimension one, proper over `K`. For a nonzero
rational function `r` on `X`, the degree over `K` of the principal cycle `div r` is zero.

The proof does not follow the graph-closure route of AxiomMath/Stacks
(`StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/ProperCurve.lean`); it goes
through TauCeti's regular model of the function field instead:

* the function field `F = K(X)` is an algebraic function field of one variable over `K`; pick
  `x ∈ F` transcendental over `K` and let `M` be TauCeti's two-chart model of `F` built from `x`,
  a regular proper curve over `K` with function field `F`;
* the identification `K(M) ≃ F` induces a dominant `K`-morphism `ν : M ⟶ X` (its local rings are
  valuation rings and `X` is proper), which is proper and birational;
* by Stacks 02RT (`HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm`) and the triviality of
  the norm of a degree-one extension, `ν_* div_M(ν^* r) = div_X(r)`, and pushforward preserves the
  degree;
* on `M`, `div` is the principal Weil divisor, which corresponds to the principal divisor of `F`
  under TauCeti's dictionary between Weil divisors of `M` and divisors of `F / K`, with the same
  degree; the product formula (`TauCeti.Divisor.degree_principal`) makes it zero.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace HodgeAtoms.AlgebraicCycle

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

/-- **Stacks 02RU.** Let `K` be a field and `X` an integral scheme of dimension one, proper over
`K`. For a nonzero rational function `r` on `X`, the degree over `K` of the principal cycle
`div r = Σ_x ord_x(r) [x]`, namely `Σ_x [κ(x) : K] ord_x(r)`, is zero. -/
@[blueprint "def.chow.principal_divisor_degree_zero", stacks 02RU]
theorem degree_div_eq_zero (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [AlgebraicGeometry.IsIntegral X] [IsProper (X ↘ Spec (.of K))] (hdim : topologicalKrullDim X = 1)
    (r : X.functionFieldˣ) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    haveI : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of K))).mp inferInstance
    AlgebraicGeometry.AlgebraicCycle.degree (X ↘ Spec (.of K))
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) = 0 := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of K))).mp inferInstance
  have hF : TauCeti.IsFunctionField K X.functionField :=
    (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff K).2 hdim
  obtain ⟨x, hxt⟩ := hF.exists_transcendental
  have hx : x ≠ 0 := fun h => hxt (h ▸ isAlgebraic_zero)
  -- The regular model `M` of the function field and the birational morphism `ν : M ⟶ X`.
  let M := twoChartModel hF hx
  have hMp : IsProper (M ↘ Spec (.of K)) := twoChartModel.isProper
  have hMc : M.IsCurveOver K := twoChartModel.isCurveOver hxt
  have : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian (M ↘ Spec (.of K))
  have hMv : ∀ p : M, ValuationRing (M.presheaf.stalk p) := twoChartModel.valuationRing_stalk
  let e := twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt
  let ν : M ⟶ X := Scheme.homOfFunctionFieldAlgHom hMv e.symm.toAlgHom
  have hνp : IsProper ν := by
    have : IsProper (ν ≫ (X ↘ Spec (.of K))) := by rw [comp_over]; exact hMp
    exact IsProper.of_comp ν (X ↘ Spec (.of K))
  have hνf : Scheme.Hom.functionFieldMap ν = CommRingCat.ofHom e.symm.toAlgHom.toRingHom :=
    Scheme.functionFieldMap_homOfFunctionFieldAlgHom hMv e.symm.toAlgHom
  have hdimM : topologicalKrullDim M = topologicalKrullDim X := by
    rw [twoChartModel.topologicalKrullDim_eq_one hxt, hdim]
  -- The degree on the regular model vanishes.
  have hreg : ∀ z : M.functionFieldˣ,
      AlgebraicGeometry.AlgebraicCycle.degree (M ↘ Spec (.of K))
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div z) = 0 := by
    intro z
    have : AlgebraicGeometry.IsNoetherian M := Scheme.IsCurveOver.isNoetherian K M
    have hdeg : ∀ D : SchemeWeilDivisor M,
        AlgebraicGeometry.AlgebraicCycle.degree (M ↘ Spec (.of K))
          (SchemeWeilDivisor.toAlgebraicCycle D) =
        SchemeWeilDivisor.relativeDegree (M ↘ Spec (.of K)) D := by
      intro D
      induction D using Finsupp.induction_linear with
      | zero => simp
      | add D E hD hE => simp only [map_add, hD, hE]
      | single p n =>
        have hs : SchemeWeilDivisor.toAlgebraicCycle (Finsupp.single p n) =
            Function.locallyFinsuppWithin.single (p : M) n := by
          ext y
          by_cases hy : coheight y = 1
          · rw [SchemeWeilDivisor.toAlgebraicCycle_apply _ ⟨y, hy⟩]
            by_cases hpy : (p : M) = y
            · subst hpy
              simp
            · have : p ≠ ⟨y, hy⟩ := fun h => hpy (h ▸ rfl)
              simp [this, Ne.symm hpy]
          · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hy]
            have : (p : M) ≠ y := fun h => hy (h ▸ p.2)
            simp [Ne.symm this]
        rw [hs, AlgebraicGeometry.AlgebraicCycle.degree_single,
          SchemeWeilDivisor.relativeDegree_apply, Finsupp.sum_single_index (by simp)]
        simp [mul_comm]
    rw [← TauCeti.AlgebraicGeometry.AlgebraicCycle.toAlgebraicCycle_principalDivisor, hdeg,
      ← twoChartModel.degree_equivDivisor hxt, twoChartModel.equivDivisor_principal hxt]
    exact TauCeti.Divisor.degree_principal hF _
  -- Transport along `ν` with Stacks 02RT.
  let r' : M.functionFieldˣ := Units.map (Scheme.Hom.functionFieldMap ν).hom.toMonoidHom r
  have h02RT := map_height_div_eq_div_norm K ν hdimM r'
  let : Algebra X.functionField M.functionField := (Scheme.Hom.functionFieldMap ν).hom.toAlgebra
  have hnorm : Units.map (Algebra.norm X.functionField : M.functionField →* X.functionField) r'
      = r := by
    have halg : ∀ a : X.functionField,
        algebraMap X.functionField M.functionField a = e.symm a := by
      intro a
      change (Scheme.Hom.functionFieldMap ν).hom a = _
      rw [hνf]
      rfl
    have hrank : Module.finrank X.functionField M.functionField = 1 := by
      refine finrank_eq_one (1 : M.functionField) one_ne_zero fun w => ⟨e w, ?_⟩
      rw [Algebra.smul_def, mul_one, halg, AlgEquiv.symm_apply_apply]
    ext
    rw [Units.coe_map, Units.coe_map]
    change Algebra.norm X.functionField (algebraMap X.functionField M.functionField (r : _)) = _
    rw [Algebra.norm_algebraMap, hrank, pow_one]
  have := AlgebraicGeometry.AlgebraicCycle.degree_map_height K ν
    (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r')
  rw [← hreg r', ← this, h02RT, hnorm]

end HodgeAtoms.AlgebraicCycle
