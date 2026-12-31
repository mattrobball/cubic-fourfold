module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.gysin_projection_formula

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

/-- Right projection formula on total Betti cohomology for a nonnegative degree shift. -/
theorem bettiOrientedGysinPushforward_ring_mul_pullback
    {K : Type} [Field K]
    {d x : ℕ} {D X : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D]
    [CompactSpace D] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X]
    [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (s : ℕ) (hs : d + s = x)
    (a : OrdinaryCohomologyRing D K) (b : OrdinaryCohomologyRing X K) :
    let gys (v : OrdinaryCohomologyRing D K) : OrdinaryCohomologyRing X K :=
      ∑ m ∈ v.support, DirectSum.of _ (m + s)
        (bettiOrientedGysinPushforward K d x D X oD oX j m (m + s) (by omega) (v m))
    gys (a * ordinaryCohomologyPullback K j.hom b) = gys a * b := by
  intro gys
  let HD (i : ℕ) := ((TopCat.of D).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) i : Type)
  let HX (i : ℕ) := ((TopCat.of X).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) i : Type)
  let f (i : ℕ) : HD i →ₗ[K] OrdinaryCohomologyRing X K :=
    (DirectSum.lof K ℕ HX (i + s)).comp
      (bettiOrientedGysinPushforward K d x D X oD oX j i (i + s) (by omega))
  let G : OrdinaryCohomologyRing D K →ₗ[K] OrdinaryCohomologyRing X K :=
    DirectSum.toModule K ℕ _ f
  have he (v : OrdinaryCohomologyRing D K) : gys v = G v := by
    change _ = DFinsupp.lsum ℕ f v
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    rfl
  have hof (i t : ℕ) (h : i + s = t) (v : HD i) :
      G (DirectSum.of HD i v) = DirectSum.of HX t
        (bettiOrientedGysinPushforward K d x D X oD oX j i t (by omega) v) := by
    subst t
    exact DirectSum.toModule_lof K (φ := f) i v
  rw [he, he]
  induction a using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
  | of m α =>
    induction b using DirectSum.induction_on with
    | zero => rw [map_zero, mul_zero, map_zero, mul_zero]
    | add u v hu hv => rw [map_add, mul_add, map_add, hu, hv, mul_add]
    | of q c =>
      have hp : ordinaryCohomologyPullback K j.hom (DirectSum.of HX q c) =
          DirectSum.of HD q (TopCat.singularCohomologyMap j q c) := by
        refine (LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap K j)
          (DirectSum.of HX q c)).trans ?_
        exact DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap
          (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) j n).hom) q c
      rw [hp, DirectSum.of_mul_of, hof (m + q) (m + s + q) (by omega),
        hof m (m + s) rfl, DirectSum.of_mul_of]
      rw [singularCohomology_gMul_eq (TopCat.of D) K,
        singularCohomology_gMul_eq (TopCat.of X) K,
        show (λ_ (ModuleCat.of K K)).hom = (ρ_ (ModuleCat.of K K)).hom from unitors_equal]
      exact congrArg (DirectSum.of HX (m + s + q))
        (bettiOrientedGysinPushforward_cup_right (K := K) oD oX j m q (m + s) (by omega) c α)

end HodgeAtoms
