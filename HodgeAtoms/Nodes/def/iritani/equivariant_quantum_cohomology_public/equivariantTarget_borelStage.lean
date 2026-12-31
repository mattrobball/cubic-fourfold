module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.complex_point_pair_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.torus_point_map_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry.ComplexPoint
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj Manifold

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

private theorem splitTorus_smoothOfRelativeDimension (sigma : Type) [Unique sigma] :
    SmoothOfRelativeDimension 1 (Grp.X (TauCeti.SplitTorus.groupScheme ℂ sigma)).hom := by
  have hcoord : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ
      (MonoidAlgebra ℂ (Multiplicative (sigma →₀ ℤ))) := by
    have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Polynomial ℂ) := by
      have hp : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card Unit) ℂ
          (MvPolynomial Unit ℂ) :=
        Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ Unit
      rw [Nat.card_unique] at hp
      have := hp
      exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
        (MvPolynomial.uniqueAlgEquiv ℂ Unit)
    have hL : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (LaurentPolynomial ℂ) := by
      let : IsScalarTower ℂ (Polynomial ℂ) (LaurentPolynomial ℂ) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
            Polynomial.toLaurent_C]
          rfl
      have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial ℂ)
          (LaurentPolynomial ℂ) :=
        Algebra.IsStandardSmoothOfRelativeDimension.localization_away
          (Polynomial.X : Polynomial ℂ)
      have := h1
      exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 ℂ (Polynomial ℂ)
        (LaurentPolynomial ℂ)
    let evalIdx : (sigma →₀ ℤ) ≃+ ℤ :=
      { toFun := fun x => x default
        invFun := fun n => Finsupp.single default n
        map_add' := fun x y => rfl
        left_inv := by
          intro x
          apply Finsupp.ext
          intro i
          rw [Subsingleton.elim i default]
          simp
        right_inv := by intro n; simp }
    let e : LaurentPolynomial ℂ ≃ₐ[ℂ]
        MonoidAlgebra ℂ (Multiplicative (sigma →₀ ℤ)) :=
      (AddMonoidAlgebra.domCongr ℂ ℂ evalIdx.symm).trans
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (sigma →₀ ℤ))
    have := hL
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 e
  unfold TauCeti.SplitTorus.groupScheme
  rw [TauCeti.DiagonalizableGroup.groupScheme_def ℂ
    (TauCeti.SplitTorus.characterGroup sigma)]
  rw [TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff
    (P := @SmoothOfRelativeDimension 1) ℂ
    (TauCeti.DiagonalizableGroup.coordinateRing ℂ
      (TauCeti.SplitTorus.characterGroup sigma)).obj]
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact hcoord

/-- The `ℂ`-point of the `ULift (Fin 1)`-indexed rank-one torus with coordinate `u`. -/
private noncomputable def uliftTorusPoint (u : ℂˣ) : 𝟙_ (Over S) ⟶ (T).X :=
  ClosedPointAction.baseIso.inv ≫
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))).symm
      (fun _ => u)

private theorem uliftTorusPoint_coord (u : ℂˣ) :
    TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ uliftTorusPoint u) ⟨0⟩ = u := by
  rw [uliftTorusPoint, Iso.hom_inv_id_assoc, MulEquiv.apply_symm_apply]

/-- Points of a smooth scheme map holomorphically under a morphism of smooth schemes. -/
private theorem pointMap_contMDiff {X Y : Over S} (d e : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e Y.hom] (f : X ⟶ Y) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) (⊤ : WithTop ℕ∞) (Point.map f) := by
  intro z
  refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin e → ℂ))).2
    ⟨(Point.continuous_map _).continuousAt, ?_⟩
  have hz : z ∈ (localChart X d z).source := mem_localChart_source _ _ z
  have ha := analyticAt_localChart_symm_map X Y f d e z
    ((localChart X d z).map_source hz)
    (by
      rw [(localChart X d z).left_inv hz]
      exact mem_localChart_source _ _ _)
  have hX : chartAt (Fin d → ℂ) z = localChart X d z := rfl
  have hY : chartAt (Fin e → ℂ) (Point.map f z) = localChart Y e (Point.map f z) := rfl
  convert ha.contDiffAt.contDiffWithinAt
  · rw [extChartAt_coe, extChartAt_coe_symm, hX, hY]
    simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
  · rw [extChartAt_coe, hX]
    simp [modelWithCornersSelf_coe]

/-- The relabelling morphism from the `Fin 1`-indexed to the `ULift (Fin 1)`-indexed torus. -/
private noncomputable def torusReindex :
    (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X ⟶ (T).X :=
  (TauCeti.SplitTorus.ofLinearMap ℂ
    (LinearMap.funLeft ℤ ℤ (ULift.up : Fin 1 → ULift (Fin 1)))).hom.hom

private theorem pointsEquiv_symm_comp_torusReindex (u : ℂˣ) :
    ClosedPointAction.pointsEquiv.symm u ≫ torusReindex = uliftTorusPoint u := by
  rw [uliftTorusPoint, Iso.eq_inv_comp]
  apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (sigma := ULift (Fin 1))).injective
  rw [MulEquiv.apply_symm_apply]
  funext i
  rw [← Category.assoc, torusReindex, TauCeti.SplitTorus.schemePointsMulEquiv_ofLinearMap]
  have hsingle : (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).symm
      ((LinearMap.funLeft ℤ ℤ (ULift.up : Fin 1 → ULift (Fin 1)))
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift (Fin 1)) (Finsupp.single i 1))) =
      Finsupp.single 0 1 := by
    refine Finsupp.ext fun k => ?_
    rw [Subsingleton.elim k 0, Subsingleton.elim i ⟨0⟩]
    simp [LinearMap.funLeft_apply]
  rw [hsingle, Finsupp.prod_single_index (by simp), zpow_one,
    ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm]

section

variable (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ}
  (degree : Fin (L + 1) → ℕ)





end

section

variable (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)]





end

section

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)

include action in
/-- The finite Borel approximations of the complex points of `Y` are compact complex manifolds with
holomorphic homogeneous-coordinate trivializations. -/
@[blueprint "equivariant_target_borel_stage"]
theorem equivariantTarget_borelStage :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
    BorelStageComplexManifolds (ComplexPoint Y.over) (TopologicalSpace.dim Y.over.left) := by
  have hhol : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin (TopologicalSpace.dim Y.over.left) → ℂ))
      𝓘(ℂ, Fin (TopologicalSpace.dim Y.over.left) → ℂ) (⊤ : WithTop ℕ∞)
      (fun p : ℂ × ComplexPoint Y.over => borelUnit p.1 • p.2) {p | p.1 ≠ 0} := by
    have := splitTorus_smoothOfRelativeDimension (ULift (Fin 1))
    have hZ' : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left + 1)
        ((Grp.X T) ⊗ Y.over).hom := by
      rw [Over.tensorObj_hom]
      exact inferInstance
    have hpair := complex_point_pair_holomorphic (X := Grp.X T) (Y := Y.over) (d := 1)
      (e := TopologicalSpace.dim Y.over.left)
    have hmap : ContMDiff (𝓘(ℂ, Fin (TopologicalSpace.dim Y.over.left + 1) → ℂ))
        𝓘(ℂ, Fin (TopologicalSpace.dim Y.over.left) → ℂ) (⊤ : WithTop ℕ∞)
        (Point.map (γ[Grp.X T, Y.over])) :=
      pointMap_contMDiff _ _ _
    have hψ := hmap.comp hpair
    have htorus : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (⊤ : WithTop ℕ∞)
        (fun t : ℂ => show ComplexPoint (Grp.X T) from uliftTorusPoint (borelUnit t))
        {t : ℂ | t ≠ 0} := by
      have := splitTorus_smoothOfRelativeDimension (Fin 1)
      refine ((pointMap_contMDiff 1 1 torusReindex).comp_contMDiffOn
        torus_point_map_holomorphic).congr fun t _ => ?_
      exact (pointsEquiv_symm_comp_torusReindex (borelUnit t)).symm
    have hΦ : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin (TopologicalSpace.dim Y.over.left) → ℂ))
        (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ, Fin (TopologicalSpace.dim Y.over.left) → ℂ))
        (⊤ : WithTop ℕ∞)
        (fun p : ℂ × ComplexPoint Y.over =>
          (show ComplexPoint (Grp.X T) from uliftTorusPoint (borelUnit p.1), p.2))
        {p | p.1 ≠ 0} :=
      (htorus.comp contMDiffOn_fst (fun p hp => hp)).prodMk contMDiffOn_snd
    refine ContMDiffOn.congr ((hψ.contMDiffOn (s := Set.univ)
      |>.comp hΦ (by intro p _; exact Set.mem_univ _))) ?_
    intro p _
    conv_lhs => rw [← uliftTorusPoint_coord (borelUnit p.1)]
    exact (action _ _).trans rfl
  exact finiteBorelAtlasOfHolomorphicAction (ComplexPoint Y.over) _ hhol






end

end HodgeAtoms
