module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.complex_point_pair_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.torus_point_map_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Topology.Instances.ENat
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.PathComponent

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory AlgebraicGeometry.ComplexPoint
open scoped MonObj Manifold ContDiff

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Analytification of a rank-one split torus action is jointly holomorphic in
the nonzero scalar and the point of the smooth scheme. -/
@[blueprint "rank_one_torus_complex_point_action_holomorphic"]
theorem rankOneTorusComplexPointActionHolomorphic
    (X : Over S) [ModObj (Grp.X T) X]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
      (fun p : ℂ × ComplexPoint X => borelUnit p.1 • p.2) {p | p.1 ≠ 0} := by
  -- The coordinate ring of the rank-one split torus is standard smooth of
  -- relative dimension `1` over `ℂ`: it is `ℂ[X]` localized away from `X`.
  have hcoord : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))) := by
    have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Polynomial ℂ) := by
      have hp : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card Unit) ℂ
          (MvPolynomial Unit ℂ) :=
        Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ Unit
      rw [Nat.card_unique] at hp
      haveI := hp
      exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
        (MvPolynomial.uniqueAlgEquiv ℂ Unit)
    have hL : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (LaurentPolynomial ℂ) := by
      letI : IsScalarTower ℂ (Polynomial ℂ) (LaurentPolynomial ℂ) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
            Polynomial.toLaurent_C]
          rfl
      haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial ℂ)
          (LaurentPolynomial ℂ) :=
        Algebra.IsStandardSmoothOfRelativeDimension.localization_away
          (Polynomial.X : Polynomial ℂ)
      haveI := h1
      exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 ℂ (Polynomial ℂ)
        (LaurentPolynomial ℂ)
    -- Transport along `ℂ[X;X⁻¹] ≃ₐ[ℂ] ℂ[Multiplicative (Fin 1 →₀ ℤ)]`.
    let evalIdx : (Fin 1 →₀ ℤ) ≃+ ℤ :=
      { toFun := fun x => x 0
        invFun := fun n => Finsupp.single 0 n
        map_add' := fun x y => rfl
        left_inv := by
          intro x
          apply Finsupp.ext
          intro i
          fin_cases i
          simp
        right_inv := by intro n; simp }
    let e : LaurentPolynomial ℂ ≃ₐ[ℂ]
        MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ)) :=
      (AddMonoidAlgebra.domCongr ℂ ℂ evalIdx.symm).trans
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin 1 →₀ ℤ))
    haveI := hL
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 e
  -- The rank-one split torus is smooth of relative dimension `1` over `S`.
  have hTS : SmoothOfRelativeDimension 1 (Grp.X T).hom := by
    unfold TauCeti.SplitTorus.groupScheme
    rw [TauCeti.DiagonalizableGroup.groupScheme_def ℂ
      (TauCeti.SplitTorus.characterGroup (Fin 1))]
    rw [TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff
      (P := @SmoothOfRelativeDimension 1) ℂ
      (TauCeti.DiagonalizableGroup.coordinateRing ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1))).obj]
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact hcoord
  haveI := hTS
  have hZ' : SmoothOfRelativeDimension (d + 1) ((Grp.X T) ⊗ X).hom := by
    rw [Over.tensorObj_hom]
    exact inferInstance
  haveI := hZ'
  -- The pairing into the cartesian product is holomorphic (child lemma).
  have hpair : ContMDiff (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      𝓘(ℂ, Fin (d + 1) → ℂ) ω
      (fun z : ComplexPoint (Grp.X T) × ComplexPoint X =>
        show Point ℂ ((Grp.X T) ⊗ X) from
          CartesianMonoidalCategory.lift z.1 z.2) :=
    complex_point_pair_holomorphic (X := Grp.X T) (Y := X) (d := 1) (e := d)
  -- Postcomposition with the algebraic action morphism is holomorphic.
  have hmap : ContMDiff (𝓘(ℂ, Fin (d + 1) → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
      (Point.map (γ[Grp.X T, X])) := by
    intro z
    refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin (d + 1) → ℂ))
        (I' := 𝓘(ℂ, Fin d → ℂ))).2 ⟨(Point.continuous_map _).continuousAt, ?_⟩
    have hz : z ∈ (localChart ((Grp.X T) ⊗ X) (d + 1) z).source :=
      mem_localChart_source _ _ z
    have ha := analyticAt_localChart_symm_map ((Grp.X T) ⊗ X) X (γ[Grp.X T, X])
      (d + 1) d z
      ((localChart ((Grp.X T) ⊗ X) (d + 1) z).map_source hz)
      (by
        rw [(localChart ((Grp.X T) ⊗ X) (d + 1) z).left_inv hz]
        exact mem_localChart_source _ _ _)
    have hX : chartAt (Fin (d + 1) → ℂ) z =
        localChart ((Grp.X T) ⊗ X) (d + 1) z := rfl
    have hY : chartAt (Fin d → ℂ) (Point.map (γ[Grp.X T, X]) z) =
        localChart X d (Point.map (γ[Grp.X T, X]) z) := rfl
    convert ha.contDiffAt.contDiffWithinAt
    · rw [extChartAt_coe, extChartAt_coe_symm, hX, hY]
      simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
    · rw [extChartAt_coe, hX]
      simp [modelWithCornersSelf_coe]
  have hψ := hmap.comp hpair
  -- The torus parametrization composed with the projection, paired with `Prod.snd`.
  have htorus : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
      (fun t : ℂ => show ComplexPoint (Grp.X T) from
        ClosedPointAction.pointsEquiv.symm (borelUnit t)) {t : ℂ | t ≠ 0} :=
    torus_point_map_holomorphic
  have hΦ : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω
      (fun p : ℂ × ComplexPoint X =>
        (show ComplexPoint (Grp.X T) from
          ClosedPointAction.pointsEquiv.symm (borelUnit p.1),
         p.2)) {p | p.1 ≠ 0} :=
    (htorus.comp contMDiffOn_fst (fun p hp => hp)).prodMk contMDiffOn_snd
  refine ContMDiffOn.congr ((hψ.contMDiffOn (s := Set.univ)
    |>.comp hΦ (by intro p _; exact Set.mem_univ _))) ?_
  intro p hp
  show CartesianMonoidalCategory.lift
      (ClosedPointAction.pointsEquiv.symm (borelUnit p.1)) p.2 ≫ γ[Grp.X T, X] = _
  rfl

end HodgeAtoms
