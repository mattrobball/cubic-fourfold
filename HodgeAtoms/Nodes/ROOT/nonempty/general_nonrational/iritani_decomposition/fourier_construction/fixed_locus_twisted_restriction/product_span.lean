module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kunneth_product
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import TauCeti.Geometry.Manifold.Morse.Generic.Inequalities

public noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Manifold ContDiff
namespace HodgeAtoms
open QRR

/-- Künneth spanning for any scheme product square over the complex point. -/
theorem bigJFixed_product_span (X Y Z : SmoothProjectiveComplexVariety)
    (p : Z.over ⟶ X.over) (q : Z.over ⟶ Y.over)
    (h : IsPullback p.left q.left X.over.hom Y.over.hom) :
    Submodule.span ℂ (Set.range fun v : CohomologyRing X × CohomologyRing Y =>
      ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom v.1 *
      ordinaryCohomologyPullback ℂ (complexAnalytification.map q).hom v.2) = ⊤ := by
  let M := TopCat.of (ComplexPoint X.over)
  let N := TopCat.of (ComplexPoint Y.over)
  let f : C(ComplexPoint Z.over, ComplexPoint X.over × ComplexPoint Y.over) :=
    (Point.continuousMap p).prodMk (Point.continuousMap q)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Over.OverMorphism.ext
      apply h.hom_ext
      · exact congrArg (fun z : ComplexPoint X.over × ComplexPoint Y.over => z.1.left) hab
      · exact congrArg (fun z : ComplexPoint X.over × ComplexPoint Y.over => z.2.left) hab
    · rintro ⟨a,b⟩
      have w := (Over.w a).trans (Over.w b).symm
      let g := h.lift a.left b.left w
      have hg : g ≫ Z.over.hom = (Over.mk (𝟙 _)).hom := by
        rw [← Over.w p, ← Category.assoc, show g ≫ p.left = a.left from h.lift_fst _ _ _, Over.w a]
      exact ⟨Over.homMk g hg, Prod.ext (Over.OverMorphism.ext (h.lift_fst _ _ _))
        (Over.OverMorphism.ext (h.lift_snd _ _ _))⟩
  have : CompactSpace (ComplexPoint Z.over) := IsProjective.complexPoint_compactSpace
  have : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
  have : T2Space (ComplexPoint Y.over) := IsProjective.complexPoint_t2Space
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) f.continuous
  let g := e.symm.toContinuousMap
  have gf : g.comp f = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
  let P := Submodule.span ℂ (Set.range fun v : CohomologyRing X × CohomologyRing Y =>
    ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom v.1 *
    ordinaryCohomologyPullback ℂ (complexAnalytification.map q).hom v.2)
  apply Submodule.eq_top_iff'.mpr
  intro z
  suffices ∀ w : OrdinaryCohomologyRing ↥(M ⊗ N) ℂ, ordinaryCohomologyPullback ℂ f w ∈ P by
    have he := ordinaryCohomologyPullback_comp f g z
    rw [gf] at he
    exact ((he.symm.trans (ordinaryCohomologyPullback_id _ z)) ▸
      this (ordinaryCohomologyPullback ℂ g z) : z ∈ P)
  refine bigJFixed_kunneth_product M N ?_ (P.comap (ordinaryCohomologyPullback ℂ f).toLinearMap) ?_
  · intro n
    obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension X.over.hom
    let E := Fin d → ℂ
    let : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint X.over) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint X.over))
    exact TauCeti.finite_singularHomology_of_compactSpace (ComplexPoint X.over)
      𝓘(ℝ, E) (ModuleCat.of ℂ ℂ) n
  · intro a b
    apply Submodule.subset_span (s := Set.range fun v : CohomologyRing X × CohomologyRing Y =>
      ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom v.1 *
      ordinaryCohomologyPullback ℂ (complexAnalytification.map q).hom v.2)
    refine ⟨(a,b), ?_⟩
    exact (congrArg₂ (· * ·) (ordinaryCohomologyPullback_comp f (fst M N).hom a)
      (ordinaryCohomologyPullback_comp f (snd M N).hom b)).trans
        (map_mul (ordinaryCohomologyPullback ℂ f) _ _).symm
end HodgeAtoms
