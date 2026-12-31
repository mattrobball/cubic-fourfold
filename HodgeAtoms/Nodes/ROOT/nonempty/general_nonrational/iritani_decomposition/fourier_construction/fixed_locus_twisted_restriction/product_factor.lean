module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_low
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_third_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import Mathlib.CategoryTheory.Triangulated.Functor
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cotangent

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Pull the transitivity triangle along one projection and compare its first arrow. -/
theorem bigJFixed_product_factor {K : Type} [Field K]
    {W X A D : StackOver (Spec (CommRingCat.of K))}
    (hW : IsDeligneMumford W.X) (hX : IsDeligneMumford X.X)
    (hA : IsAlgebraicStack A.X) (hD : IsAlgebraicStack D.X)
    (x : StackOver.Hom W X) (u : StackOver.Hom D A)
    (p : StackOver.Hom X A) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (P : RelativeDmCotangentPresentation p.left) (L : RelativeDmCotangentPresentation k.left)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (F : RelativeDmCotangentPresentation (p.left ≫ A.toBase))
    (H : RelativeDmCotangentPresentation (k.left ≫ D.toBase))
    (T : StackCotangentTransitivityForComposite p.left A.toBase hX hA hS P F)
    (V : StackCotangentTransitivityForComposite k.left D.toBase hW hD hS L H)
    (a : (x.left ≫ (p.left ≫ A.toBase) : St W.X ⟶ St (schemeStack (Spec (CommRingCat.of K)))) ≅
          (k.left ≫ D.toBase) ≫ 𝟙 _) :
    let R := dmStackDerivedPullback x.left hX hW
    let l := relativeDmCotangentChangeBaseMap A.toBase _ T.chartComparison hX hA hS
    let m := relativeDmCotangentChangeBaseMap D.toBase _ V.chartComparison hW hD hS
    ((R.obj (F.cotangentObject hX hS)).IsLE 0) ∧
    (R.map l ≫ (RelativeDmCotangentDescent hX hW hA hD p.left k.left x.left u.left e P L).val =
      (RelativeDmCotangentDescent hX hW hS hS _ _ x.left _ a F H).val ≫ m) ∧
    ∃ δ, Triangle.mk (R.map l) (R.map T.transitivity) δ ∈ distTriang _ := by
  intro R l m
  have cu : (u.left ≫ A.toBase : St D.X ⟶ St (schemeStack (Spec (CommRingCat.of K)))) ≅
      D.toBase ≫ 𝟙 _ := eqToIso (Over.w u) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) D.toBase).symm
  have hx := relativeDmCotangentChangeBaseMap_baseChange_square hX hW hA hD hS hS
    _ _ p.left k.left A.toBase D.toBase _ _ x.left u.left _ cu e a F H P L T.chartComparison V.chartComparison
  have hT : Triangle.mk (relativeDmCotangentChangeBaseMap A.toBase _ T.chartComparison hX hA hS)
      T.transitivity T.middle ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    have h := T.distinguished
    rw [T.boundary_eq] at h
    exact h
  obtain ⟨⟨cx,tx⟩,rx⟩ := dmStackDerivedPullback_isTriangulated_isLE x.left hX hW
  exact ⟨rx 0 _ (relativeDmCotangent_isLE F hX hS), hx, _, R.map_distinguished _ hT⟩

end HodgeAtoms
