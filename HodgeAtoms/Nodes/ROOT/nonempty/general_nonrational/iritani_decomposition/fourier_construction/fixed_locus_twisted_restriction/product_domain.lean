module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_low
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import Mathlib.CategoryTheory.Triangulated.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_factor

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Comparison of shifted source terms over a product, compatible with both transitivity maps. -/
theorem bigJFixed_product_domain {K : Type} [Field K]
    {W X Y A B D : StackOver (Spec (CommRingCat.of K))}
    (hW : IsDeligneMumford W.X) (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (hA : IsAlgebraicStack A.X) (hB : IsAlgebraicStack B.X) (hD : IsAlgebraicStack D.X)
    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (f : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ k.left ≫ v.left)
    (P : RelativeDmCotangentPresentation p.left) (Q : RelativeDmCotangentPresentation q.left)
    (L : RelativeDmCotangentPresentation k.left)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (F : RelativeDmCotangentPresentation (p.left ≫ A.toBase))
    (G : RelativeDmCotangentPresentation (q.left ≫ B.toBase))
    (H : RelativeDmCotangentPresentation (k.left ≫ D.toBase))
    (T : StackCotangentTransitivityForComposite p.left A.toBase hX hA hS P F)
    (U : StackCotangentTransitivityForComposite q.left B.toBase hY hB hS Q G)
    (V : StackCotangentTransitivityForComposite k.left D.toBase hW hD hS L H) :
    let α := (RelativeDmCotangentDescent hX hW hA hD p.left k.left x.left u.left e P L).val
    let β := (RelativeDmCotangentDescent hY hW hB hD q.left k.left y.left v.left f Q L).val
    let R := dmStackDerivedPullback x.left hX hW
    let S := dmStackDerivedPullback y.left hY hW
    ∃ j : R.obj (T.pullback⟦(1 : ℤ)⟧) ⊞ S.obj (U.pullback⟦(1 : ℤ)⟧) ⟶ V.pullback⟦(1 : ℤ)⟧,
      biprod.map (R.map T.transitivity) (S.map U.transitivity) ≫ j =
        biprod.desc α β ≫ V.transitivity ∧
      IsIso ((homologyFunctor _ 0).map j) ∧ Epi ((homologyFunctor _ (-1)).map j) := by
  intro α β R S
  obtain ⟨a,b,low⟩ := bigJFixed_product_point hW hX hY x y xy p q k hS F G H
  have low' := bigJFixed_product_low hW hX hY hA hB hD x y xy u v uv p q k e f P Q L
  have hx := bigJFixed_product_factor hW hX hA hD x u p k e P L hS F H T V a
  have hy := bigJFixed_product_factor hW hY hB hD y v q k f Q L hS G H U V b
  have hV : Triangle.mk (relativeDmCotangentChangeBaseMap D.toBase _ V.chartComparison hW hD hS)
      V.transitivity V.middle ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    have h := V.distinguished
    rw [V.boundary_eq] at h
    exact h
  exact bigJFixed_sum_maps hV (relativeDmCotangent_isLE H hW hS) hx hy low low'

end HodgeAtoms
