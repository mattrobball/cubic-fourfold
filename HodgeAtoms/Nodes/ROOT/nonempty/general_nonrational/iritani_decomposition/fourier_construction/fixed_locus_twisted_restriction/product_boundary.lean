module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_mapped_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import Mathlib.CategoryTheory.Triangulated.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_factor

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_transitivity
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


/-- For two smooth bases over the complex numbers the shifted domain
term on a product is the sum of the two pulled terms, compatibly with
the relative and absolute cotangent arrows. -/
theorem bigJFixed_product_boundary {a b : ℤ}
    {W X Y A B D : StackOver (Spec (CommRingCat.of ℂ))}
    (hW : IsDeligneMumford W.X) (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (hA : SmoothAlgebraicStackOfDimension A a) (hB : SmoothAlgebraicStackOfDimension B b)
    (hD : SmoothAlgebraicStackOfDimension D (a+b))
    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (f : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ k.left ≫ v.left)
    (P : RelativeDmCotangentPresentation p.left) (Q : RelativeDmCotangentPresentation q.left)
    (L : RelativeDmCotangentPresentation k.left)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (F : RelativeDmCotangentPresentation (p.left ≫ A.toBase))
    (G : RelativeDmCotangentPresentation (q.left ≫ B.toBase))
    (H : RelativeDmCotangentPresentation (k.left ≫ D.toBase))
    (T : StackCotangentTransitivityForComposite p.left A.toBase hX hA.1 hS P F)
    (U : StackCotangentTransitivityForComposite q.left B.toBase hY hB.1 hS Q G)
    (V : StackCotangentTransitivityForComposite k.left D.toBase hW hD.1 hS L H)
    (hF : F.base = schemeStackSmoothAtlas _) (hG : G.base = schemeStackSmoothAtlas _)
    (hH : H.base = schemeStackSmoothAtlas _) :
    let α := (RelativeDmCotangentDescent hX hW hA.1 hD.1 p.left k.left x.left u.left e P L).val
    let β := (RelativeDmCotangentDescent hY hW hB.1 hD.1 q.left k.left y.left v.left f Q L).val
    let R := dmStackDerivedPullback x.left hX hW
    let S := dmStackDerivedPullback y.left hY hW
    ∃ (_cx : R.CommShift ℤ) (_cy : S.CommShift ℤ)
      (a₀ : (x.left ≫ (p.left ≫ A.toBase) : St W.X ⟶ St (schemeStack (Spec (CommRingCat.of ℂ)))) ≅
          (k.left ≫ D.toBase) ≫ 𝟙 _)
      (b₀ : (y.left ≫ (q.left ≫ B.toBase) : St W.X ⟶ St (schemeStack (Spec (CommRingCat.of ℂ)))) ≅
          (k.left ≫ D.toBase) ≫ 𝟙 _)
      (j : R.obj (T.pullback⟦(1 : ℤ)⟧) ⊞ S.obj (U.pullback⟦(1 : ℤ)⟧) ≅ V.pullback⟦(1 : ℤ)⟧),
      biprod.map (R.map T.transitivity) (S.map U.transitivity) ≫ j.hom =
        biprod.desc α β ≫ V.transitivity ∧
      j.hom ≫ V.middle = biprod.desc
        ((R.map T.middle ≫ (R.commShiftIso 1).hom.app _) ≫
          (RelativeDmCotangentDescent hX hW hS hS _ _ x.left _ a₀ F H).val⟦(1 : ℤ)⟧')
        ((S.map U.middle ≫ (S.commShiftIso 1).hom.app _) ≫
          (RelativeDmCotangentDescent hY hW hS hS _ _ y.left _ b₀ G H).val⟦(1 : ℤ)⟧') ∧
      R.IsTriangulated ∧
      S.IsTriangulated := by
  intro α β R S
  obtain ⟨a₀,b₀,low⟩ := bigJFixed_product_point hW hX hY x y xy p q k hS F G H
  have low' := bigJFixed_product_low hW hX hY hA.1 hB.1 hD.1 x y xy u v uv p q k e f P Q L
  have hx := bigJFixed_product_factor hW hX hA.1 hD.1 x u p k e P L hS F H T V a₀
  have hy := bigJFixed_product_factor hW hY hB.1 hD.1 y v q k f Q L hS G H U V b₀
  obtain ⟨cx,tx,hT⟩ := bigJFixed_mapped_transitivity T hW x.left
  obtain ⟨cy,ty,hU⟩ := bigJFixed_mapped_transitivity U hW y.left
  obtain ⟨j,hj,hb,h₀,h₁⟩ := bigJFixed_sum_mapped_boundary hT hU
    (bigJFixed_transitivity_distinguished V) (relativeDmCotangent_isLE H hW hS)
    ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ low low'
  have ht := perfectAmplitudeComplex_dmPullback x.left hX hW
    (bigJFixed_domain_amplitude hX hA.1 hS p.left A.toBase P F T hA.2.1)
  have hu := perfectAmplitudeComplex_dmPullback y.left hY hW
    (bigJFixed_domain_amplitude hY hB.1 hS q.left B.toBase Q G U hB.2.1)
  have hjiso : IsIso j := bigJFixed_domain_iso hW hS hX hA T hF x.left hY hB U hG y.left hD V hH
    (bigJFixed_perfect_sum hW ht hu) (binaryBiproductTriangle_distinguished _ _) j h₀ h₁
  refine ⟨cx,cy,a₀,b₀,@asIso _ _ _ _ j hjiso,hj,?_,tx,ty⟩
  exact hb


end HodgeAtoms.Stack

