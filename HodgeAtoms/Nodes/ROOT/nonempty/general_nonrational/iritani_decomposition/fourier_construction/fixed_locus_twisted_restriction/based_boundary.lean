module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_product_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ground
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


/-- The two summands of a product give the individual absolute boundaries
when all three boundaries are expressed over the same presentation. -/
theorem bigJFixed_based_boundary {a b : ℤ} {Q : StackInGroupoids.{0}}
    {A B D : StackOver (Spec (CommRingCat.of ℂ))}
    (hQ : IsDeligneMumford Q)
    (hA : SmoothAlgebraicStackOfDimension A a) (hB : SmoothAlgebraicStackOfDimension B b)
    (hD : SmoothAlgebraicStackOfDimension D (a+b))
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : St Q ⟶ St A.X) (q : St Q ⟶ St B.X) (k : St Q ⟶ St D.X)
    (e : 𝟙 _ ≫ p ≅ k ≫ u.left) (f : 𝟙 _ ≫ q ≅ k ≫ v.left)
    (P : RelativeDmCotangentPresentation p) (Q' : RelativeDmCotangentPresentation q)
    (L : RelativeDmCotangentPresentation k)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (F : RelativeDmCotangentPresentation (p ≫ A.toBase))
    (G : RelativeDmCotangentPresentation (q ≫ B.toBase))
    (H : RelativeDmCotangentPresentation (k ≫ D.toBase))
    (T : StackCotangentTransitivityForComposite p A.toBase hQ hA.1 hS P F)
    (U : StackCotangentTransitivityForComposite q B.toBase hQ hB.1 hS Q' G)
    (V : StackCotangentTransitivityForComposite k D.toBase hQ hD.1 hS L H)
    (hF : F.base = schemeStackSmoothAtlas _) (hG : G.base = schemeStackSmoothAtlas _)
    (_hH : H.base = schemeStackSmoothAtlas _)
    {z : St Q ⟶ St (schemeStack (Spec (CommRingCat.of ℂ)))}
    (Z : RelativeDmCotangentPresentation z)
    (d : 𝟙 _ ≫ (p ≫ A.toBase) ≅ z ≫ 𝟙 _)
    (d' : 𝟙 _ ≫ (q ≫ B.toBase) ≅ z ≫ 𝟙 _)
    (w : 𝟙 _ ≫ (k ≫ D.toBase) ≅ z ≫ 𝟙 _) :
    ∃ j : T.pullback⟦(1 : ℤ)⟧ ⊞ U.pullback⟦(1 : ℤ)⟧ ≅ V.pullback⟦(1 : ℤ)⟧,
      biprod.map T.transitivity U.transitivity ≫ j.hom =
        biprod.desc (bigJFixed_loop_map hQ hA.1 hD.1 u.left e P L)
          (bigJFixed_loop_map hQ hB.1 hD.1 v.left f Q' L) ≫ V.transitivity ∧
      j.hom ≫ V.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) w H Z)⟦(1 : ℤ)⟧' = biprod.desc
        (T.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) d F Z)⟦(1 : ℤ)⟧')
        (U.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) d' G Z)⟦(1 : ℤ)⟧') := by
  let g := (λ_ (k ≫ D.toBase)).symm ≪≫ w
  let b₁ := d ≪≫ g.symm ≪≫ (ρ_ (k ≫ D.toBase)).symm
  let b₂ := d' ≪≫ g.symm ≪≫ (ρ_ (k ≫ D.toBase)).symm
  obtain ⟨j,hj,hj'⟩ := bigJFixed_test_product_boundary hQ hA hB hD u v uv p q k e f
    P Q' L hS F G H T U V hF hG _hH b₁ b₂
  refine ⟨j,hj,?_⟩
  have h₁ := bigJFixed_loop_ground hQ hS hS hS b₁ w d (ρ_ (𝟙 _)) F H Z
  have h₂ := bigJFixed_loop_ground hQ hS hS hS b₂ w d' (ρ_ (𝟙 _)) G H Z
  rw [reassoc_of% hj']
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc,biprod.inl_desc,Category.assoc,← Functor.map_comp,h₁]
  · rw [biprod.inr_desc_assoc,biprod.inr_desc,Category.assoc,← Functor.map_comp,h₂]
end HodgeAtoms.Stack
