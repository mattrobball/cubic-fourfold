module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_boundary

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Split the boundary for two prescribed models of the domain terms.
The first relative comparison lands in the specified first summand. -/
theorem bigJFixed_based_sum {a b : ℤ} {Q : StackInGroupoids.{0}}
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
    (hH : H.base = schemeStackSmoothAtlas _)
    {z : St Q ⟶ St (schemeStack (Spec (CommRingCat.of ℂ)))}
    (Z : RelativeDmCotangentPresentation z)
    (d : 𝟙 _ ≫ (p ≫ A.toBase) ≅ z ≫ 𝟙 _)
    (d' : 𝟙 _ ≫ (q ≫ B.toBase) ≅ z ≫ 𝟙 _)
    (w : 𝟙 _ ≫ (k ≫ D.toBase) ≅ z ≫ 𝟙 _)
    {D₁ D₂ : D[Q]} (i : D₁ ≅ T.pullback⟦(1 : ℤ)⟧) (i' : D₂ ≅ U.pullback⟦(1 : ℤ)⟧)
    {m : D₁ ⟶ (Z.cotangentObject hQ hS)⟦(1 : ℤ)⟧}
    {m' : D₂ ⟶ (Z.cotangentObject hQ hS)⟦(1 : ℤ)⟧}
    (hm : m = i.hom ≫ T.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) d F Z)⟦(1 : ℤ)⟧')
    (hm' : m' = i'.hom ≫ U.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) d' G Z)⟦(1 : ℤ)⟧') :
    ∃ j : D₁ ⊞ D₂ ≅ V.pullback⟦(1 : ℤ)⟧,
      (T.transitivity ≫ i.inv) ≫ biprod.inl ≫ j.hom =
        bigJFixed_loop_map hQ hA.1 hD.1 u.left e P L ≫ V.transitivity ∧
      j.hom ≫ V.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) w H Z)⟦(1 : ℤ)⟧' =
        biprod.desc m m' := by
  obtain ⟨j, ht, hj⟩ := bigJFixed_based_boundary hQ hA hB hD u v uv p q k e f P Q' L hS
    F G H T U V hF hG hH Z d d' w
  refine ⟨biprod.mapIso i i' ≪≫ j,?_,?_⟩
  · have h := biprod.inl ≫= ht
    rw [biprod.inl_map_assoc, biprod.inl_desc_assoc] at h
    simp only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc, biprod.inl_map_assoc,
      Iso.inv_hom_id_assoc, h]
  · rw [Iso.trans_hom, biprod.mapIso_hom, Category.assoc, hj, hm, hm']
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc,biprod.inl_desc,biprod.inl_desc]
    · rw [biprod.inr_map_assoc,biprod.inr_desc,biprod.inr_desc]
end HodgeAtoms.Stack
