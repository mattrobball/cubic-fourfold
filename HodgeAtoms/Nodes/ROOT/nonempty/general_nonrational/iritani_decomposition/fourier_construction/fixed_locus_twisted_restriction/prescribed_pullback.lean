module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transitivity_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The pullback identification respects transitivity even when the target
presentations are prescribed independently of the source charts. -/
theorem bigJFixed_prescribed_pullback
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    (τ : StackInGroupoids.Hom Y X)
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    {K : RelativeDmCotangentPresentation (f.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (V : StackCotangentTransitivityForComposite f h hY hB hS F K)
    (hj : J.base = schemeStackSmoothAtlas S) (hk : K.base = schemeStackSmoothAtlas S)
    (c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor) :
      ∃ i : (dmStackDerivedPullback τ hX hY).obj (U.pullback⟦(1 : ℤ)⟧) ≅ V.pullback⟦(1 : ℤ)⟧,
      (dmStackDerivedPullback τ hX hY).map U.transitivity ≫ i.hom =
        (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val ≫ V.transitivity := by
  have paste {A B C D : SchPseudofunctor.{0}} (u : A ⟶ B) (v : B ⟶ C) (p : A ⟶ C)
      (q : C ⟶ D) (e : u ≫ v ≅ p ≫ 𝟙 C) : Nonempty (u ≫ (v ≫ q) ≅ (p ≫ q) ≫ 𝟙 D) :=
    ⟨(Bicategory.associator u v q).symm ≪≫ Bicategory.whiskerRightIso e q ≪≫
      Bicategory.whiskerRightIso (Bicategory.rightUnitor p) q ≪≫
      (Bicategory.rightUnitor (p ≫ q)).symm⟩
  obtain ⟨w⟩ := paste (A := Y.toSchPseudofunctor) (B := X.toSchPseudofunctor)
    (C := B.toSchPseudofunctor) (D := (schemeStack S).toSchPseudofunctor) τ g f h c
  obtain ⟨F',K',V',hk',P,ha,hp,he,_⟩ := bigJFixed_uncut_geometry h hX hY hB hS τ U hj c w
  obtain ⟨i,hi⟩ := bigJFixed_uncut_transitivity h hX hY hB hS hs τ U V' hj hk' P ha hp he
  obtain ⟨j,hj'⟩ := bigJFixed_transitivity_iso V' V
  refine ⟨i ≪≫ j, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, hi, Category.assoc, hj', ← Category.assoc,
    relativeDmCotangentDescent_comp_identitySquareIso]

end HodgeAtoms.Stack
