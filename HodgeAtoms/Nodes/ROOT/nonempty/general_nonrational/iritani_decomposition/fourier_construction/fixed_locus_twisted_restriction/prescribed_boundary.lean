module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transitivity_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transitivity_boundary
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory


/-- The pullback identification respects both arrows even when the target
presentations are prescribed independently of the source charts. -/
theorem bigJFixed_prescribed_boundary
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
    (hj : J.base = schemeStackSmoothAtlas S)
    (c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor) :
    let H := dmStackDerivedPullback τ hX hY
    ∃ (_ch : H.CommShift ℤ)
      (w : (τ ≫ (g.vcomp h) : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
        (f.vcomp h) ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
      (i : H.obj (U.pullback⟦(1 : ℤ)⟧) ≅ V.pullback⟦(1 : ℤ)⟧),
      H.IsTriangulated ∧
      H.map U.transitivity ≫ i.hom =
        (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val ≫ V.transitivity ∧
      i.hom ≫ V.middle = (H.map U.middle ≫ (H.commShiftIso 1).hom.app _) ≫
        (RelativeDmCotangentDescent hX hY hS hS (g.vcomp h) (f.vcomp h) τ (𝟙 _) w J K).val⟦(1 : ℤ)⟧' := by
  intro H
  have paste {A B C D : SchPseudofunctor.{0}} (u : A ⟶ B) (v : B ⟶ C) (p : A ⟶ C)
      (q : C ⟶ D) (e : u ≫ v ≅ p ≫ 𝟙 C) : Nonempty (u ≫ (v ≫ q) ≅ (p ≫ q) ≫ 𝟙 D) :=
    ⟨(Bicategory.associator u v q).symm ≪≫ Bicategory.whiskerRightIso e q ≪≫
      Bicategory.whiskerRightIso (Bicategory.rightUnitor p) q ≪≫
      (Bicategory.rightUnitor (p ≫ q)).symm⟩
  obtain ⟨w⟩ := paste (A := Y.toSchPseudofunctor) (B := X.toSchPseudofunctor)
    (C := B.toSchPseudofunctor) (D := (schemeStack S).toSchPseudofunctor) τ g f h c
  obtain ⟨ch,F',K',V',i,ht,hi,hi'⟩ := bigJFixed_uncut_boundary h hX hY hB hS hs τ U hj c w
  obtain ⟨j,hj₀,hj'⟩ := bigJFixed_transitivity_boundary V' V
  refine ⟨ch,w,i ≪≫ j,ht,?_,?_⟩
  · rw [Iso.trans_hom, ← Category.assoc, hi, Category.assoc, hj₀, ← Category.assoc,
      relativeDmCotangentDescent_comp_identitySquareIso]
  · rw [Iso.trans_hom, Category.assoc, hj', ← Category.assoc, hi', Category.assoc,
      ← Functor.map_comp, relativeDmCotangentDescent_comp_identitySquareIso]

end HodgeAtoms.Stack
