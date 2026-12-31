module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_domain_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- Two presentations of the domain term over isomorphic maps to one
smooth base are isomorphic, compatibly with the transitivity arrows, and
the comparison of relative cotangent complexes is an isomorphism. -/
theorem bigJFixed_domain_recell {X B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (_hs : IsSmoothOver ⟨B,h⟩)
    {p p' : St X ⟶ St B} (c : 𝟙 _ ≫ p ≅ p' ≫ 𝟙 _)
    (G : RelativeDmCotangentPresentation p) (G' : RelativeDmCotangentPresentation p')
    (J : RelativeDmCotangentPresentation (p ≫ h)) (J' : RelativeDmCotangentPresentation (p' ≫ h))
    (U : StackCotangentTransitivityForComposite p h hX hB hS G J)
    (U' : StackCotangentTransitivityForComposite p' h hX hB hS G' J')
    (_hj : J.base = schemeStackSmoothAtlas S) (_hj' : J'.base = schemeStackSmoothAtlas S) :
    IsIso (bigJFixed_loop_map hX hB hB (𝟙 _) c G G') ∧
    ∃ i : U.pullback⟦(1 : ℤ)⟧ ≅ U'.pullback⟦(1 : ℤ)⟧,
      U.transitivity ≫ i.hom = bigJFixed_loop_map hX hB hB (𝟙 _) c G G' ≫ U'.transitivity := by
  have iso {C : StackInGroupoids.{0}} (hC : IsAlgebraicStack C)
      {g g' : St X ⟶ St C} (a : 𝟙 _ ≫ g ≅ g' ≫ 𝟙 _)
      (F : RelativeDmCotangentPresentation g) (F' : RelativeDmCotangentPresentation g') :
      IsIso (bigJFixed_loop_map hX hC hC (𝟙 _) a F F') := by
    have := isIso_relativeDmCotangentDescent_of_equiv hX hX hC hC g g' (𝟙 (St X))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id X) (𝟙 (St C))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id C) a F F'
    simp only [bigJFixed_loop_map_eq]
    infer_instance
  have hi := iso hB c G G'
  refine ⟨hi,?_⟩
  let d : 𝟙 (St B) ≫ h ≅ h ≫ 𝟙 (St (schemeStack S)) := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) h ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) h).symm
  let t : 𝟙 _ ≫ (p ≫ h) ≅ (p' ≫ h) ≫ 𝟙 _ :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c h ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p' d ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm
  have ht := iso hS t J J'
  let l := relativeDmCotangentChangeBaseMap h _ U.chartComparison hX hB hS
  let m := relativeDmCotangentChangeBaseMap h _ U'.chartComparison hX hB hS
  have h₁ : Triangle.mk l U.transitivity U.middle ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    have h := U.distinguished
    rw [U.boundary_eq] at h
    exact h
  have h₂ : Triangle.mk m U'.transitivity U'.middle ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    have h := U'.distinguished
    rw [U'.boundary_eq] at h
    exact h
  have comm : l ≫ bigJFixed_loop_map hX hB hB (𝟙 _) c G G' =
      bigJFixed_loop_map hX hS hS (𝟙 _) t J J' ≫ m := by
    have sq := relativeDmCotangentChangeBaseMap_baseChange_square hX hX hB hB hS hS
      _ _ p p' h h _ _ (𝟙 _) (𝟙 _) (𝟙 _) d c t J J' G G' U.chartComparison U'.chartComparison
    have hn := (dmDerivedPullbackIdentityIso X hX).inv.naturality l
    simp only [Functor.id_map] at hn
    simp only [bigJFixed_loop_map_eq]
    rw [reassoc_of% hn,Category.assoc]
    exact congrArg (fun f => (dmDerivedPullbackIdentityIso X hX).inv.app _ ≫ f) sq
  let e := isoTriangleOfIso₁₂ _ _ h₁ h₂ (asIso (bigJFixed_loop_map hX hS hS (𝟙 _) t J J'))
    (asIso (bigJFixed_loop_map hX hB hB (𝟙 _) c G G')) comm
  exact ⟨Triangle.π₃.mapIso e, e.hom.comm₂⟩
end HodgeAtoms.Stack
