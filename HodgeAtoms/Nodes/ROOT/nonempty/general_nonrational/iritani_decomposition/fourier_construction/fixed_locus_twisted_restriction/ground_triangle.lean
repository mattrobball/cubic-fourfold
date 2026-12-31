module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ground
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_transitivity

import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor


open CategoryTheory.Pretriangulated

/-- Express both absolute maps of the transitivity triangle
using a single reference cotangent object. -/
theorem bigJFixed_ground_triangle {X B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack (schemeStack S)) (hB : IsAlgebraicStack B)
    {p : St X ⟶ St (schemeStack S)} {q : St X ⟶ St B} {s : St B ⟶ St (schemeStack S)}
    (H : RelativeDmCotangentPresentation p)
    {L : RelativeDmCotangentPresentation q} {F : RelativeDmCotangentPresentation (q ≫ s)}
    (T : StackCotangentTransitivityForComposite q s hX hB hS L F)
    (e : 𝟙 _ ≫ p ≅ q ≫ s) (d : 𝟙 _ ≫ (q ≫ s) ≅ p ≫ 𝟙 _) :
    Triangle.mk (bigJFixed_loop_map hX hS hB s e H L) T.transitivity
      (T.middle ≫ (bigJFixed_loop_map hX hS hS (𝟙 _) d F H)⟦(1 : ℤ)⟧') ∈ distTriang _ := by
  have hi : IsIso (bigJFixed_loop_map hX hS hS (𝟙 _) d F H) := by
    have := isIso_relativeDmCotangentDescent_of_equiv hX hX hS hS (q ≫ s) p (𝟙 (St X))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id X) (𝟙 (St (schemeStack S)))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) d F H
    simp only [bigJFixed_loop_map_eq]
    infer_instance
  have hs := bigJFixed_loop_ground hX hS hS hB d e (λ_ (q ≫ s)) (ρ_ s) F H L
  have tr := bigJFixed_transitivity_distinguished T
  rw [relativeDmCotangentChangeBaseMap_eq_descent, ← bigJFixed_loop_map_eq] at tr
  refine isomorphic_distinguished _ tr _ (Iso.symm ?_)
  refine
    (Triangle.isoMk _ _ (asIso (bigJFixed_loop_map hX hS hS (𝟙 _) d F H))
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans hs.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

end HodgeAtoms.Stack
