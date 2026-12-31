module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_overlap

import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor


/-- The relative maps over a scheme carry the same incoming
absolute arrow. In particular the comparison only depends on the
test base, even when the curve stacks differ. -/
theorem bigJFixed_loop_ground {X B D : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack (schemeStack S))
    (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St (schemeStack S)} {q : St X ⟶ St B} {s : St X ⟶ St D}
    {a : St B ⟶ St (schemeStack S)} {b : St D ⟶ St B} {d : St D ⟶ St (schemeStack S)}
    (e : 𝟙 _ ≫ p ≅ q ≫ a) (f : 𝟙 _ ≫ q ≅ s ≫ b)
    (g : 𝟙 _ ≫ p ≅ s ≫ d) (β : b ≫ a ≅ d)
    (P : RelativeDmCotangentPresentation p) (Q : RelativeDmCotangentPresentation q)
    (U : RelativeDmCotangentPresentation s) :
    bigJFixed_loop_map hX hC hB a e P Q ≫ bigJFixed_loop_map hX hB hD b f Q U =
    bigJFixed_loop_map hX hC hD d g P U := by
  have h := bigJFixed_loop_square hX hC hB hC hD e f ((λ_ p) ≪≫ (ρ_ p).symm)
    g (β ≪≫ (ρ_ d).symm) (by
      apply Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro u
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact schemeStack_hom_subsingleton (S := S) u _ _) P Q P U
  rw [bigJFixed_loop_identity hX hC P, Category.id_comp] at h
  exact h

end HodgeAtoms.Stack
