module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_amplitude
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Resolve the sum of fixed relative maps and moving domain deformations.
It is a retract of the sum of the full relative and domain complexes, and
is globally presented via the cone of the moving absolute summand. -/
theorem bigJFixed_augmented_resolution {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {E G T M S U V W : DerivedCategory (DifferentialStackModules X)}
    {i : E ⟶ G} {b : G ⟶ T} {c : T ⟶ E⟦(1 : ℤ)⟧}
    (fixed : Triangle.mk i b c ∈ distTriang _) (j : T ⊞ M ≅ S)
    {a : U ⟶ V} {p : V ⟶ S} {d : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a p d ∈ distTriang _) (e : E ⊞ W ≅ U)
    (h : d ≫ (e.inv ≫ biprod.fst)⟦(1 : ℤ)⟧' = j.inv ≫ biprod.fst ≫ c)
    (L : Retract G V) (P : GlobalTwoTermPresentation X hX V)
    (hs : PerfectAmplitudeComplex X hX S) (hw : W.IsLE 0) :
    Nonempty (GlobalTwoTermPresentation X hX (G ⊞ M)) := by
  obtain ⟨v,w,cone⟩ := bigJFixed_augmented_cone fixed j full e h
  let ρ : Retract (G ⊞ M) (V ⊞ S) :=
    { i := biprod.map L.i (biprod.inr ≫ j.hom)
      r := biprod.map L.r (j.inv ≫ biprod.snd)
      retract := by
        apply biprod.hom_ext' <;> simp }
  exact bigJFixed_cone_presentation hX P cone hw
    (perfectAmplitudeComplex_of_retract ρ (bigJFixed_augmented_amplitude hX P hs))

end HodgeAtoms.Stack
