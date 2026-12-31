module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_third_le

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms

/-- Complete the two commuting squares when the boundaries of the two triangles
are supplied existentially. -/
theorem bigJFixed_sum_maps {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B D P Q R X Y Z : DerivedCategory C}
    {a : A ⟶ B} {b : B ⟶ D} {p : P ⟶ Q} {q : Q ⟶ R}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    {x : A ⟶ X} {y : P ⟶ X} {z : B ⟶ Y} {t : Q ⟶ Y}
    (hu : Triangle.mk u v w ∈ distTriang _) (hX : X.IsLE 0)
    (h : A.IsLE 0 ∧ a ≫ z = x ≫ u ∧ ∃ d, Triangle.mk a b d ∈ distTriang _)
    (k : P.IsLE 0 ∧ p ≫ t = y ≫ u ∧ ∃ d, Triangle.mk p q d ∈ distTriang _)
    (low : IsIso ((homologyFunctor C 0).map (biprod.desc x y)) ∧
      Epi ((homologyFunctor C (-1)).map (biprod.desc x y)))
    (low' : IsIso ((homologyFunctor C 0).map (biprod.desc z t)) ∧
      Epi ((homologyFunctor C (-1)).map (biprod.desc z t))) :
    ∃ j : D ⊞ R ⟶ Z, biprod.map b q ≫ j = biprod.desc z t ≫ v ∧
      IsIso ((homologyFunctor C 0).map j) ∧ Epi ((homologyFunctor C (-1)).map j) := by
  obtain ⟨ha,hx,d,hd⟩ := h
  obtain ⟨hp,hy,e,he⟩ := k
  exact @bigJFixed_sum_third_le _ _ _ _ _ _ _ hd he hu ha hp hX x y z t hx hy low low'

end HodgeAtoms
