module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import Mathlib.CategoryTheory.Limits.Over
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- Refine a Zariski sieve on a slice so each of its arrows factors through
an open subscheme which belongs to the refined sieve. -/
theorem zariskiOpenSieveRefinement {B : Scheme.{0}} {S : Over B} (R : Sieve S)
    (hR : R ∈ Scheme.zariskiTopology.over B S) :
    ∃ R' : Sieve S, R' ∈ Scheme.zariskiTopology.over B S ∧ R' ≤ R ∧
      ∀ i : R'.arrows.category, ∃ V : S.left.Opens,
        R' (Over.homMk V.ι rfl : Over.mk (V.ι ≫ S.hom) ⟶ S) ∧
          Set.range i.obj.hom.left ⊆ V := by
  have hJ : Scheme.zariskiTopology.over B =
      (Scheme.zariskiPrecoverage.comap (Over.forget B)).toGrothendieck :=
    over_toGrothendieck_eq_toGrothendieck_comap_forget _ B
  rw [hJ] at hR ⊢
  obtain ⟨P, hP, hle⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hR
  obtain ⟨I, U, f, rfl⟩ := Presieve.exists_eq_ofArrows P
  have ho : ∀ i, IsOpenImmersion (f i).left := by
    simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      Scheme.ofArrows_mem_precoverage_iff, Over.forget_map] at hP
    exact hP.2
  refine ⟨Sieve.ofArrows U f, Precoverage.generate_mem_toGrothendieck hP, ?_, ?_⟩
  · rw [← Sieve.generate_sieve R]
    exact Sieve.generate_mono hle
  intro i
  obtain ⟨j, g, hg⟩ := (Sieve.mem_ofArrows_iff U f i.obj.hom).mp i.property
  refine ⟨(f j).left.opensRange, ?_, ?_⟩
  · refine (Sieve.mem_ofArrows_iff U f _).mpr ⟨j,
      Over.homMk (f j).left.isoOpensRange.inv ?_, ?_⟩
    · rw [← Over.w (f j), Scheme.Hom.isoOpensRange_inv_comp_assoc]
      rfl
    · exact Over.OverMorphism.ext (Scheme.Hom.isoOpensRange_inv_comp _).symm
  · rw [hg]
    rintro _ ⟨x, rfl⟩
    exact ⟨g.left x, rfl⟩

end HodgeAtoms
