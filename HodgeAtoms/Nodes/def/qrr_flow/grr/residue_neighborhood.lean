module

public import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_section_open
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.FormallyUnramified
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry (relativeSingularIdeal IsAtWorstNodalOfRelativeDimensionOne Unramified)
open Stacks.AlgebraicGeometry.Scheme.Hom (relativeDifferentialsMap)
namespace HodgeAtoms

local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

/-- A marked branch through the singular locus has a smooth neighborhood on
which the inverse image of the singular scheme is exactly the marking.
Relative differentials restrict surjectively to this neighborhood. -/
theorem qrrCoverResidue_neighborhood {X V C Z P : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    (a : C ⟶ X) (g : C ⟶ Z) (b : P ⟶ Z) [IsSeparated b] (l : P ⟶ C)
    [AlgebraicGeometry.IsClosedImmersion l] (s : Z ⟶ P) (hs : s ≫ b = 𝟙 Z)
    (hl : l ≫ g = b) (hi : s ≫ l ≫ a = inc) (pb : IsPullback a g p (inc ≫ p))
    (hf : IsAtWorstNodalOfRelativeDimensionOne p) (hz : relativeSingularIdeal p ≤ inc.ker)
    (V₁ : P.Opens) (hv : Set.range s ⊆ (V₁ : Set P)) [SmoothOfRelativeDimension 1 (V₁.ι ≫ b)] :
    ∃ (B : Scheme.{0}) (k : B ⟶ X) (q : B ⟶ Z) (u : Z ⟶ B)
      (t : Z ⟶ (relativeSingularIdeal p).subscheme),
      SmoothOfRelativeDimension 1 q ∧ IsSeparated q ∧ AlgebraicGeometry.IsClosedImmersion u ∧
      u ≫ q = 𝟙 Z ∧ u ≫ k = inc ∧ IsPullback t u (relativeSingularIdeal p).subschemeι k ∧
      ∃ d : (Scheme.Modules.pullback k).obj Ω(p) ⟶ Ω(q), Epi d := by
  let i := (relativeSingularIdeal p).subschemeι
  let j := Limits.pullback.snd i a
  let n := Limits.pullback.snd j l
  have ha := IsPullback.of_hasPullback i a
  have hb := IsPullback.of_hasPullback j l
  have hc := hb.paste_horiz ha
  have hu : Unramified (j ≫ g) := MorphismProperty.of_isPullback
    (P := @Unramified) (ha.paste_vert pb) hf.unramified_relativeSingular
  have hn : Unramified (n ≫ b) := by
    rw [← hl, ← Category.assoc, ← hb.w, Category.assoc]
    exact MorphismProperty.comp_mem (@Unramified) _ _ inferInstance hu
  have hk : i.ker ≤ inc.ker := by simpa only [i, Scheme.IdealSheafData.ker_subschemeι] using hz
  let w := IsClosedImmersion.lift i inc hk
  let t := hc.lift w s ((IsClosedImmersion.lift_fac i inc hk).trans hi.symm)
  obtain ⟨U,hU,u,eu,hsq⟩ := qrrCoverResidue_sectionOpen b s hs n t
    (hc.lift_snd _ _ _) hn V₁ hv
  have hpb := hsq.paste_horiz hc
  have hq : (U.ι ≫ l) ≫ g = U.ι ≫ b := by rw [Category.assoc, hl]
  refine ⟨_, (U.ι ≫ l) ≫ a, (U.ι ≫ l) ≫ g, u, t ≫ Limits.pullback.fst j l ≫ Limits.pullback.fst i a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq, ← P.homOfLE_ι hU, Category.assoc]
    exact smoothOfRelativeDimension_comp (n := 0) (m := 1) _ _
  · rw [hq]
    infer_instance
  · exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) hpb inferInstance
  · rw [hq, ← Category.assoc, eu, hs]
  · rw [Category.assoc U.ι l a, ← Category.assoc, eu, hi]
  · rw [Category.assoc U.ι l a]
    exact hpb
  · have := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback
      a g p (inc ≫ p) pb
    let e := (Scheme.Modules.pullbackComp (U.ι ≫ l) a).symm.app Ω(p) ≪≫
      (Scheme.Modules.pullback (U.ι ≫ l)).mapIso (asIso (relativeDifferentialsMap a p g (inc ≫ p) pb.w))
    have := Stacks.ConormalSequenceRight.epi_relativeDifferentialsMap_of_formallyUnramified
      (U.ι ≫ l) g
    exact ⟨e.hom ≫ relativeDifferentialsMap (U.ι ≫ l) g ((U.ι ≫ l) ≫ g) (𝟙 Z) (by simp), inferInstance⟩

end HodgeAtoms
