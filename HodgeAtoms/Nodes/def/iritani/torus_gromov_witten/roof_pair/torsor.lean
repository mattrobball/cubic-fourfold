module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_translate
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- If `π : U ⟶ B` is an fppf `G`-torsor and `cover : U ⊗ X ⟶ Y` is an algebraic associated
bundle for a `G`-action `actX` on `X`, with `U ⊗ X` carrying the diagonal `G`-action, then
`cover : U ⊗ X ⟶ Y` is itself an fppf `G`-torsor. -/
theorem isFppfGTorsor_associatedBundle {S : Scheme.{u}}
    {G U X B : Over S} [GrpObj G] [ModObj G U] {actX : G ⊗ X ⟶ X}
    {π : U ⟶ B} [IsFppfGTorsor (G := G) π]
    {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (hY : IsAlgebraicAssociatedBundle γ[G, U] actX π Y cover)
    [ModObj G (U ⊗ X)]
    (hact : γ[G, U ⊗ X] =
      lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ actX)) :
    IsFppfGTorsor (G := G) cover := by
  obtain ⟨hpb, hInv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY
  have hactOver : γ[G, U ⊗ X] ≫ cover = snd G (U ⊗ X) ≫ cover := by
    rw [hact]
    exact hInv
  have hpbScheme : IsPullback cover.left (fst U X).left Y.hom π.left :=
    hpb.map (Over.forget S)
  have hFlatπ : Flat π.left := IsFppfGTorsor.isFlat (G := G) (π := π)
  have hSurjπ : Surjective π.left := IsFppfGTorsor.isSurjective (G := G) (π := π)
  have hLfpπ : LocallyOfFinitePresentation π.left :=
    IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := π)
  have hFlatCover : Flat cover.left :=
    MorphismProperty.of_isPullback (P := @Flat) hpbScheme.flip hFlatπ
  have hSurjCover : Surjective cover.left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpbScheme.flip hSurjπ
  have hLfpCover : LocallyOfFinitePresentation cover.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpbScheme.flip hLfpπ
  have hfst_act : γ[G, U ⊗ X] ≫ fst U X = G ◁ fst U X ≫ γ[G, U] := by
    rw [hact, lift_fst]
  have hsmul_fst : ∀ {W : Over S} (m : W ⟶ G) (x : W ⟶ U ⊗ X),
      (m • x) ≫ fst U X = m • (x ≫ fst U X) := by
    intro W m x
    rw [Hom.smul_def, Hom.smul_def, Category.assoc, hfst_act, ← Category.assoc,
      lift_whiskerLeft]
  have hsmul_cover : ∀ {W : Over S} (m : W ⟶ G) (x : W ⟶ U ⊗ X),
      (m • x) ≫ cover = x ≫ cover := by
    intro W m x
    rw [Hom.smul_def, Category.assoc, hactOver, ← Category.assoc, lift_snd]
  have H : ∀ (W : Over S) (e e' : W ⟶ U ⊗ X), e ≫ cover = e' ≫ cover →
      ∃! g : W ⟶ G, lift g e ≫ γ[G, U ⊗ X] = e' := by
    intro W e e' he
    have hfst : (e ≫ fst U X) ≫ π = (e' ≫ fst U X) ≫ π := by
      calc (e ≫ fst U X) ≫ π
          = e ≫ (fst U X ≫ π) := Category.assoc _ _ _
        _ = e ≫ (cover ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)) := by
              rw [hpb.w]
        _ = (e ≫ cover) ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) :=
              (Category.assoc _ _ _).symm
        _ = (e' ≫ cover) ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) := by
              rw [he]
        _ = e' ≫ (cover ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)) :=
              Category.assoc _ _ _
        _ = e' ≫ (fst U X ≫ π) := by rw [hpb.w]
        _ = (e' ≫ fst U X) ≫ π := (Category.assoc _ _ _).symm
    obtain ⟨g, hg, hguniq⟩ :=
      IsFppfGTorsor.existsUnique_smul_eq (G := G) (T := B) (E := U) π
        (e ≫ fst U X) (e' ≫ fst U X) hfst
    have hgex : g • e = e' := by
      apply hpb.hom_ext
      · rw [hsmul_cover g e, he]
      · rw [hsmul_fst g e, hg]
    refine ⟨g, ?_, fun m hm => ?_⟩
    · simpa [Hom.smul_def] using hgex
    · apply hguniq
      have hm' : m • e = e' := by simpa [Hom.smul_def] using hm
      rw [← hsmul_fst m e, hm']
  refine ⟨hactOver, hFlatCover, hSurjCover, hLfpCover, ?_⟩
  exact isIso_fppfTorsorMap_of_existsUnique cover hactOver H

end HodgeAtoms.Stack
