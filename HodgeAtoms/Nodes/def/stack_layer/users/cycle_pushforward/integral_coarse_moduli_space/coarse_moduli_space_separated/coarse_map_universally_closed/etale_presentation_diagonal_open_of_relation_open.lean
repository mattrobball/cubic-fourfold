module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.DescentFullyFaithful

/-!
# Diagonal of an étale presentation chart from an open relation
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The diagonal of an étale presentation chart is an open immersion when the
represented relation maps openly to the fibre square over the base: the diagonal
factors through the represented relation as a section of an étale projection
(a base change of the atlas), and a section of an étale morphism is an open
immersion, so the diagonal is a composite of two open immersions. -/
@[blueprint "etale_presentation_diagonal_open_of_relation_open"]
theorem etalePresentation_diagonalOpen_of_relationOpen
    {F : SchemePresheaf.{u}} (π : EtalePresentation F)
    {T : Scheme.{u}} (r : π.U ⟶ T)
    (ψ : π.isEtaleAtlas.relativelyRepresentable.pullback π.a ⟶ pullback r r)
    (hψ₁ : ψ ≫ pullback.fst r r =
      π.isEtaleAtlas.relativelyRepresentable.fst' π.a)
    (hψ₂ : ψ ≫ pullback.snd r r =
      π.isEtaleAtlas.relativelyRepresentable.snd π.a)
    (hψ : IsOpenImmersion ψ) :
    IsOpenImmersion (pullback.diagonal r) := by
  haveI : Etale (π.isEtaleAtlas.relativelyRepresentable.snd π.a) :=
    π.isEtaleAtlas.etale_snd π.a
  haveI := hψ
  set δ : π.U ⟶ π.isEtaleAtlas.relativelyRepresentable.pullback π.a :=
    π.isEtaleAtlas.relativelyRepresentable.lift' (𝟙 π.U) (𝟙 π.U) (by simp) with hδ
  have hδ₁ : δ ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a = 𝟙 π.U := by
    simp [hδ]
  have hδ₂ : δ ≫ π.isEtaleAtlas.relativelyRepresentable.snd π.a = 𝟙 π.U := by
    simp [hδ]
  have hδopen : IsOpenImmersion δ :=
    Stacks.AlgebraicGeometry.isOpenImmersion_of_section_of_etale
      (π.isEtaleAtlas.relativelyRepresentable.snd π.a) δ hδ₂
  haveI := hδopen
  have hdiag : δ ≫ ψ = pullback.diagonal r := by
    apply pullback.hom_ext
    · calc (δ ≫ ψ) ≫ pullback.fst r r
          = δ ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a := by
            rw [Category.assoc, hψ₁]
        _ = 𝟙 π.U := hδ₁
        _ = pullback.diagonal r ≫ pullback.fst r r := by
            simp [pullback.diagonal]
    · calc (δ ≫ ψ) ≫ pullback.snd r r
          = δ ≫ π.isEtaleAtlas.relativelyRepresentable.snd π.a := by
            rw [Category.assoc, hψ₂]
        _ = 𝟙 π.U := hδ₂
        _ = pullback.diagonal r ≫ pullback.snd r r := by
            simp [pullback.diagonal]
  rw [← hdiag]
  infer_instance

end HodgeAtoms.Stack
