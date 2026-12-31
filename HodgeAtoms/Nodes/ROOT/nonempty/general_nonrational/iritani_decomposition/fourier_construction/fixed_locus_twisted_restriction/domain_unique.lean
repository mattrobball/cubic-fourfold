module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_transitivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transitivity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_unique

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Two models of the shifted pullback in the cotangent transitivity triangle of one composite,
each with an operator compatible with the loop map of the same cell and trivial on the absolute
cotangent complex, have isomorphic complements of their unipotent spectral summands. -/
theorem bigJFixed_domain_unique
    {X B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {f : St X ⟶ St B} {b : St B ⟶ St (schemeStack S)}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack (schemeStack S)}
    (τ : 𝟙 _ ≫ f ≅ f ≫ 𝟙 _)
    {L F₀ : RelativeDmCotangentPresentation f} {F F' : RelativeDmCotangentPresentation (f ≫ b)}
    (T : StackCotangentTransitivityForComposite f b hX hB hS L F)
    (T' : StackCotangentTransitivityForComposite f b hX hB hS F₀ F')
    {G D₀ H : D[X]} (a : G ≅ L.cotangentObject hX hB) (j : D₀ ≅ T.pullback⟦(1 : ℤ)⟧)
    {t : G ⟶ D₀} {l : G ⟶ G} {p : H ⟶ G} {m : D₀ ⟶ H⟦(1 : ℤ)⟧}
    (htri : Triangle.mk p t m ∈ distTriang D[X])
    (ht : t ≫ j.hom = a.hom ≫ T.transitivity)
    (hl : l ≫ a.hom = a.hom ≫ bigJFixed_loop_map hX hB hB (𝟙 _) τ L L)
    {y : D₀ ⟶ D₀} (hy₁ : t ≫ y = l ≫ t) (hy₂ : y ≫ m = m)
    {v₀ : F₀.cotangentObject hX hB ⟶ F₀.cotangentObject hX hB}
    (hv₀ : v₀ = bigJFixed_loop_map hX hB hB (𝟙 _) τ F₀ F₀)
    {u : T'.pullback⟦(1 : ℤ)⟧ ⟶ T'.pullback⟦(1 : ℤ)⟧}
    (h₁ : 𝟙 _ ≫ relativeDmCotangentChangeBaseMap b _ T'.chartComparison hX hB hS =
      relativeDmCotangentChangeBaseMap b _ T'.chartComparison hX hB hS ≫ v₀)
    (h₂ : v₀ ≫ T'.transitivity = T'.transitivity ≫ u)
    (h₃ : u ≫ T'.middle = T'.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧')
    {c : D₀ ⟶ D₀} (hc : c = 𝟙 D₀)
    {c' : T'.pullback⟦(1 : ℤ)⟧ ⟶ T'.pullback⟦(1 : ℤ)⟧} (hc' : c' = 𝟙 _)
    {I₁ C₁ I₂ C₂ : D[X]} [HasBinaryBiproduct I₁ C₁] [HasBinaryBiproduct I₂ C₂]
    {P₁ : Retract I₁ D₀} (k₁ : I₁ ⊞ C₁ ≅ D₀)
    (hP₁ : bigJFixed_spectral_retract (((y - c) ≫ (y - c)) ≫ (y - c) ≫ (y - c)) P₁)
    (hi₁ : biprod.inl ≫ k₁.hom = P₁.i) (hr₁ : k₁.inv ≫ biprod.fst = P₁.r)
    {P₂ : Retract I₂ (T'.pullback⟦(1 : ℤ)⟧)} (k₂ : I₂ ⊞ C₂ ≅ T'.pullback⟦(1 : ℤ)⟧)
    (hP₂ : bigJFixed_spectral_retract (((u - c') ≫ (u - c')) ≫ (u - c') ≫ (u - c')) P₂)
    (hi₂ : biprod.inl ≫ k₂.hom = P₂.i) (hr₂ : k₂.inv ≫ biprod.fst = P₂.r) :
    Nonempty (C₁ ≅ C₂) := by
  subst hc hc' hv₀
  obtain ⟨i, hi⟩ := bigJFixed_transitivity_iso T T'
  have hK : bigJFixed_loop_map hX hB hB (𝟙 _) τ L L ≫
      (dmCotangentIdentitySquareIso hX hB f L F₀).hom =
      (dmCotangentIdentitySquareIso hX hB f L F₀).hom ≫
        bigJFixed_loop_map hX hB hB (𝟙 _) τ F₀ F₀ :=
    (bigJFixed_loop_target_change hX hB hB (𝟙 _) τ L L F₀).trans
      (bigJFixed_loop_source_change hX hB hB (𝟙 _) τ L F₀ F₀).symm
  have hθ : t ≫ (j ≪≫ i).hom =
      (a ≪≫ dmCotangentIdentitySquareIso hX hB f L F₀).hom ≫ T'.transitivity :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ i.hom) ht).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun x => a.hom ≫ x) hi).trans
        (Category.assoc _ _ _).symm)))
  have hl' : l ≫ (a ≪≫ dmCotangentIdentitySquareIso hX hB f L F₀).hom =
      (a ≪≫ dmCotangentIdentitySquareIso hX hB f L F₀).hom ≫
        bigJFixed_loop_map hX hB hB (𝟙 _) τ F₀ F₀ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun x => x ≫ (dmCotangentIdentitySquareIso hX hB f L F₀).hom) hl).trans
        ((Category.assoc _ _ _).trans ((congrArg (fun x => a.hom ≫ x) hK).trans
          (Category.assoc _ _ _).symm)))
  exact bigJFixed_moving_unique htri (bigJFixed_transitivity_distinguished T')
    (a ≪≫ dmCotangentIdentitySquareIso hX hB f L F₀) (j ≪≫ i) hθ hl' hy₁ hy₂ h₁ h₂ h₃
    k₁ hP₁ hi₁ hr₁ k₂ hP₂ hi₂ hr₂

end HodgeAtoms.Stack
