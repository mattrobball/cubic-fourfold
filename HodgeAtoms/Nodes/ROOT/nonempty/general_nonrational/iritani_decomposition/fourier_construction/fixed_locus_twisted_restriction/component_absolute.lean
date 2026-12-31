module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_retract

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_pasting
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_theory
public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On the fixed component itself, prescribe the absolute presentation
without introducing an identity pullback in the splitting. -/
theorem bigJFixed_component_absolute
    {K : Type} [Field K] {S : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack S) (schemeStack (Spec (CommRingCat.of K))))
    {b : ℤ} {r₁ r₀ : ℕ}
    {Y : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, u⟩ b)
    (z : StackOver.Hom Y ⟨schemeStack S, u⟩)
    (P₀ : RelativeDmCotangentPresentation (X := Y.X) (S := schemeStack S) z.left)
    {M : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    {f : StackInGroupoids.Hom M (schemeStack S)} (i : StackInGroupoids.Hom Y.X M)
    (a : (i ≫ f : Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      z.left ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation f) {L : D[M]} (ψ : L ⟶ B.cotangentObject hM hB.1)
    {r : ℕ} {proj : TauCeti.SplitTorus.characterGroup (Fin r) →
      ((dmStackDerivedPullback i hM hY.1).obj L ⟶ (dmStackDerivedPullback i hM hY.1).obj L)}
    (W : SplitTorusWeightProjectorSplitting r hY.1 ((dmStackDerivedPullback i hM hY.1).obj L) proj)
    (D₀ : GlobalTwoTermPresentation Y.X hY.1 (W.summand 1))
    (A : RelativeDmCotangentPresentation (X := Y.X) (S := schemeStack S) z.left)
    (φ : (dmStackDerivedPullback i hM hY.1).obj L ⟶ A.cotangentObject hY.1 hB.1)
    (hφ : φ = (dmStackDerivedPullback i hM hY.1).map ψ ≫
      (RelativeDmCotangentDescent hM hY.1 hB.1 hB.1 f z.left i
        (𝟙 (schemeStack S).toSchPseudofunctor) a B A).val)
    (hfix : proj 1 ≫ φ = φ)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map ((W.split 1).i ≫ φ)))
    (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map ((W.split 1).i ≫ φ)))
    (HG : BehrendFantechiConeWitness hY hB z
      (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hY.1 hB.1 A _ D₀
        ((W.split 1).i ≫ φ) h₀ h₁) r₁ r₀) :
    let F := dmStackDerivedPullback i hM hY.1
    ∃ (E : RelativePerfectObstructionTheory (X := Y.X) (Y := schemeStack S) z.left hY.1 hB.1)
      (HE : BehrendFantechiConeWitness hY hB z E r₁ r₀)
      (R : Retract (DerivedCategory.Q.obj E.resolution) (F.obj L)),
      let n := (RelativeDmCotangentDescent hM hY.1 hB.1 hB.1 f z.left i
        (𝟙 (schemeStack S).toSchPseudofunctor) a B E.presentation).val
      E.presentation = P₀ ∧
      behrendFantechiVirtualClass hY hB z E HE = behrendFantechiVirtualClass hY hB z _ HG ∧
      R.r ≫ R.i = proj 1 ∧
      E.morphism = R.i ≫ F.map ψ ≫ n ∧
      R.r ≫ R.i ≫ F.map ψ ≫ n = F.map ψ ≫ n := by
  intro F
  let G := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hY.1 hB.1 A _ D₀
    ((W.split 1).i ≫ φ) h₀ h₁
  obtain ⟨E,HE,α,hp,hv,ha⟩ := bigJFixed_component_theory z hY hB G HG P₀
  let n := (RelativeDmCotangentDescent hM hY.1 hB.1 hB.1 f z.left i
    (𝟙 (schemeStack S).toSchPseudofunctor) a B E.presentation).val
  let d := dmCotangentIdentitySquareIso hY.1 hB.1 z.left A E.presentation
  have hn : F.map ψ ≫ n = φ ≫ d.hom := by
    rw [hφ, Category.assoc]
    exact congrArg (fun w => F.map ψ ≫ w)
      (relativeDmCotangentDescent_comp_identitySquareIso hM hY.1 hB.1 hB.1 f z.left i
        (𝟙 (schemeStack S).toSchPseudofunctor) a B A E.presentation).symm
  have hex : ∃ β : (DerivedCategory.Q.obj E.resolution : D[Y.X]) ≅ W.summand 1,
      E.morphism = β.hom ≫ (W.split 1).i ≫ φ ≫ d.hom := by
    refine relativeObstructionTheoryOfTwoTermMorphism_induction hY.1 hB.1 A D₀ ((W.split 1).i ≫ φ)
      (fun C N m => ∀ γ : N ≅ (DerivedCategory.Q.obj E.resolution : D[Y.X]),
        γ.hom ≫ E.morphism = m ≫ (dmCotangentIdentitySquareIso hY.1 hB.1 z.left C E.presentation).hom →
        ∃ β : (DerivedCategory.Q.obj E.resolution : D[Y.X]) ≅ W.summand 1,
          E.morphism = β.hom ≫ (W.split 1).i ≫ φ ≫ d.hom) ?_ α ha
    intro N q γ hg
    refine ⟨γ.symm ≪≫ q, ?_⟩
    rw [← γ.inv_hom_id_assoc E.morphism, hg, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, d]
  obtain ⟨β,hβ⟩ := hex
  let R := β.retract.trans (W.split 1)
  have hr : R.r ≫ R.i = proj 1 := by
    change ((W.split 1).r ≫ β.inv) ≫ β.hom ≫ (W.split 1).i = _
    rw [Category.assoc, β.inv_hom_id_assoc, W.split_r_i]
  refine ⟨E,HE,R,hp,hv,hr,?_,?_⟩
  · change E.morphism = (β.hom ≫ (W.split 1).i) ≫ F.map ψ ≫ n
    rw [Category.assoc, hn, hβ]
  · change R.r ≫ R.i ≫ F.map ψ ≫ n = F.map ψ ≫ n
    rw [← Category.assoc, hr, hn, ← Category.assoc, hfix]

end HodgeAtoms.Stack
