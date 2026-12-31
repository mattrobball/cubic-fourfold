module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_retract

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_pasting
public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The ordered absolute theory carries the pulled-back virtual class.
Its retract is taken in the single pullback from the ambient stack. -/
theorem bigJFixed_ordered_absolute
    {K : Type} [Field K] {S : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack S) (schemeStack (Spec (CommRingCat.of K))))
    {X : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, u⟩ b)
    (p : StackOver.Hom X ⟨schemeStack S, u⟩)
    (P₀ : RelativeDmCotangentPresentation (X := X.X) (S := schemeStack S) p.left)
    {Y : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y ⟨schemeStack S, u⟩) (l : StackOver.Hom X Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (e : (l.left ≫ z.left : X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S) : StackInGroupoids.Hom (schemeStack S) (schemeStack S)))
    {M : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    {f : StackInGroupoids.Hom M (schemeStack S)} (i : StackInGroupoids.Hom Y.X M)
    (a : (i ≫ f : Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      z.left ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (t : ((l.left ≫ i) ≫ f : X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      p.left ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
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
        ((W.split 1).i ≫ φ) h₀ h₁) r₁ r₀)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0) :
    let F := dmStackDerivedPullback (l.left.vcomp i) hM hX.1
    let γ := (dmDerivedPullbackCompIso i l.left hM hY.1 hX.1).app L
    ∃ (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
      (HE : BehrendFantechiConeWitness hX hB p E r₁ r₀)
      (R : Retract (DerivedCategory.Q.obj E.resolution) (F.obj L)),
      let n := (RelativeDmCotangentDescent hM hX.1 hB.1 hB.1 f p.left (l.left.vcomp i)
        (𝟙 (schemeStack S).toSchPseudofunctor) t B E.presentation).val
      E.presentation = P₀ ∧
      behrendFantechiVirtualClass hX hB p E HE =
        rationalChowReindex (X := X.X) (show b + (r₀ : ℤ) - r₁ + ((0 : ℕ) : ℤ) = b + r₀ - r₁ by omega)
          (rationalChowFlatPullback hX hY l flat 0 pure _ (behrendFantechiVirtualClass hY hB z _ HG)) ∧
      R.r ≫ R.i = γ.hom ≫ (dmStackDerivedPullback l.left hY.1 hX.1).map (proj 1) ≫ γ.inv ∧
      E.morphism = R.i ≫ F.map ψ ≫ n ∧
      R.r ≫ R.i ≫ F.map ψ ≫ n = F.map ψ ≫ n := by
  intro F γ
  let G := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hY.1 hB.1 A _ D₀
    ((W.split 1).i ≫ φ) h₀ h₁
  obtain ⟨E, rfl, hc, _, ⟨HE⟩⟩ := bigJFixed_ordered_theory z p l I v hv hs rep split e hY hX hB G HG P₀
  obtain ⟨P, hp, hm⟩ := bigJFixed_ordered_retract l.left e W D₀ A φ E h₀ h₁ hc
  let R := P.trans γ.symm.retract
  let U := dmStackDerivedPullback l.left hY.1 hX.1
  let ν := (RelativeDmCotangentDescent hY.1 hX.1 hB.1 hB.1 z.left p.left l.left
    (𝟙 (schemeStack S).toSchPseudofunctor) e A E.presentation).val
  let n := (RelativeDmCotangentDescent hM hX.1 hB.1 hB.1 f p.left (l.left.vcomp i)
      (𝟙 (schemeStack S).toSchPseudofunctor) t B E.presentation).val
  have hn : F.map ψ ≫ n = γ.hom ≫ U.map φ ≫ ν := by
    rw [hφ]
    exact bigJFixed_absolute_pasting hM hY.1 hX.1 hB.1 i l.left a e t B A E.presentation ψ
  have hr : R.r ≫ R.i = γ.hom ≫ U.map (proj 1) ≫ γ.inv := by
    change (γ.hom ≫ P.r) ≫ P.i ≫ γ.inv = _
    rw [Category.assoc, ← Category.assoc P.r, hp]
  refine ⟨E, HE, R, ?_⟩
  change E.presentation = E.presentation ∧ _
  refine ⟨rfl, ?_, hr, ?_, ?_⟩
  · have lift := (bigJFixed_flags_lift z p l I v hv hs rep split e).2
    exact (behrendFantechiVirtualClass_etaleLift (s := 0) hY hX hB hB z p l
      (𝟙 (StackOver.toOver ⟨schemeStack S, u⟩)) e lift identity_isRepresentableWith_flat flat pure
      (by omega) G E hc HG HE).symm
  · rw [hn]
    change E.morphism = (P.i ≫ γ.inv) ≫ γ.hom ≫ U.map φ ≫ ν
    rw [Category.assoc, γ.inv_hom_id_assoc]
    exact hm
  · rw [← Category.assoc, hr, hn, Category.assoc, Category.assoc, γ.inv_hom_id_assoc,
      ← Category.assoc (U.map _), ← U.map_comp, hfix]

end HodgeAtoms.Stack
