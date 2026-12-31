module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_absolute
public import HodgeAtoms.Nodes.Concepts.fixed_full_obstruction_weight_zero_morphism_public.fixedFullObstructionWeightZeroMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_pasting
public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option cleanup.letToHave false

/-- A compatible restriction of the fixed theory realizes the pulled
weight-zero projector and the single composite cotangent comparison. -/
theorem bigJFixed_open_retract
    {K : Type} [Field K] {S : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack S) (schemeStack (Spec (CommRingCat.of K))))
    {X : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, u⟩ b)
    (p : StackOver.Hom X ⟨schemeStack S, u⟩)
    {Y : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y ⟨schemeStack S, u⟩) (l : StackOver.Hom X Y)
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
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) :
    let w := fixedFullObstructionWeightZeroMorphism (hX := hM) (hF := hY.1)
      (hS := hB.1) (hB := hB.1) i (𝟙 (schemeStack S).toSchPseudofunctor) a B A ψ W
    ∀ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map w))
      (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map w)),
    (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hY.1 hB.1 A _ D₀ w h₀ h₁).IsBaseChangeCompatible
      E l.left (𝟙 (schemeStack S).toSchPseudofunctor) e →
    let F := dmStackDerivedPullback (l.left.vcomp i) hM hX.1
    let γ := (dmDerivedPullbackCompIso i l.left hM hY.1 hX.1).app L
    ∃ R : Retract (DerivedCategory.Q.obj E.resolution) (F.obj L),
      let n := (RelativeDmCotangentDescent hM hX.1 hB.1 hB.1 f p.left (l.left.vcomp i)
        (𝟙 (schemeStack S).toSchPseudofunctor) t B E.presentation).val
      R.r ≫ R.i = γ.hom ≫ (dmStackDerivedPullback l.left hY.1 hX.1).map (proj 1) ≫ γ.inv ∧
      E.morphism = R.i ≫ F.map ψ ≫ n := by
  intro w h₀ h₁ hc F γ
  let φ := (dmStackDerivedPullback i hM hY.1).map ψ ≫
      (RelativeDmCotangentDescent hM hY.1 hB.1 hB.1 f z.left i
        (𝟙 (schemeStack S).toSchPseudofunctor) a B A).val
  obtain ⟨P, hp, hm⟩ := bigJFixed_ordered_retract l.left e W D₀ A φ E h₀ h₁ hc
  let R := P.trans γ.symm.retract
  let U := dmStackDerivedPullback l.left hY.1 hX.1
  let ν := (RelativeDmCotangentDescent hY.1 hX.1 hB.1 hB.1 z.left p.left l.left
    (𝟙 (schemeStack S).toSchPseudofunctor) e A E.presentation).val
  let n := (RelativeDmCotangentDescent hM hX.1 hB.1 hB.1 f p.left (l.left.vcomp i)
      (𝟙 (schemeStack S).toSchPseudofunctor) t B E.presentation).val
  have hn : F.map ψ ≫ n = γ.hom ≫ U.map φ ≫ ν := by
    exact bigJFixed_absolute_pasting hM hY.1 hX.1 hB.1 i l.left a e t B A E.presentation ψ
  have hr : R.r ≫ R.i = γ.hom ≫ U.map (proj 1) ≫ γ.inv := by
    change (γ.hom ≫ P.r) ≫ P.i ≫ γ.inv = _
    erw [Category.assoc, ← Category.assoc P.r, hp]
    rfl
  refine ⟨R,hr,?_⟩
  erw [hn]
  change E.morphism = (P.i ≫ γ.inv) ≫ γ.hom ≫ U.map φ ≫ ν
  erw [Category.assoc, γ.inv_hom_id_assoc]
  exact hm

end HodgeAtoms.Stack
