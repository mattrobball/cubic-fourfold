module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_transition_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_binary

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
open scoped TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg
local notation "cm(" x ")" => CoGrothendieck.map x

attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.Bicategory CategoryTheory.Pretriangulated


open scoped MonoidalCategory
attribute [local irreducible] stackFiniteLocallyFree_toEtale

/-- A trivial left marking and a right marking of weight κ give
the simultaneous transition with their prescribed tensor at κ. -/
theorem bigJFixed_survivor_transition {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (gl : N.IsGluingOf (m := m) (m₁ := m₁) (m₂ := m₂) H)
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    (A : GWSmoothingAmbient π₀)
    {Q : StackOver Ground} {p : St[Q.X] ⟶ St[D]} {X : StackInGroupoids.{0}}
    {n : St[X] ⟶ St[A.nodes.X]} {p₀ : St[X] ⟶ St[D]}
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (z : St[Q.X] ⟶ St[X]) (c : z ≫ p₀ ≅ p)
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    {y : h ≫ q ≅ A.family.left ≫ g}
    (hy : IsTwoCartesianWithCell (F := C) (X := B) (F' := A.total.X)
      (X' := A.base.X) q g h A.family.left y)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) g)
    (hQ : IsDeligneMumford Q.X) (hB : IsAlgebraicStack B)
    (η : p ≅ p)
    (G : RelativeDmCotangentPresentation (p ≫ γ))
    (hD : IsAlgebraicStack D) (R : RelativeDmCotangentPresentation p)
    (W : StackCotangentTransitivityForComposite p γ hQ hD hB R G)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left))
    (pt : Over.mk (𝟙 Ground) ⟶ (splitTorusOver Ground (ULift.{0} (Fin 1))).X)
    (hpt : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map pt.left.op) (splitTorusMonomial Ground v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    {x₁ : St[Q.X] ⟶ St[B₁]} {x₂ : St[Q.X] ⟶ St[B₂]}
    (e₁ : x₁ ≅ p ≫ a₁) (e₂ : x₂ ≅ p ≫ a₂)
    (η₁ : x₁ ≅ x₁) (η₂ : x₂ ≅ x₂)
    (he₁ : e₁ ≪≫ whiskerRightIso η a₁ = η₁ ≪≫ e₁)
    (he₂ : e₂ ≪≫ whiskerRightIso η a₂ = η₂ ≪≫ e₂)
    (A₁ A₂ : StackFiniteLocallyFreeModule Q.X) (κ : Fin 1 →₀ ℤ)
    (s₁' : BigJFixedSurvivor x₁ η₁ m₁.b i₁ A₁ (fun _ _ => 1))
    (s₂' : BigJFixedSurvivor x₂ η₂ m₂.b i₂ A₂ (fun R u =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap pt.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial Ground κ)))
    (x : p₀ ≫ ((N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)) ≅
      (n ≫ (A.inc.left : St[A.nodes.X] ⟶ St[A.total.X])) ≫ h)
    (hSc : IsAlgebraicStack (schemeStack Ground))
    (sB : StackInGroupoids.Hom B (schemeStack Ground))
    (sD : StackInGroupoids.Hom D (schemeStack Ground))
    (hsB : IsSmoothOver ⟨B, sB⟩) (hsD : IsSmoothOver ⟨D, sD⟩)
    (F : RelativeDmCotangentPresentation ((p ≫ γ) ≫ sB))
    (Ut : StackCotangentTransitivityForComposite (p ≫ γ) sB hQ hB hSc G F)
    (F' : RelativeDmCotangentPresentation (p ≫ sD))
    (V : StackCotangentTransitivityForComposite p sD hQ hD hSc R F')
    (w : W.pullback ≅ ((DerivedCategory.singleFunctor _ 0).obj
      ((dmModulePullback (z.vcomp n) A.nodesDM.1 hQ).obj
        ((DerivedCategory.homologyFunctor _ (-1)).obj
          (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack))))⟦(1 : ℤ)⟧)
    (r : Ut.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧)
    (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧)
    (hr : Ut.transitivity ≫ r =
      relativeDmCotangentChangeBaseMap γ _ W.chartComparison hQ hD hB ≫ V.transitivity)
    (hT : Triangle.mk (W.first ≫ Ut.transitivity) r δ ∈ distTriang D[Q.X]) :
    let V₀ := fun (M : StackFiniteLocallyFreeModule Q.X) =>
      (SheafOfModules.restrictScalars (structureSheafComparison Q.X).hom).obj
        (stackFiniteLocallyFree_toEtale M)
    bigJFixed_domain_transition (Q := Q.X) (I := Fin 1 →₀ ℤ)
      (fun ι X => derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap pt.left)) ι) X)
      (fun ι => ((DerivedCategory.singleFunctor _ 0).obj
        (if ι = κ then V₀ A₁ ⊗ V₀ A₂ else 0))⟦(1 : ℤ)⟧)
      Ut.transitivity (bigJFixed_loop_map hQ hB hB (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) _).symm) G G)
      V.transitivity (bigJFixed_loop_map hQ hD hD (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p) ≪≫ η ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm) R R)
      (relativeDmCotangentChangeBaseMap γ _ W.chartComparison hQ hD hB) r := by
  obtain ⟨_,_,L₀,hL,⟨eL⟩,hl⟩ := (BigJFixedSurvivor_iff ..).mp s₁'
  obtain ⟨_,_,M₀,hM,⟨eM⟩,hm⟩ := (BigJFixedSurvivor_iff ..).mp s₂'
  obtain ⟨o⟩ := bigJFixed_survivor_tensor (m := m) (m₁ := m₁) (m₂ := m₂)
    N H gl A n p₀ x hy E hQ z hL hM c e₁ e₂ eL eM
  have hs := bigJFixed_survivor_binary e₁ e₂ η η₁ η₂ he₁ he₂ m₁.b m₂.b L₀ M₀
    (S₀ := Ground) (Q.toBase.vcomp (schemeStackMap pt.left)) κ hl hm
  exact bigJFixed_domain_transition_cut (m := m) (m₁ := m₁) (m₂ := m₂) N H gl A hn z c
    hL hM hy hg hQ hB η G hD R W E pt hpt Multiplicative.ofAdd (fun _ _ h => h) κ hs
    x hSc sB sD hsB hsD F Ut F' V
    (w ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso o))
    r δ hr hT

end HodgeAtoms.Stack
