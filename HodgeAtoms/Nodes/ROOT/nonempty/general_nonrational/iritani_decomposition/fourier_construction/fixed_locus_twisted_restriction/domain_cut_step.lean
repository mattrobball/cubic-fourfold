module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_smoothing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_cut_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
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

/-- One cut of the domain term, for the cotangent data of a one-node
gluing on a Deligne-Mumford test stack. The glued domain term maps to the
domain term of the cut family with cone the smoothing module in degree
minus one. The loop of a section acts on the glued term by its relative
cotangent comparison, and on the smoothing module by the monomial of the
product of the two branch scalars. Given a splitting of the cut term and an
equivariant chain for its first factor, the glued term gets an equivariant
chain one step longer, with start arrow its transitivity arrow. -/
theorem bigJFixed_domain_cut_step {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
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
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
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
    {I : Type*} [DecidableEq I] (ch : I → TauCeti.SplitTorus.characterGroup (Fin 1))
    (hch : Function.Injective ch) (κ ι : I)
    (hs : ∀ (R : CommRingCat.{0}) (t : St[schemeStack (Spec R)] ⟶ St[Q.X]),
      let T := Spec R
      let β := whiskerLeftIso t η.symm
      let d := t.vcomp p
      let ω := (CoGrothendieck.ι D.toSchPseudofunctor T).map
        ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩)
      let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩)
      let z := ((t.vcomp (Q.toBase.vcomp (schemeStackMap pt.left))).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
      ∃ r₁ r₂ : Γ(T, ⊤),
        (∀ s : L₀.carrier.val.obj (op (cm(a₁ ≫ m₁.b).obj Z)),
          L₀.carrier.val.map (cm(a₁ ≫ m₁.b).map ω).op s = gammaSmul' L₀ r₁ s) ∧
        (∀ s : M₀.carrier.val.obj (op (cm(a₂ ≫ m₂.b).obj Z)),
          M₀.carrier.val.map (cm(a₂ ≫ m₂.b).map ω).op s = gammaSmul' M₀ r₂ s) ∧
        r₁ * r₂ = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial Ground (ch κ)))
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
    {Lm : DifferentialStackModules Q.X}
    (eW : W.pullback ≅ ((DerivedCategory.singleFunctor _ 0).obj Lm)⟦(1 : ℤ)⟧)
    (r : Ut.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧)
    (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧)
    (hr : Ut.transitivity ≫ r =
      relativeDmCotangentChangeBaseMap γ _ W.chartComparison hQ hD hB ≫ V.transitivity)
    (hT : Triangle.mk (W.first ≫ Ut.transitivity) r δ ∈ distTriang D[Q.X])
    {P₁ P₂ G₁ Y₁ : D[Q.X]} (hP₂ : P₂.IsGE (-1))
    (j : P₁ ⊞ P₂ ≅ V.pullback⟦(1 : ℤ)⟧) {t₁ : G₁ ⟶ P₁} {c₁ : G₁ ⟶ R.cotangentObject hQ hD}
    (h₁ : t₁ ≫ biprod.inl ≫ j.hom = c₁ ≫ V.transitivity)
    {l₁ : G₁ ⟶ G₁}
    (hl₁ : l₁ ≫ c₁ = c₁ ≫
      bigJFixed_loop_map hQ hD hD (𝟙 _) ((λ_ p) ≪≫ η ≪≫ (ρ_ p).symm) R R)
    {Ls : List D[Q.X]} {d₁ : P₁ ⟶ Y₁} {𝒯 : ∀ X : D[Q.X], (X ⟶ Y₁) → (X ⟶ X) → Prop}
    (ih : BigJFixedDomainChain (fun X : D[Q.X] => X.IsGE (-1))
      (fun X => derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap pt.left)) (ch ι)) X) t₁ l₁ Ls d₁ 𝒯) :
    BigJFixedDomainChain (fun X : D[Q.X] => X.IsGE (-1))
      (fun X => derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap pt.left)) (ch ι)) X)
      Ut.transitivity
      (bigJFixed_loop_map hQ hB hB (𝟙 _)
        ((λ_ (p ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ _).symm) G G)
      (((DerivedCategory.singleFunctor _ 0).obj (if ι = κ then Lm else 0))⟦(1 : ℤ)⟧ :: Ls)
      (r ≫ j.inv ≫ biprod.map d₁ (𝟙 P₂))
      (fun X τ l' => (∃ τ₁ : X ⟶ Y₁, 𝒯 X τ₁ l' ∧ τ = τ₁ ≫ biprod.inl) ∨
        ∃ (τ₂ : X ⟶ P₂) (c₂ : X ⟶ R.cotangentObject hQ hD), τ = τ₂ ≫ biprod.inr ∧
          τ₂ ≫ biprod.inr ≫ j.hom = c₂ ≫ V.transitivity ∧
          l' ≫ c₂ = c₂ ≫
            bigJFixed_loop_map hQ hD hD (𝟙 _) ((λ_ p) ≪≫ η ≪≫ (ρ_ p).symm) R R) := by
  have hw := (bigJFixed_loop_smoothing N H gl A hn z c hL hM hy hg hQ hB η G hD R W E
    (Q.toBase.vcomp (schemeStackMap pt.left)) (ch κ) hs x).symm
  have hBamp := bigJFixed_domain_amplitude hQ hB hSc (p ≫ γ) sB G F Ut hsB
  have hDge := bigJFixed_amplitude_isGE hQ (bigJFixed_domain_amplitude hQ hD hSc p sD R F' V hsD)
  have T := W.distinguished
  rw [W.boundary_eq] at T
  have hl : bigJFixed_loop_map hQ hB hB (𝟙 _)
        ((λ_ (p ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ _).symm) G G ≫
      relativeDmCotangentChangeBaseMap γ _ W.chartComparison hQ hD hB =
      relativeDmCotangentChangeBaseMap γ _ W.chartComparison hQ hD hB ≫
        bigJFixed_loop_map hQ hD hD (𝟙 _) ((λ_ p) ≪≫ η ≪≫ (ρ_ p).symm) R R := by
    rw [bigJFixed_loop_map_eq, bigJFixed_loop_map_eq]
    exact bigJFixed_loop_change hQ hB hD p γ η G R W.chartComparison
  have hc' : Function.Injective (fun i => (ch i : Fin 1 → ℤ)) := fun a b hab =>
    hch (Finsupp.ext (congrFun hab))
  obtain ⟨P, -, hP⟩ := bigJFixed_smoothing_point hQ pt hpt (fun i => (ch i : Fin 1 → ℤ)) hc' eW κ ι
  exact bigJFixed_domainChain_cut hQ _ eW hT hBamp _ hw P hP hDge hP₂ T hr hl j h₁ hl₁ ih

end HodgeAtoms.Stack
