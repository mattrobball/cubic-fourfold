module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_composites
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ratio
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The action obtained from two smooth comparisons is simultaneously
compatible with all arrows of the test triangle and the pulled ambient middle. -/
theorem bigJFixed_loop_endpoint {M Q D : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack (schemeStack S)) (hD : IsAlgebraicStack D)
    (q : St Q ⟶ St D) (γ : St D ⟶ St (schemeStack S)) (η : q ≅ q)
    {G J' : RelativeDmCotangentPresentation (q ≫ γ)} {R F : RelativeDmCotangentPresentation q}
    (U : StackCotangentTransitivityForComposite q γ hQ hD hS R G)
    (V : StackCotangentTransitivityForComposite q γ hQ hD hS F J')
    {g : St M ⟶ St (schemeStack S)} {a : St M ⟶ St M} {τ : St Q ⟶ St M}
    (b : τ ≫ a ≅ τ) (c : a ≫ g ≅ g ≫ 𝟙 _)
    (A A' : RelativeDmCotangentPresentation g)
    {T T' : DerivedCategory (DifferentialStackModules M)}
    (f : T ⟶ A.cotangentObject hM hS) (f' : T' ⟶ A'.cotangentObject hM hS)
    {m : T⟦(1 : ℤ)⟧ ⟶ (A.cotangentObject hM hS)⟦(1 : ℤ)⟧}
    (hm : m = -f⟦(1 : ℤ)⟧')
    (r₀ : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM).obj T ≅ T')
    (r₁ : (dmStackDerivedPullback a hM hM).obj T ≅ T')
    (s : (dmStackDerivedPullback τ hM hQ).obj T' ≅ U.pullback)
    (z₀ z₁ : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St Q)) hQ hQ).obj U.pullback ≅ V.pullback)
    (h₀ : r₀.hom ≫ f' = (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM).map f ≫
      (RelativeDmCotangentDescent hM hM hS hS g g (𝟙 _) (𝟙 _) ((λ_ g) ≪≫ (ρ_ g).symm) A A').val)
    (h₁ : r₁.hom ≫ f' = (dmStackDerivedPullback a hM hM).map f ≫
      (RelativeDmCotangentDescent hM hM hS hS g g a (𝟙 _) c A A').val) :
    let J := 𝟙 (St Q)
    let H := dmStackDerivedPullback τ hM hQ
    let I := dmStackDerivedPullback J hQ hQ
    let α := whiskerLeftIso J b ≪≫ (λ_ τ)
    let β := whiskerLeftIso J (ρ_ τ) ≪≫ (λ_ τ)
    let u := (dmDerivedPullbackCompIso a τ hM hM hQ).hom.app T ≫ H.map r₁.hom ≫ s.hom
    let v := (dmDerivedPullbackCompIso (𝟙 (St M)) τ hM hM hQ).hom.app T ≫ H.map r₀.hom ≫ s.hom
    (dmEtaleDerivedTwoMorphism hM hQ β).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ 𝟙 _) J hM hQ hQ).hom.app T ≫ I.map v ≫ z₀.hom =
    (dmEtaleDerivedTwoMorphism hM hQ α).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ a) J hM hQ hQ).hom.app T ≫ I.map u ≫ z₁.hom →
    let K := A.cotangentObject hM hS
    let L := dmEtaleDerivedTriangleComparison a τ τ b hM hM hQ
    let d := L.inv.app K ≫ H.map (RelativeDmCotangentDescent hM hM hS hS g g a (𝟙 _) c A A).val
    let b₀ := (dmEtaleDerivedTriangleComparison (Pseudofunctor.StrongTrans.id (St M)) τ τ
      (ρ_ τ) hM hM hQ).symm.app T ≪≫ H.mapIso r₀
    let s' := s ≪≫ (dmDerivedPullbackIdentityIso Q hQ).symm.app U.pullback
    let i := dmDerivedPullbackIdentityIso Q hQ
    let e := (λ_ q) ≪≫ (ρ_ q).symm
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let D₀ := (RelativeDmCotangentDescent hQ hQ hD hD q q (𝟙 _) (𝟙 _) e R F).val
    let D₁ := (RelativeDmCotangentDescent hQ hQ hD hD q q (𝟙 _) (𝟙 _) t R F).val
    let v₀ := i.inv.app (F.cotangentObject hQ hD) ≫
      (RelativeDmCotangentDescent hQ hQ hD hD q q (𝟙 _) (𝟙 _) t F F).val
    let g₀ := relativeDmCotangentChangeBaseMap γ _ V.chartComparison hQ hD hS
    ∀ [H.CommShift ℤ] [H.Additive] [I.CommShift ℤ],
      I.map U.transitivity ≫ (I.commShiftIso 1).hom.app U.pullback ≫ z₀.hom⟦(1 : ℤ)⟧' =
        D₀ ≫ V.transitivity →
      I.map U.transitivity ≫ (I.commShiftIso 1).hom.app U.pullback ≫ z₁.hom⟦(1 : ℤ)⟧' =
        D₁ ≫ V.transitivity →
      z₀.hom ≫ V.first = z₁.hom ≫ V.first →
      let y := (z₀.symm ≪≫ z₁).hom
      𝟙 _ ≫ g₀ = g₀ ≫ v₀ ∧ v₀ ≫ V.transitivity = V.transitivity ≫ y⟦(1 : ℤ)⟧' ∧
        y⟦(1 : ℤ)⟧' ≫ V.middle = V.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      let E := b₀ ≪≫ s' ≪≫ z₀
      let j := (H.commShiftIso 1).app T ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso E
      let n := j.inv ≫ H.map m ≫ (H.commShiftIso 1).hom.app K
      y⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n := by
  intro J H I α β u v hp K L d b₀ s' i e t D₀ D₁ v₀ g₀ sh ad si ht₀ ht₁ hf y
  obtain ⟨ha,hb,hc⟩ := bigJFixed_loop_ratio hQ hS hD q γ η U V z₀ z₁ ht₀ ht₁ hf
  have h := bigJFixed_ambient_composites hM hQ hS b c A A' f f' r₀ r₁ s z₀ z₁ h₀ h₁ hp
  exact ⟨ha,hb,hc,(bigJFixed_loop_ambient H hm (H.map f') d
    (H.mapIso (dmCotangentIdentitySquareIso hM hS g A A')) b₀ (L.symm.app T ≪≫ H.mapIso r₁) s' z₀ z₁ h.1 h.2.1 h.2.2).2⟩

end HodgeAtoms.Stack
