module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_composites
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_endpoint
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Compute the two isomorphisms and their equations directly from
the five invertible arrows of the towers. -/
theorem bigJFixed_tower_calculation {M Q D : StackInGroupoids.{0}} {S : Scheme.{0}}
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
    (r₀ : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM).obj T ⟶ T')
    (r₁ : (dmStackDerivedPullback a hM hM).obj T ⟶ T')
    (s : (dmStackDerivedPullback τ hM hQ).obj T' ⟶ U.pullback)
    (z₀ z₁ : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St Q)) hQ hQ).obj U.pullback ⟶ V.pullback)
    (ir : IsIso r₀) (ir' : IsIso r₁) (is' : IsIso s) (iz : IsIso z₀) (iz' : IsIso z₁)
    (h₀ : r₀ ≫ f' = (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM).map f ≫
      (RelativeDmCotangentDescent hM hM hS hS g g (𝟙 _) (𝟙 _) ((λ_ g) ≪≫ (ρ_ g).symm) A A').val)
    (h₁ : r₁ ≫ f' = (dmStackDerivedPullback a hM hM).map f ≫
      (RelativeDmCotangentDescent hM hM hS hS g g a (𝟙 _) c A A').val) :
    let J := 𝟙 (St Q)
    let H := dmStackDerivedPullback τ hM hQ
    let I := dmStackDerivedPullback J hQ hQ
    let α := whiskerLeftIso J b ≪≫ (λ_ τ)
    let β := whiskerLeftIso J (ρ_ τ) ≪≫ (λ_ τ)
    let u := (dmDerivedPullbackCompIso a τ hM hM hQ).hom.app T ≫ H.map r₁ ≫ s
    let v := (dmDerivedPullbackCompIso (𝟙 (St M)) τ hM hM hQ).hom.app T ≫ H.map r₀ ≫ s
    (dmEtaleDerivedTwoMorphism hM hQ β).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ 𝟙 _) J hM hQ hQ).hom.app T ≫ I.map v ≫ z₀ =
    (dmEtaleDerivedTwoMorphism hM hQ α).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ a) J hM hQ hQ).hom.app T ≫ I.map u ≫ z₁ →
    let K := A.cotangentObject hM hS
    let L := dmEtaleDerivedTriangleComparison a τ τ b hM hM hQ
    let d := L.inv.app K ≫ H.map (RelativeDmCotangentDescent hM hM hS hS g g a (𝟙 _) c A A).val
    let i := dmDerivedPullbackIdentityIso Q hQ
    let e := (λ_ q) ≪≫ (ρ_ q).symm
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let D₀ := (RelativeDmCotangentDescent hQ hQ hD hD q q (𝟙 _) (𝟙 _) e R F).val
    let D₁ := (RelativeDmCotangentDescent hQ hQ hD hD q q (𝟙 _) (𝟙 _) t R F).val
    let v₀ := i.inv.app (F.cotangentObject hQ hD) ≫
      (RelativeDmCotangentDescent hQ hQ hD hD q q (𝟙 _) (𝟙 _) t F F).val
    let g₀ := relativeDmCotangentChangeBaseMap γ _ V.chartComparison hQ hD hS
    ∀ [H.CommShift ℤ] [H.Additive] [I.CommShift ℤ],
      I.map U.transitivity ≫ (I.commShiftIso 1).hom.app U.pullback ≫ z₀⟦(1 : ℤ)⟧' =
        D₀ ≫ V.transitivity →
      I.map U.transitivity ≫ (I.commShiftIso 1).hom.app U.pullback ≫ z₁⟦(1 : ℤ)⟧' =
        D₁ ≫ V.transitivity →
      z₀ ≫ V.first = z₁ ≫ V.first →
      ∃ (y : V.pullback ≅ V.pullback) (E : H.obj T ≅ V.pullback),
      (𝟙 _ ≫ g₀ = g₀ ≫ v₀ ∧ v₀ ≫ V.transitivity = V.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
        y.hom⟦(1 : ℤ)⟧' ≫ V.middle = V.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      let j := (H.commShiftIso 1).app T ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso E
      let n := j.inv ≫ H.map m ≫ (H.commShiftIso 1).hom.app K
      y.hom⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n) ∧
      (dmEtaleDerivedTriangleComparison (𝟙 (St M)) τ τ (ρ_ τ) hM hM hQ).inv.app T ≫
        H.map r₀ ≫ s ≫ i.inv.app U.pullback ≫ z₀ = E.hom := by
  intro J H I α β u v hp K L d i e t D₀ D₁ v₀ g₀ sh ad si ht₀ ht₁ hf
  let b₀ := (dmEtaleDerivedTriangleComparison (Pseudofunctor.StrongTrans.id (St M)) τ τ
      (ρ_ τ) hM hM hQ).symm.app T ≪≫ H.mapIso (asIso r₀)
  let s' := asIso s ≪≫ (dmDerivedPullbackIdentityIso Q hQ).symm.app U.pullback
  refine ⟨(asIso z₀).symm ≪≫ asIso z₁,b₀ ≪≫ s' ≪≫ asIso z₀,?_,?_⟩
  · exact bigJFixed_loop_endpoint hM hQ hS hD q γ η U V b c A A' f f' hm
      (asIso r₀) (asIso r₁) (asIso s) (asIso z₀) (asIso z₁) h₀ h₁ hp ht₀ ht₁ hf
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun m => b₀.hom ≫ m) (Category.assoc s (i.inv.app U.pullback) z₀).symm)

end HodgeAtoms.Stack
