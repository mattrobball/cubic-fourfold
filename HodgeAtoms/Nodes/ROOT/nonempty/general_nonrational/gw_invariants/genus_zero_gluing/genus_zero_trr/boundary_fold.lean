module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.match_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.match_two

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DirectSum Classical Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
open Stack
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
set_option backward.isDefEq.respectTransparency false

/-- After applying all external cotangent classes, the labelled boundary
contribution is still a matched product, now of the capped virtual classes. -/
@[blueprint "HodgeAtoms.trrBoundary_fold"]
theorem trrBoundary_fold (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s : ℕ} (I : Finset (Fin s)) (k l m : ℕ) (p : Fin s → ℕ)
    {W T P : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (hP : IsSeparatedDMFiniteType P) (ι : StackOver.Hom W T) (test : StackOver.Hom P T)
    (N : ℕ) (reg : IsStackRegularClosedImmersionOfCodimension N ι.left) :
  let X := stableMapDMRealization Y (I.card + 2) δ
  let X' := stableMapDMRealization Y (Iᶜ.card + 3) (β - δ)
  let M := stableMapDMRealization Y (s + 3) β
  let i := descendantCycleDim Y (I.card + 2) (fun _ => 0) δ
  let j := descendantCycleDim Y (Iᶜ.card + 3) (fun _ => 0) (β - δ)
  let line (n : ℕ) (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
      (h : IsDeligneMumford (stableMapDMRealization Y n γ).X) (t : Fin n) :=
    stableMapPsiPowerCotangentModule Y n γ h (chosenStableMapMarkedCotangentPresentation Y n γ h) t
  let leftLabel : Fin (I.card + 1) → Fin (s + 3) :=
    Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ)
  let rightLabel : Fin (Iᶜ.card + 2) → Fin (s + 3) :=
    Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ))
  ∀ (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hM : IsSeparatedDMFiniteType M) (x : StackOver.Hom P X) (y : StackOver.Hom P X')
    (prod : IsTwoCartesian x.left y.left X.toBase X'.toBase),
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    let g : StackOver.Hom Q X' := show Q.toOver ⟶ X'.toOver from u ≫ y
    ∀ (q : StackOver.Hom Q M) (hp : IsProperMorphismDMStacks hQ hM q),
      (∀ t, Nonempty (rationalSectionPullbackTarget q.left hQ.1 hM.1
          (line _ β hM.1 (leftLabel t)) ≅
        rationalSectionPullbackTarget f.left hQ.1 hX.1 (line _ δ hX.1 t.castSucc))) →
      (∀ t, Nonempty (rationalSectionPullbackTarget q.left hQ.1 hM.1
          (line _ β hM.1 (rightLabel t)) ≅
        rationalSectionPullbackTarget g.left hQ.1 hX'.1 (line _ (β-δ) hX'.1 t.succ))) →
      let F := fun (a b : ℤ) (α : rationalChowGroup X.X a) (γ : rationalChowGroup X'.X b) =>
        (Pi.single (a+b-(N : ℤ)) (chowProperPushforward ℂ _ hQ hM q hp
          (refinedGysin hW hT hP ι test N reg (a+b)
            ((bigJFixed_chow_product hX hX' hP x y prod a b).exists.choose α γ))) :
            ∀ r : ℤ, rationalChowGroup M.X r)
      let u : Fin (s+3) → ℕ := Fin.cons k (Fin.cons l (Fin.cons m p))
      let v : Fin (I.card + 2) → ℕ :=
        Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (I.orderEmbOfFin rfl t))) 0
      let w : Fin (Iᶜ.card + 3) → ℕ :=
        Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (Iᶜ.orderEmbOfFin rfl t))))
      let c := descendantCycleDim Y (I.card + 2) v δ
      let d := descendantCycleDim Y (Iᶜ.card + 3) w (β-δ)
      ((List.finRange (s+3)).flatMap (fun t => List.replicate (u t) t)).foldl
        (fun z t => stableMapPsiPowerStep Y (s+3) β t z)
        (F i j (virtualFundamentalClass Y (I.card+2) δ i)
          (virtualFundamentalClass Y (Iᶜ.card+3) (β-δ) j)) =
      F c d (descendantPsiCapClass Y (I.card+2) δ v c)
        (descendantPsiCapClass Y (Iᶜ.card+3) (β-δ) w d) := by
  intro X X' M i j line L R hX hX' hM x y prod Q hQ u f g q hp hl hr F
  dsimp only [line, Q, X, X', M] at hl hr
  refine trrMatch_two Y β δ I k l m p F ?_ ?_
  · intro t a b α γ
    exact trrMatch_left Y (s+3) β hW hT hP ι test N reg hQ hM q hp (L t) (I.card+2) δ
      hX hX' x y prod f ⟨@Iso.refl _ Pseudofunctor.StrongTrans.homCategory _⟩
      t.castSucc (hl t) a b α γ
  · intro t a b α γ
    exact trrMatch_right Y (s+3) β hW hT hP ι test N reg hQ hM q hp (R t) (Iᶜ.card+3) (β-δ)
      hX hX' x y prod g ⟨@Iso.refl _ Pseudofunctor.StrongTrans.homCategory _⟩
      t.succ (hr t) a b α γ

end HodgeAtoms
