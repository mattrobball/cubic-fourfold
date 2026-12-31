module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_test_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_cut
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The regular matching cut is equivalent over the test stack to the diagonal cut.
The same equivalence transports the refined Gysin class in every degree. -/
theorem bigJFixed_enriched_cut (Y : SmoothProjectiveComplexVariety)
    {L R : Over S} (a : L ⟶ Y.over) (b : R ⟶ Y.over) {l m : ℕ}
    [SmoothOfRelativeDimension l a.left] [SmoothOfRelativeDimension m b.left]
    {P : StackOver S} (hP : IsSeparatedDMFiniteType P) :
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    let B := Over.mk (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    ∀ (inc : W.left ⟶ T.left)
      (_ : inc ≫ pullback.fst L.hom R.hom = pullback.fst a.left b.left)
      (_ : inc ≫ pullback.snd L.hom R.hom = pullback.snd a.left b.left)
      (t : StackOver.Hom P (schemeOverStack T)) (g : StackOver.Hom P (schemeOverStack B))
      (_ : ∀ V z, ((t.left.app V).toFunctor.obj z).down.as ≫ pullback.fst L.hom R.hom ≫ a.left =
        ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.fst Y.over.hom Y.over.hom)
      (_ : ∀ V z, ((t.left.app V).toFunctor.obj z).down.as ≫ pullback.snd L.hom R.hom ≫ b.left =
        ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.snd Y.over.hom Y.over.hom)
      (hW : IsSeparatedDMFiniteType (schemeOverStack W))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (hY : IsSeparatedDMFiniteType (schemeOverStack Y.over))
      (hB : IsSeparatedDMFiniteType (schemeOverStack B))
      (i : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
      (j : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack B))
      (_ : i.left = schemeStackMap inc)
      (_ : j.left = schemeStackMap (pullback.diagonal Y.over.hom))
      (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
      (hj : IsStackRegularClosedImmersionOfCodimension d j.left),
    let Q := StackOver.twoFibreProduct t i
    let Q' := StackOver.twoFibreProduct g j
    let π := StackOver.twoFibreProductFst t i
    let π' := StackOver.twoFibreProductFst g j
    let hQ := twoFibreProduct_dmFiniteType hW hT hP i t
    let hQ' := twoFibreProduct_dmFiniteType hY hB hP j g
    ∃ e : StackOver.Hom Q Q', e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso (Q.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.left.vcomp π'.left) π.left) ∧
      ∃ he : IsProperMorphismDMStacks hQ hQ' e, ∀ (k : ℤ) (ξ : rationalChowGroup P.X k),
        chowProperPushforward ℂ (k - d) hQ hQ' e he (refinedGysin hW hT hP i t d hi k ξ) =
          refinedGysin hY hB hP j g d hj k ξ := by
  intro W T B inc hx hy t g h₁ h₂ hW hT hY hB i j ei ej d hi hj Q Q' π π' hQ hQ'
  obtain ⟨p, q, hp, dp, hc, ht⟩ :=
    bigJFixed_product_test_eq Y a b (l := l) (m := m) inc hx hy t g h₁ h₂
  have square : IsTwoCartesian q.left i.left j.left p.left := by
    rw [ei, ej]
    exact hc
  exact bigJFixed_pullback_cut hY hB hW hT hP j i g t d p q hp (l+m) dp square
    ht hj hi

end HodgeAtoms
