module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_test_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_transport_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_cells

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The matching cut and the diagonal cut give the same Chow class on the
ordered model. Each comparison need only preserve the two factor projections. -/
theorem bigJFixed_diagonal_product_transport (Y : SmoothProjectiveComplexVariety)
    {L R : Over S} (a : L ⟶ Y.over) (b : R ⟶ Y.over) {l m : ℕ}
    [SmoothOfRelativeDimension l a.left] [SmoothOfRelativeDimension m b.left]
    {P X C M : StackOver S}
    (hP : IsSeparatedDMFiniteType P) (hM : IsSeparatedDMFiniteType M)
    (x : StackOver.Hom P X) (y : StackOver.Hom P C)
    (xy : IsTwoCartesian x.left y.left X.toBase C.toBase)
    (w : StackOver.Hom M X) (v : StackOver.Hom M C) :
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
    ∀ (e : StackOver.Hom Q M) (f : StackOver.Hom Q' M)
      (_ : e.left.IsFiberwiseEquiv) (_ : f.left.IsFiberwiseEquiv)
      (he : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP i t) hM e)
      (hf : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY hB hP j g) hM f)
      (_ : Nonempty ((e.left ≫ v.left : Q.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅ π.left ≫ y.left))
      (_ : Nonempty ((e.left ≫ w.left : Q.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ π.left ≫ x.left))
      (_ : Nonempty ((f.left ≫ v.left : Q'.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅ π'.left ≫ y.left))
      (_ : Nonempty ((f.left ≫ w.left : Q'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ π'.left ≫ x.left))
      (k : ℤ) (ξ : rationalChowGroup P.X k),
    chowProperPushforward ℂ (k - d) (twoFibreProduct_dmFiniteType hW hT hP i t) hM e he
      (refinedGysin hW hT hP i t d hi k ξ) =
    chowProperPushforward ℂ (k - d) (twoFibreProduct_dmFiniteType hY hB hP j g) hM f hf
      (refinedGysin hY hB hP j g d hj k ξ) := by
  intro W T B inc hx hy t g h₁ h₂ hW hT hY hB i j ei ej d hi hj Q Q' π π' e f ee ef he hf ev ew fv fw k ξ
  obtain ⟨p, q, hp, dp, hc, ht⟩ :=
    bigJFixed_product_test_eq Y a b (l := l) (m := m) inc hx hy t g h₁ h₂
  obtain ⟨s, hs⟩ := bigJFixed_product_cells x y xy w v
  have square : IsTwoCartesian q.left i.left j.left p.left := by
    rw [ei, ej]
    exact hc
  exact bigJFixed_diagonal_transport_eq hY hB hW hT hP hM j i g t d p q hp (l+m) dp square
    ⟨eqToIso ht⟩ hj hi s e f ee ef he hf (hs e π ew ev) (hs f π' fw fv) k ξ

end HodgeAtoms
