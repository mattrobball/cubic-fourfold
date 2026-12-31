module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.equiv_pullback_bijective
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private def mkSwapHom {S : Scheme.{u}} {X Y Z : StackOver S}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Z Y) :
    StackOver.Hom (StackOver.twoFibreProduct f g) (StackOver.twoFibreProduct g f) :=
  CategoryTheory.Over.homMk
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left f.left
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left)
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f.left g.left).symm)
    (by
      apply strongTrans_eq_of_pt
      intro T x
      have e := hom_eq (yoneda.obj S)
        ((Y.toBase.app (.mk (op T))).toFunctor.map x.iso.hom)
      change Z.str x.snd = X.str x.fst
      rw [← g.str_app T x.snd, ← f.str_app T x.fst]
      exact e.symm)

private def mkSwapInvIso {S : Scheme.{u}} {X Y Z : StackOver S}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Z Y) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.twoFibreProduct f g).X.toSchPseudofunctor)
      (G := (StackOver.twoFibreProduct f g).X.toSchPseudofunctor))
      ((mkSwapHom f g).left.vcomp (mkSwapHom g f).left)
      (Pseudofunctor.StrongTrans.id (StackOver.twoFibreProduct f g).X.toSchPseudofunctor) := by
  let F_fg : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left g.left
  let F_gf : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left f.left
  let s1 : F_fg ⟶ F_gf := (mkSwapHom f g).left
  let s2 : F_gf ⟶ F_fg := (mkSwapHom g f).left
  let fstFG : F_fg ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left
  let sndFG : F_fg ⟶ Z.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left
  let e₁ : (s1 ≫ s2) ≫ fstFG ≅ 𝟙 F_fg ≫ fstFG :=
    α_ s1 s2 fstFG ≪≫
      Bicategory.whiskerLeftIso s1
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f.left g.left _ _ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} g.left f.left _ _ _ ≪≫
      (λ_ fstFG).symm
  let e₂ : (s1 ≫ s2) ≫ sndFG ≅ 𝟙 F_fg ≫ sndFG :=
    α_ s1 s2 sndFG ≪≫
      Bicategory.whiskerLeftIso s1
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f.left g.left _ _ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} g.left f.left _ _ _ ≪≫
      (λ_ sndFG).symm
  exact TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f.left g.left e₁ e₂ (by
    ext U x
    change (f.left.app U).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫
        (g.left.app U).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
    simp)

/-- The factor-swapping morphism from `a.common b q` to `b.common a q` is a fibrewise
equivalence, and the first projection of the swapped common space agrees with the second
projection of the original one up to a 2-isomorphism. -/
@[blueprint "eg_pair_swap_common_data"]
theorem common_swap_data
    {K : Type u} [Field K] {t : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of K))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))))
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    ∃ swapAB : StackOver.Hom (a.common b q) (b.common a q),
      swapAB.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (a.common b q).X.toSchPseudofunctor) (G := (b.mixed q).X.toSchPseudofunctor))
        (swapAB.left.vcomp (b.commonFst a q).left) (a.commonSnd b q).left) := by
  let swapAB : StackOver.Hom (a.common b q) (b.common a q) :=
    mkSwapHom (a.toQuotient q) (b.toQuotient q)
  let swapBA : StackOver.Hom (b.common a q) (a.common b q) :=
    mkSwapHom (b.toQuotient q) (a.toQuotient q)
  refine ⟨swapAB, ?_, ?_⟩
  · rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have h1 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (mkSwapInvIso (a.toQuotient q) (b.toQuotient q)) (.mk (op T)))
    have h2 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (mkSwapInvIso (b.toQuotient q) (a.toQuotient q)) (.mk (op T)))
    exact Functor.IsEquivalence.mk' ((swapBA.left.app (.mk (op T))).toFunctor) h1.symm h2
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (b.toQuotient q).left (a.toQuotient q).left
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.toQuotient q).left (b.toQuotient q).left)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.toQuotient q).left (b.toQuotient q).left)
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (a.toQuotient q).left (b.toQuotient q).left).symm⟩

/-- Swapping the two factors of `a.common b q` reduces bijectivity of `h.sndPullback a b`
to bijectivity of `h.fstPullback b a`. -/
@[blueprint "eg_pair_swap_pullback"]
theorem sndPullback_bijective_of_fstPullback
    {K : Type u} [Field K] {t : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of K))}
    {q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))}
    (h : EdidinGrahamChowComparisons q v d)
    (a b : EdidinGrahamStablePair (K := K) t v d)
    (hba : Function.Bijective (h.fstPullback b a)) :
    Function.Bijective (h.sndPullback a b) := by
  let swapAB : StackOver.Hom (a.common b q) (b.common a q) :=
    mkSwapHom (a.toQuotient q) (b.toQuotient q)
  let swapBA : StackOver.Hom (b.common a q) (a.common b q) :=
    mkSwapHom (b.toQuotient q) (a.toQuotient q)
  obtain ⟨hswapF, hswapD, hswapBij⟩ :=
    flatPullback_bijective_of_mutualTwoIso (h.comparisonDM a b) (h.comparisonDM b a)
      swapAB swapBA (mkSwapInvIso (a.toQuotient q) (b.toQuotient q))
      (mkSwapInvIso (b.toQuotient q) (a.toQuotient q))
  obtain ⟨hcompF, hcompD, hcomp⟩ :=
    rationalChowFlatPullback_comp_zero (h.comparisonDM a b) (h.comparisonDM b a) (h.mixedDM b)
      swapAB (b.commonFst a q) hswapF (h.fstFlat b a) a.pair.dimension hswapD (h.fstDim b a)
  let compHom : StackOver.Hom (a.common b q) (b.mixed q) :=
    Over.homMk (swapAB.left ≫ (b.commonFst a q).left)
      (Over.w (swapAB ≫ b.commonFst a q))
  have hcell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (a.common b q).X.toSchPseudofunctor) (G := (b.mixed q).X.toSchPseudofunctor))
      (swapAB.left.vcomp (b.commonFst a q).left) (a.commonSnd b q).left :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (b.toQuotient q).left (a.toQuotient q).left
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.toQuotient q).left (b.toQuotient q).left)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.toQuotient q).left (b.toQuotient q).left)
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (a.toQuotient q).left (b.toQuotient q).left).symm
  have heq : rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM b)
      compHom
      hcompF a.pair.dimension hcompD (v + b.pair.dimension - t) =
      rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM b)
        (a.commonSnd b q) (h.sndFlat a b) a.pair.dimension (h.sndDim a b)
        (v + b.pair.dimension - t) :=
    dmFlatPullbackIsoInvariance (h.comparisonDM a b) (h.mixedDM b) compHom (a.commonSnd b q)
      hcell hcompF (h.sndFlat a b) a.pair.dimension hcompD (h.sndDim a b)
      (v + b.pair.dimension - t)
  have hdeg : v + b.pair.dimension - t + a.pair.dimension =
      v + a.pair.dimension - t + b.pair.dimension := by omega
  have hfn :
      (h.sndPullback a b : _ → _) =
        (rationalChowReindex (X := (a.common b q).X) hdeg) ∘
        (rationalChowReindex (X := (a.common b q).X)
          (Int.add_zero (v + b.pair.dimension - t + a.pair.dimension))) ∘
        (rationalChowFlatPullback (h.comparisonDM a b) (h.comparisonDM b a)
          swapAB hswapF 0 hswapD (v + b.pair.dimension - t + a.pair.dimension)) ∘
        (h.fstPullback b a : _ → _) := by
    funext z
    change (rationalChowReindex (X := (a.common b q).X) hdeg)
      (rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM b)
        (a.commonSnd b q) (h.sndFlat a b) a.pair.dimension (h.sndDim a b)
        (v + b.pair.dimension - t) z) = _
    rw [← heq]
    dsimp only [compHom]
    rw [hcomp (v + b.pair.dimension - t) z]
    rfl
  have hreind : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂),
      Function.Bijective (rationalChowReindex (X := (a.common b q).X) hk) := by
    intro k₁ k₂ hk; subst hk; exact Function.bijective_id
  rw [hfn]
  exact (hreind hdeg).comp ((hreind _).comp ((hswapBij _).comp hba))

end HodgeAtoms.Stack
