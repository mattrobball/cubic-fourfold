module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.marked_subbundle
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_map
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_smooth

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A kernel inclusion and an affine-locally surjective quotient determine the two
bundle maps, the induced normal cone embedding and the marked sum comparison. -/
theorem coneSpecialization_subbundle {k : Type} [Field k]
    {W : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) {r c : ℕ}
    (Q U A : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c U)
    (hG : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 G))
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c) A)
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c)
      (stackFiniteLocallyFree_biprod Q U))
    (hL : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 L))
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h))
    (hsurj : ∀ x : W.X.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (p.val.app (op x)))
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r Q)
    (ξ : StackConormalSurjection D.zero Q) :
    ∃ (i : StackOver.Hom (bundleTotalSpace hW.1 G) (bundleTotalSpace hW.1 V))
      (b : StackOver.Hom (bundleTotalSpace hW.1 V) (bundleTotalSpace hW.1 D)),
      Stack.IsClosedImmersion i.left ∧
      IsTwoCartesian G.proj i.left D.zero b.left ∧
      i.left.vcomp V.proj = G.proj ∧
      (∀ x : G.total.toSchPseudofunctor.CoGrothendieck,
        HEq (V.universal.1 (op ((map i.left).obj x)))
          (j.val.app (op ((map G.proj).obj x)) (G.universal.1 (op x)))) ∧
      b.left.vcomp D.proj = V.proj ∧
      (∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        HEq (D.universal.1 (op ((map b.left).obj y)))
          (p.val.app (op ((map V.proj).obj y)) (V.universal.1 (op y)))) ∧
      IsRepresentableWith (HoldsViaSome @Smooth) b.left ∧
    ∃ (h : (G.proj.vcomp D.zero).vcomp D.proj = (i.left.vcomp b.left).vcomp D.proj)
      (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := G.total.toSchPseudofunctor) (G := D.total.toSchPseudofunctor))
          (G.proj.vcomp D.zero) (i.left.vcomp b.left))
      (I : NormalConeEmbeddingInBundle i hG r (stackFiniteLocallyFree_pullback G.proj Q)),
      (∀ (T : Scheme) (y : G.total.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
        (D.proj.app ⟨Opposite.op T⟩).toFunctor.map (cellAt cell.hom ⟨Opposite.op T⟩ y) =
          cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := G.total.toSchPseudofunctor) (G := W.X.toSchPseudofunctor)) _ _ h).hom ⟨Opposite.op T⟩ y) ∧
      I.IsInducedBy b.left cell ξ ∧
    ∃ a : StackOver.Hom (bundleTotalSpace hG.1 I.bundle) (bundleTotalSpace hW.1 L),
      IsProperMorphismDMStacks I.bundleFinite hL a ∧ a.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (bundleTotalSpace hG.1 I.bundle).X.toSchPseudofunctor)
        (G := W.X.toSchPseudofunctor))
        (a.left.vcomp (bundleProj hW.1 L).left)
        ((bundleProj hG.1 I.bundle).left.vcomp (bundleProj hW.1 G).left)) ∧
      a.left.vcomp L.proj = I.bundle.proj.vcomp G.proj ∧
      ∀ x : I.bundle.total.toSchPseudofunctor.CoGrothendieck,
        let y := (Pseudofunctor.CoGrothendieck.map a.left).obj x
        let t := Opposite.op ((Pseudofunctor.CoGrothendieck.map L.proj).obj y)
        HEq (((stackFiniteLocallyFree_biprod_fst Q U).val.app t)
          (L.universal.1 (Opposite.op y))) (I.bundle.universal.1 (Opposite.op x)) ∧
        HEq (((stackFiniteLocallyFree_biprod_snd Q U).val.app t)
          (L.universal.1 (Opposite.op y)))
          (G.universal.1 (Opposite.op ((Pseudofunctor.CoGrothendieck.map I.bundle.proj).obj x))) := by
  obtain ⟨i, b, hi, sq, hip, hic, hbp, hbc⟩ := coneSpecialization_subbundleMap hW Q U A G V D j p h hs
  have hb := coneSpecialization_subbundleSmooth hW Q U A G V D j p h hs b hbp hbc hsurj
  exact ⟨i, b, hi, sq, hip, hic, hbp, hbc, hb,
    coneSpecialization_markedSubbundle hW Q U A G hG V D ξ L hL i b hi sq hip hbp hb⟩

end HodgeAtoms
