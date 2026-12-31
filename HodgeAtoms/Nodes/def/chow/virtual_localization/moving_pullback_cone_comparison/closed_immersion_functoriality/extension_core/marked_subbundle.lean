module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_equiv
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_cell
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.bundle_over_field

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Mark the smooth inverse image of a zero section by the base identity and the two
universal coordinates of the direct sum. -/
theorem coneSpecialization_markedSubbundle {k : Type} [Field k]
    {W : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) {r c : ℕ}
    (Q U A : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c U)
    (hG : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 G))
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c) A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r Q)
    (ξ : StackConormalSurjection D.zero Q)
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c)
      (stackFiniteLocallyFree_biprod Q U))
    (hL : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 L))
    (i : StackOver.Hom (bundleTotalSpace hW.1 G) (bundleTotalSpace hW.1 V))
    (b : StackOver.Hom (bundleTotalSpace hW.1 V) (bundleTotalSpace hW.1 D))
    (hi : Stack.IsClosedImmersion i.left)
    (sq : IsTwoCartesian G.proj i.left D.zero b.left)
    (hip : i.left.vcomp V.proj = G.proj)
    (hbp : b.left.vcomp D.proj = V.proj)
    (hb : IsRepresentableWith (HoldsViaSome @Smooth) b.left) :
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
  have h : (G.proj.vcomp D.zero).vcomp D.proj = (i.left.vcomp b.left).vcomp D.proj := by
    have hl := (strongTrans_vcomp_assoc G.proj D.zero D.proj).trans
      (congrArg (fun q => G.proj.vcomp q) D.proj_zero)
    have hr := (strongTrans_vcomp_assoc i.left b.left D.proj).trans
      ((congrArg (fun q => i.left.vcomp q) hbp).trans hip)
    exact hl.trans ((Category.comp_id (obj := StackInGroupoids.{0})
      (show G.total ⟶ W.X from G.proj)).trans hr.symm)
  obtain ⟨cell, hc⟩ := coneSpecialization_zeroCell D G.proj (i.left.vcomp b.left)
    sq.twoCell.some (eqToIso h)
  have hV := bundleTotalSpace_isSeparatedDMFiniteType_overBase W hW (r + c) A V
  obtain ⟨I, hI⟩ := coneSpecialization_subbundleEmbedding hW hG hV D (bundleProj hW.1 G)
    i b hi sq cell hb ξ
  exact ⟨h, cell, I, hc, hI, coneSpecialization_sumEquiv hW Q U G hG L hL I.bundle I.bundleFinite⟩

end HodgeAtoms
