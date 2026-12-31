module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The condition that a normal cone embedding is induced by a surjection to the conormal sheaf, written
out. -/
theorem NormalConeEmbeddingInBundle.isInducedBy_iff {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    {pW : StackInGroupoids.Hom W.X F}
    (G : NormalConeEmbeddingInBundle w hW r (stackFiniteLocallyFree_pullback pW N))
    (pZ : StackInGroupoids.Hom Z.X X)
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (q : StackConormalSurjection f N) :
    G.IsInducedBy pZ cell q ↔
    ∃ (χ : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
        W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (G.embed.left.vcomp G.bundle.proj)
        G.deformation.zeroProjection.left),
      ∃ (hcomm : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
        Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (G.deformation.zeroProjection.left.vcomp w.left)
        ((G.deformation.zero.inclusionOver G.deformation.total).left.vcomp
          G.deformation.projection.left)),
        ∀ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
          (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
          (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
          (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
          (a : (Pseudofunctor.CoGrothendieck.map pW).obj B.u ⟶ A.u)
          (b : (Pseudofunctor.CoGrothendieck.map pZ).obj (schemePointObject B.t) ⟶
            schemePointObject A.t)
          (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
            squareCellComponent pW f w.left pZ cell B.u ≫
              (Pseudofunctor.CoGrothendieck.map pZ).map B.arrow ≫ b)
          (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
            (show B.T ⟶ A.T from b.base) A.immersion),
          let E := (stackFiniteLocallyFree_pullback pW N).pullback B.u
          let eN : (FiniteLocallyFreeSheaf.pullback a.base).obj (N.pullback A.u) ≅ E :=
            stackFiniteLocallyFree_trans N a
          let qB : E.dual.obj ⟶ B.immersion.conormal.obj :=
            (dualPullbackIsoOfIso a.base (N.pullback A.u) E eN).inv ≫
              (Scheme.Modules.pullback a.base).map (q.map A hA) ≫
              @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a.base b.base
                A.closed B.closed sq
          let C := Over.mk B.immersion.normalConeToBase
          let DJ := Scheme.IdealSheafData.deformationSpace B.immersion.ker
          ∃ (chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶
                Z.X.toSchPseudofunctor)
              Pseudofunctor.StrongTrans.homCategory
              ((schemeStackMap B.immersion).vcomp B.t)
              (j.vcomp w.left))
            (s : C.left ⟶ DJ.left)
            (dB : StackInGroupoids.Hom (schemeStack DJ.left) G.deformation.total.X)
            (cB : StackInGroupoids.Hom (schemeStack C.left)
              (G.deformation.zero.toStackOver G.deformation.total).X)
            (h₁ : IsCanonicalDeformationSpecialFibre B.immersion s)
            (hsg : s ≫ (DJ.hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) =
              C.hom ≫ B.immersion),
            IsTwoCartesian dB (schemeStackMap (DJ.hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)))
              G.deformation.projection.left B.t ∧
            dB.vcomp G.deformation.parameter =
              schemeStackMap (DJ.hom ≫ AffineSpace.map PUnit.{u + 1}
                (show B.T ⟶ Spec (CommRingCat.of k) from
                  Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))) ∧
            IsTwoCartesian cB (schemeStackMap C.hom) G.deformation.zeroProjection.left j ∧
            (let y : Pseudofunctor.CoGrothendieck G.bundle.total.toSchPseudofunctor :=
              ⟨C.left, ((cB.vcomp G.embed.left).app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩⟩
             ∃ (m : (Pseudofunctor.CoGrothendieck.map G.bundle.proj).obj y ⟶ B.u)
               (hm : m.base = C.hom),
               (Over.isoMk (Iso.refl C.left) ((Category.id_comp m.base).trans hm) :
                 C ≅ Over.mk m.base).hom ≫ bundleChartMorphism G.bundle m =
                   normalConeToTotalSpace B.immersion E qB ∧
               ChartClauseCompatible χ hcomm B j hj s dB cB hsg
                 chartComparison m hm) :=
  Iff.rfl

end HodgeAtoms.Stack
