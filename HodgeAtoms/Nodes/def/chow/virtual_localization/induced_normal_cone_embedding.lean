module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The closed immersion of normal cones `C ⟶ Spec Sym (E^∨)` over `U` given on a closed
immersion of schemes `i : U ⟶ T` by a linear map `E^∨ ⟶ I/I²`: it is the map of relative spectra
induced by `E^∨ ⟶ I/I²` and the inclusion of the degree-one part `I/I² ⟶ ⨁ I^n/I^{n+1}`. -/
def normalConeToTotalSpace {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (E : FiniteLocallyFreeSheaf U)
    (q : E.dual.obj ⟶ i.conormal.obj) :
    Over.mk i.normalConeToBase ⟶
      (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj E) :=
  let C := Over.mk i.normalConeToBase
  let deg1 : (Scheme.Modules.pullback C.hom).obj i.conormal.obj ⟶
      (Scheme.Modules.pullback C.hom).obj (𝟙_ U.Modules) :=
    (normalConeCanonicalDegreeOne i).app (op C) (𝟙 C)
  (relativeSpecSymmetricAlgebraPullbackHomEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) C).symm
    ((Scheme.Modules.pullback C.hom).map q ≫ deg1 ≫
      (Scheme.Modules.pullbackObjUnitIso C.hom).hom)

/-- Let a square of stacks with sides `pW : W ⟶ F`, `f : F ⟶ X`, `w : W ⟶ Z` and `pZ : Z ⟶ X` be
filled by an invertible modification, and let `q` be a surjection from the dual of `N` to the
conormal sheaf of `f`. A normal cone embedding of `w` in the pullback of `N` is induced by `q`
if over every étale scheme chart `T ⟶ Z`, with base change `U ⟶ T` of `w`, and every smooth
scheme chart of `X` that the chart maps to by a Cartesian square, the deformation space and its
zero fibre restrict to the deformation to the normal cone of `U ⟶ T` and its normal cone,
and the embedding restricts to the map of the normal cone induced by the pullback of `q`. -/
@[blueprint "induced_normal_cone_embedding"]
def NormalConeEmbeddingInBundle.IsInducedBy {k : Type u} [Field k]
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
    (q : StackConormalSurjection f N) : Prop :=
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
               chartComparison m hm)

end HodgeAtoms.Stack
