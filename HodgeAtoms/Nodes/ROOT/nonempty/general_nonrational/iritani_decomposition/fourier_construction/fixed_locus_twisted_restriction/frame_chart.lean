module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_projection.api
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.Sheafify
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- A pair of embedding charts with affine ambient schemes has an affine product chart with commuting projection morphisms. -/
theorem bigJFixed_frame_chart {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left)
    (C : RelativeConeEmbeddingChart i.left) (H : RelativeConeEmbeddingChart j.left)
    (hc : IsAffine C.P) (hh : IsAffine H.P) :
    ∃ (W : RelativeConeEmbeddingChart k.left)
    (l : EmbeddingChartMorphism (g := x.left) (i := u.left) e C W)
    (r : EmbeddingChartMorphism (g := y.left) (i := v.left) f H W)
      (a : C.P ⟶ Spec (CommRingCat.of K)) (b : H.P ⟶ Spec (CommRingCat.of K)),
      IsAffine W.P ∧ C.toTarget.vcomp A.toBase = schemeStackMap a ∧
      H.toTarget.vcomp B.toBase = schemeStackMap b ∧
      IsPullback l.h r.h (C.i ≫ a) (H.i ≫ b) ∧ IsPullback l.r r.r a b := by
  obtain ⟨a, b, ha, hb, U, Psch, iS, lS, rS, gS, hS, m, n, hpb1, hpb2, hiS, hm, hn,
    wl, wr, ⟨sl⟩, ⟨sr⟩, ⟨tl⟩, ⟨tr⟩⟩ :=
    @bigJFixed_chart_embedding (Spec (CommRingCat.of K)) P X Y A B D x y xy u v uv i j C H
  obtain ⟨c, hc1, hc2⟩ :=
    @bigJFixed_chart_comparison (Spec (CommRingCat.of K)) P X Y A B D x y u v uv i j k e f C H
      U Psch iS lS rS gS hS m n wl wr sl sr tl tr
  let Wchart : RelativeConeEmbeddingChart k.left :=
    { U := U
      toSource := m
      etale := hm
      P := Psch
      toTarget := n
      smooth := hn
      i := iS
      isClosedImmersion := hiS
      overTarget :=
        (Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def iS)) n).symm ≪≫ c }
  have key : ∀ {X X' B B' : StackInGroupoids.{0}}
      {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
      {g : StackInGroupoids.Hom X' X} {i : StackInGroupoids.Hom B' B}
      (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
      (C : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p')
      (h : W'.U ⟶ C.U) (r : W'.P ⟶ C.P) (comm : W'.i ≫ r = h ≫ C.i)
      (c₁ : (W'.toSource ≫ g : (schemeStack W'.U).toSchPseudofunctor ⟶
            X.toSchPseudofunctor) ≅ schemeStackMap h ≫ C.toSource)
      (c₂ : (W'.toTarget ≫ i : (schemeStack W'.P).toSchPseudofunctor ⟶
            B.toSchPseudofunctor) ≅ schemeStackMap r ≫ C.toTarget)
      (hproj : Bicategory.whiskerRightIso
          (Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def W'.i))
            (show (schemeStack W'.P).toSchPseudofunctor ⟶ B'.toSchPseudofunctor from
              W'.toTarget) ≪≫
            W'.overTarget)
          (show B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor from i) =
        chartPastingIsoComm C W' h r comm c₁ c₂ ≪≫
          α_ (show (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor from
              W'.toSource)
            (show X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor from g)
            (show X.toSchPseudofunctor ⟶ B.toSchPseudofunctor from p) ≪≫
          Bicategory.whiskerLeftIso
            (show (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor from
              W'.toSource) e ≪≫
          (α_ (show (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor from
              W'.toSource)
            (show X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor from p')
            (show B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor from i)).symm),
      chartPastingIsoA e C W' = chartPastingIsoComm C W' h r comm c₁ c₂ := by
    intro X X' B B' p p' g i e C W' h r comm c₁ c₂ hproj
    rw [chartPastingIsoA_def]
    dsimp only
    rw [hproj]
    ext
    simp
  have hO : Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def iS)) n ≪≫
        ((Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def iS)) n).symm ≪≫ c) = c := by
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hdefC : bigJFixed_chart_projection x u i k e C iS lS gS wl m n sl tl =
      chartPastingIsoComm C Wchart lS gS wl sl tl ≪≫ α_ m x.left i.left ≪≫
        Bicategory.whiskerLeftIso m e ≪≫ (α_ m k.left u.left).symm := by
    rw [bigJFixed_chart_projection_def, chartPastingIsoComm_def]
    simp only [Iso.trans_assoc, Wchart]
  have hdefH : bigJFixed_chart_projection y v j k f H iS rS hS wr m n sr tr =
      chartPastingIsoComm H Wchart rS hS wr sr tr ≪≫ α_ m y.left j.left ≪≫
        Bicategory.whiskerLeftIso m f ≪≫ (α_ m k.left v.left).symm := by
    rw [bigJFixed_chart_projection_def, chartPastingIsoComm_def]
    simp only [Iso.trans_assoc, Wchart]
  let lmor : EmbeddingChartMorphism (g := x.left) (i := u.left) e C Wchart :=
    { h := lS
      r := gS
      comm := wl
      c₁ := sl
      c₂ := tl
      pasting := key e C Wchart lS gS wl sl tl ((congrArg (fun z => Bicategory.whiskerRightIso z u.left) hO).trans
        (hc1.trans hdefC)) }
  let rmor : EmbeddingChartMorphism (g := y.left) (i := v.left) f H Wchart :=
    { h := rS
      r := hS
      comm := wr
      c₁ := sr
      c₂ := tr
      pasting := key f H Wchart rS hS wr sr tr ((congrArg (fun z => Bicategory.whiskerRightIso z v.left) hO).trans
        (hc2.trans hdefH)) }
  refine ⟨Wchart, lmor, rmor, a, b, ?_, ha, hb, ?_, ?_⟩
  · haveI : IsAffine ((𝟭 Scheme.{0}).obj C.P) := hc
    haveI : IsAffine ((𝟭 Scheme.{0}).obj H.P) := hh
    haveI : IsAffine ((𝟭 Scheme.{0}).obj (Spec (CommRingCat.of K))) := by
      change IsAffine (Spec (CommRingCat.of K))
      infer_instance
    haveI : IsAffine (pullback a b) :=
      Stacks.AlgebraicGeometry.isAffine_obj_pullback (𝟭 Scheme.{0}) a b
    exact IsAffine.of_isIso hpb2.isoPullback.hom
  · exact hpb1
  · exact hpb2

end HodgeAtoms
