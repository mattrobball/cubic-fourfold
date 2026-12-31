module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_comparison
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_formula
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_deformation_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_arrow
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.deformation_cone_map

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_charts
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.aligned_cone
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.aligned_embedding
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_projection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.centre_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.scheme_cone_comparison
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_normalEmbedding {K : Type} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (G : RefinedGysinGeometry i g d hW) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    (hi : IsClosedImmersion i.left) :
    let e := G.embed.left
    let b := G.toOriginalCone.left
    let p := G.bundle.proj
    let π := G.baseDeformation.zeroProjection.left
    let t' := (StackOver.twoFibreProductSnd g i).left
    let w := (StackOver.twoFibreProductFst g i).left
    let v' := (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left
    let P := G.baseDeformation.projection.left
    ∃ (A : map b ⋙ map π ≅ map p ⋙ map t')
      (B : map w ⋙ map g.left ≅ map t' ⋙ map i.left)
      (V' : map π ⋙ map i.left ≅ map v' ⋙ map P)
      (μ : map (e.vcomp p) ⋙ map t' ⟶ map (e.vcomp p) ⋙ map t'),
      (∀ x, (A.hom.app x).base = 𝟙 _) ∧ (∀ x, (B.inv.app x).base = 𝟙 _) ∧
      (∀ x, (V'.hom.app x).base = 𝟙 _) ∧ (∀ x, (μ.app x).base = 𝟙 _) ∧
    ∀ {T₀ T : Over (Spec (CommRingCat.of K))}
    {t₀ : StackOver.Hom (schemeOverStack T₀) Y} {t : StackOver.Hom (schemeOverStack T) Z}
    {U₀ U : Scheme.{0}} {k₀ : U₀ ⟶ T₀.left} {k : U ⟶ T.left}
    [AlgebraicGeometry.IsClosedImmersion k₀] [AlgebraicGeometry.IsClosedImmersion k]
    {r : T.left ⟶ T₀.left} {h : U ⟶ U₀} (sq : IsPullback k h r k₀)
    (er : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t₀.left) (t.left.vcomp g.left))
      (s : k.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace k.ker).left) (s₀ : k₀.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace k₀.ker).left)
      (_ : IsCanonicalDeformationSpecialFibre k s) (_ : IsCanonicalDeformationSpecialFibre k₀ s₀)
      (a : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace k.ker).left) G.deformation.total.X)
      (a₀ : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace k₀.ker).left) G.baseDeformation.total.X)
      (_ : IsTwoCartesian a (schemeStackMap ((Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ (𝔸(PUnit.{1}; T.left) ↘ T.left))) G.deformation.projection.left t.left)
      (_ : a.vcomp G.deformation.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ AffineSpace.map PUnit.{1} T.hom))
      (_ : IsTwoCartesian a₀ (schemeStackMap ((Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ (𝔸(PUnit.{1}; T₀.left) ↘ T₀.left))) G.baseDeformation.projection.left t₀.left)
      (_ : a₀.vcomp G.baseDeformation.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ AffineSpace.map PUnit.{1} T₀.hom))
      (c : StackInGroupoids.Hom (schemeStack k.normalCone) G.deformation.zero.toStack)
      (c₀ : StackInGroupoids.Hom (schemeStack k₀.normalCone) G.baseDeformation.zero.toStack)
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (G.deformation.zero.inclusionOver G.deformation.total).left) ((schemeStackMap s).vcomp a))
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (c₀.vcomp (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left) ((schemeStackMap s₀).vcomp a₀))
      (j : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct g i).X)
      (j₀ : StackInGroupoids.Hom (schemeStack U₀) Y'.X)
      (_ : IsTwoCartesian j (schemeStackMap k) (StackOver.twoFibreProductFst g i).left t.left)
      (_ : IsTwoCartesian j₀ (schemeStackMap k₀) i.left t₀.left)
      (_ : IsTwoCartesian c (schemeStackMap k.normalConeToBase) G.deformation.zeroProjection.left j)
      (_ : IsTwoCartesian c₀ (schemeStackMap k₀.normalConeToBase) G.baseDeformation.zeroProjection.left j₀)
      {V : Scheme.{0}} (n : StackInGroupoids.Hom (schemeStack V) G.bundle.total) (v : V ⟶ U)
      (_ : IsTwoCartesian n (schemeStackMap v) G.bundle.proj j),
      ∀ (R : (map g.left).obj (schemePointObject t.left) ⟶ schemePointObject t₀.left), R.base = r →
      ∃ (x : V ⟶ k₀.normalCone) (δ : k.normalCone ⟶ V), IsPullback x v k₀.normalConeToBase h ∧
        δ ≫ x = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ ∧
        δ ≫ v = k.normalConeToBase ∧ IsTwoCartesian c (schemeStackMap δ) G.embed.left n ∧
        ∃ (m : (map p).obj (schemePointObject n) ⟶ schemePointObject j)
          (β : (map w).obj (schemePointObject j) ⟶ schemePointObject t.left)
          (l₀ : (map P).obj (schemePointObject a₀) ⟶ schemePointObject t₀.left)
          (X : (map v').obj ((map b).obj (schemePointObject n)) ⟶ schemePointObject a₀)
          (γ : (map t').obj (schemePointObject j) ⟶ (map t').obj (schemePointObject j)),
          m.base = v ∧ β.base = k ∧ X.base = x ≫ s₀ ∧
          l₀.base = (Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ (𝔸(PUnit.{1}; T₀.left) ↘ T₀.left) ∧
          Nonempty (IsTerminal (CostructuredArrow.mk l₀)) ∧
          (map P).map X ≫ l₀ = V'.inv.app ((map b).obj (schemePointObject n)) ≫
            (map i.left).map (A.hom.app (schemePointObject n) ≫ (map t').map m ≫ γ) ≫
            B.inv.app (schemePointObject j) ≫ (map g.left).map β ≫ R ∧
          ∀ (y : G.deformation.zero.toStack.toSchPseudofunctor.CoGrothendieck)
            (z : (map (e.vcomp p)).obj y ⟶ schemePointObject j),
            μ.app y ≫ (map t').map z = (map t').map z ≫ γ := by
  intro e b p π t' w v' P
  obtain ⟨A,E,M,B,U',V',μ,hA,hE,hM,hB,hU,hV,hμ,term,cmp⟩ :=
    regularSpecialization_normalCharts G hi
  refine ⟨A,B,V',μ,hA,hB,hV,hμ,?_⟩
  intro T₀ T t₀ t U₀ U k₀ k _ _ r h sq er s s₀ hs hs₀ a a₀ ha pa ha₀ pa₀ c c₀ hc hc₀ j j₀ hj hj₀ cj cj₀ V n v hn R hR
  obtain ⟨l,hl,_⟩ := ha.exists_terminal_arrow
  obtain ⟨l₀,hl₀,tl₀⟩ := ha₀.exists_terminal_arrow
  obtain ⟨β,hβ,tβ⟩ := hj.exists_terminal_arrow
  obtain ⟨β₀,hβ₀,tβ₀⟩ := hj₀.exists_terminal_arrow
  have mono : Mono β₀.base := by rw [hβ₀]; exact inferInstanceAs (Mono k₀)
  obtain ⟨H,hH,eh⟩ := regularSpecialization_centreArrow B hB β β₀ tβ₀ R h
    (by rw [hβ₀,hβ,hR]; exact sq.w.symm)
  obtain ⟨dm,hdm,over⟩ := regularSpecialization_deformationArrow (t_Y := t₀) (t_Z := t)
    G.baseDeformation G.deformation G.deformationMap G.deformationParameter r
    (schemeChart_over_of_iso g t₀ t r er) _ _ a₀ pa₀ a pa M hM R hR l hl l₀ hl₀ tl₀
  obtain ⟨S,hS⟩ := exists_schemePointObject_arrow c _ s a ⟨hc⟩
  obtain ⟨S₀,hS₀⟩ := exists_schemePointObject_arrow c₀ _ s₀ a₀ ⟨hc₀⟩
  have cart : IsTwoCartesian c (schemeStackMap k.normalConeToBase) (e.vcomp p) j :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_bottom G.embedOverCentre.some.symm (isTwoCartesian_swap cj))
  obtain ⟨α,hα,tα,ea⟩ := regularSpecialization_coneProjection _ hW.1 hW.2.1 U'.symm hU k
    cart β hβ tβ S l (by
      rw [hS,hl,← Category.assoc,(isPullback_of_isCanonicalDeformationSpecialFibre k hs).w,
        Category.assoc,AffineSpace.homOfVector_over,Category.comp_id])
  obtain ⟨α₀,hα₀,tα₀,ea₀⟩ := regularSpecialization_coneProjection _ G.baseCentreDM hsep V' hV k₀
    cj₀ β₀ hβ₀ tβ₀ S₀ l₀ (by
      rw [hS₀,hl₀,← Category.assoc,(isPullback_of_isCanonicalDeformationSpecialFibre k₀ hs₀).w,
        Category.assoc,AffineSpace.homOfVector_over,Category.comp_id])
  obtain ⟨ξ,hξ,hr⟩ := regularSpecialization_alignedCone e b p π t' i.left hi w g.left _ v'
    G.deformationMap.left G.deformation.projection.left P A E hE M B U' V' μ cmp
    G.baseDeformation.zero.isClosedImmersion α α₀ β β₀ mono H R S S₀ l l₀ dm
    (Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _)
    (by rw [hS₀,hS,Category.assoc]; exact normalConeToPullback_comp_specialFibre sq _ over s₀ hs₀ s hs)
    eh ea ea₀ hdm
  obtain ⟨m,hm,tm⟩ := hn.exists_terminal_arrow
  obtain ⟨x,δ,γ,_,ex,pb,hδ,cp,hx,eg⟩ := regularSpecialization_alignedEmbedding Y' G.baseCentreDM hsep
    e G.embedClosed p b t' π μ hμ k j c α hα tα j₀ c₀ α₀ tα₀ n m tm A hA (term _ _ m tm) H ξ hr
  rw [hm,hα₀,hH] at pb
  rw [hm] at hδ
  refine ⟨x.base,δ,pb,ex.trans hξ,hδ,cp,m,β,l₀,(map v').map x ≫ S₀,γ,hm,hβ,
    congrArg (fun f => x.base ≫ f) hS₀,hl₀,tl₀,?_,eg⟩
  have nv : (map i.left).map ((map π).map x) ≫ V'.hom.app (schemePointObject c₀) =
      V'.hom.app ((map b).obj (schemePointObject n)) ≫ (map P).map ((map v').map x) :=
    V'.hom.naturality x
  apply (cancel_epi (V'.hom.app ((map b).obj (schemePointObject n)))).mp
  rw [Iso.hom_inv_id_app_assoc,Functor.map_comp,Category.assoc,← Category.assoc,← nv,
    Category.assoc,← ea₀,← Category.assoc,← Functor.map_comp,hx,← Category.assoc _ γ H,
    ← Category.assoc _ _ H,Functor.map_comp,Category.assoc,eh]
end HodgeAtoms.Stack
