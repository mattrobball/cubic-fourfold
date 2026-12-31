module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_morphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_terminal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_of_charts

/-!
# The map of the zero fibre of a deformation space to a bundle given by chart maps

Linear maps from the dual of a bundle on the centre to the conormal sheaves of a covering family of étale
charts, equal on common étale charts, give a map from the zero fibre of the deformation space to the
total space of the bundle, over the centre, which is the map of normal cones on each chart.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The charts of a deformation space over an étale chart, with the arrows of test points which they
give. -/
private theorem exists_chart_arrows {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (A : ClosedBaseChangeChart w.left)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t)
    (j : StackInGroupoids.Hom (schemeStack A.u.base) W.X)
    (hj : (j.app ⟨op A.u.base⟩).toFunctor.obj ⟨⟨𝟙 A.u.base⟩⟩ = A.u.fiber) :
    ∃ (s : (Over.mk A.immersion.normalConeToBase).left ⟶
        (Scheme.IdealSheafData.deformationSpace A.immersion.ker).left)
      (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
        A.immersion.ker).left) D.total.X)
      (cB : StackInGroupoids.Hom (schemeStack (Over.mk A.immersion.normalConeToBase).left)
        (D.zero.toStackOver D.total).X),
      (IsCanonicalDeformationSpecialFibre A.immersion s ∧
      IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
        A.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; A.T) ↘ A.T))) D.projection.left A.t ∧
      dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
        A.immersion.ker).hom ≫ AffineSpace.map PUnit.{u + 1}
          (show A.T ⟶ B from Z.str ((A.t.app ⟨op A.T⟩).toFunctor.obj ⟨⟨𝟙 A.T⟩⟩))) ∧
      IsTwoCartesian cB (schemeStackMap (Over.mk A.immersion.normalConeToBase).hom)
        D.zeroProjection.left j ∧
      Nonempty (@Iso ((schemeStack (Over.mk A.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
          D.total.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (cB.vcomp (D.zero.inclusionOver D.total).left)
        ((schemeStackMap s).vcomp dB))) ∧
      IsPullback s (A.immersion.normalConeToBase ≫ A.immersion)
        (Scheme.IdealSheafData.deformationSpace A.immersion.ker).hom
        (AffineSpace.homOfVector (𝟙 A.T) fun _ => 0) ∧
      (∃ δ : (Pseudofunctor.CoGrothendieck.map (D.zero.inclusionOver D.total).left).obj
          (schemePointObject cB) ⟶ schemePointObject dB, δ.base = s) ∧
      ∃ c : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj (schemePointObject dB) ⟶
          schemePointObject A.t,
        c.base = (Scheme.IdealSheafData.deformationSpace A.immersion.ker).hom ≫
          (𝔸(PUnit.{u + 1}; A.T) ↘ A.T) ∧ Nonempty (IsTerminal (CostructuredArrow.mk c)) := by
  obtain ⟨T, t, ⟨U, x⟩, a, hcl, ha⟩ := A
  change StackInGroupoids.Hom (schemeStack U) W.X at j
  change (j.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ = x at hj
  obtain ⟨x', hx'⟩ : ∃ x', x' = (j.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ := ⟨_, rfl⟩
  obtain rfl : x' = x := hx'.trans hj
  subst hx'
  obtain ⟨s, dB, cB, hs, hsp, h₁, h₂, h₃, h₄⟩ := D.exists_chart_data t hA j a ha
  exact ⟨s, dB, cB, ⟨hs, h₁, h₂, h₃, h₄⟩, hsp, exists_schemePointObject_arrow cB _ s dB h₄,
    h₁.exists_terminal_arrow⟩

/-- The projection of the special fibre agrees with the projection of the deformation space. -/
private theorem specialFibre_projection {U T C E : Scheme.{u}} {i : U ⟶ T} {π : C ⟶ U} {s : C ⟶ E}
    {e : E ⟶ 𝔸(PUnit.{u + 1}; T)}
    (h : IsPullback s (π ≫ i) e (AffineSpace.homOfVector (𝟙 T) fun _ => 0)) :
    π ≫ i = s ≫ e ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) := by
  rw [← Category.assoc, h.w, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]

/-- **The map of the zero fibre into a given bundle total space, from linear maps on étale charts.**
Same as `exists_coneMap_of_chart_maps`, for an already-chosen bundle total space `V` whose universal
section satisfies the canonical section formula. -/
theorem exists_coneMap_of_chart_maps_for_bundle {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsDeligneMumford Z.X) (hW : IsDeligneMumford W.X) (r : ℕ)
    (N : StackFiniteLocallyFreeModule W.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r N)
    (hVsec : ∀ {Y : StackInGroupoids.{u}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X N)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf W.X N) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X N)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf W.X N) f y)))
            (bundleSectionSheaf_obj W.X N))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf W.X N) f y)))
    {I : Type*} (A : I → ClosedBaseChangeChart w.left)
    (hA : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (A i).t)
    (j : ∀ i, StackInGroupoids.Hom (schemeStack (A i).u.base) W.X)
    (hj : ∀ i, ((j i).app ⟨op (A i).u.base⟩).toFunctor.obj ⟨⟨𝟙 (A i).u.base⟩⟩ = (A i).u.fiber)
    (q : ∀ i, (N.pullback (A i).u).dual.obj ⟶ (A i).immersion.conormal.obj)
    (hcov : ∀ x : Z.X.toSchPseudofunctor.CoGrothendieck, ∃ (x' : Z.X.toSchPseudofunctor.CoGrothendieck)
      (e : x' ⟶ x) (i : I), Etale e.base ∧ Surjective e.base ∧
        Nonempty (x' ⟶ schemePointObject (A i).t))
    (hq : ∀ (i i₁ : I) (p : Z.X.toSchPseudofunctor.CoGrothendieck)
      (r₁ : p ⟶ schemePointObject (A i).t) (r₂ : p ⟶ schemePointObject (A i₁).t)
      (_ : Etale r₁.base) (_ : Etale r₂.base) (u' : W.X.toSchPseudofunctor.CoGrothendieck)
      (i' : (Pseudofunctor.CoGrothendieck.map w.left).obj u' ⟶ p)
      [AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from i'.base)]
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk i')))
      (g₁ : u' ⟶ (A i).u) (g₂ : u' ⟶ (A i₁).u)
      (_ : (Pseudofunctor.CoGrothendieck.map w.left).map g₁ ≫ (A i).arrow = i' ≫ r₁)
      (_ : (Pseudofunctor.CoGrothendieck.map w.left).map g₂ ≫ (A i₁).arrow = i' ≫ r₂)
      (sq₁ : IsPullback (show u'.base ⟶ p.base from i'.base) g₁.base r₁.base (A i).immersion)
      (sq₂ : IsPullback (show u'.base ⟶ p.base from i'.base) g₂.base r₂.base (A i₁).immersion),
      (dualPullbackIsoOfIso g₁.base (N.pullback (A i).u) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₁)).inv ≫
        (Scheme.Modules.pullback g₁.base).map (q i) ≫ conormalCartesianMap sq₁ =
      (dualPullbackIsoOfIso g₂.base (N.pullback (A i₁).u) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₂)).inv ≫
        (Scheme.Modules.pullback g₂.base).map (q i₁) ≫ conormalCartesianMap sq₂) :
    ∃ (embed : StackOver.Hom (D.zero.toStackOver D.total) (bundleTotalSpace hW V)),
      embed.left.vcomp (bundleProj hW V).left = D.zeroProjection.left ∧
      ∀ i, ∃ (s : (Over.mk (A i).immersion.normalConeToBase).left ⟶
          (Scheme.IdealSheafData.deformationSpace (A i).immersion.ker).left)
        (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
          (A i).immersion.ker).left) D.total.X)
        (cB : StackInGroupoids.Hom (schemeStack (Over.mk (A i).immersion.normalConeToBase).left)
          (D.zero.toStackOver D.total).X),
        (IsCanonicalDeformationSpecialFibre (A i).immersion s ∧
        IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
          (A i).immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; (A i).T) ↘ (A i).T)))
          D.projection.left (A i).t ∧
        dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
          (A i).immersion.ker).hom ≫ AffineSpace.map PUnit.{u + 1}
            (show (A i).T ⟶ B from Z.str (((A i).t.app ⟨op (A i).T⟩).toFunctor.obj
              ⟨⟨𝟙 (A i).T⟩⟩))) ∧
        IsTwoCartesian cB (schemeStackMap (Over.mk (A i).immersion.normalConeToBase).hom)
          D.zeroProjection.left (j i) ∧
        Nonempty (@Iso ((schemeStack (Over.mk
            (A i).immersion.normalConeToBase).left).toSchPseudofunctor ⟶
            D.total.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (cB.vcomp (D.zero.inclusionOver D.total).left)
          ((schemeStackMap s).vcomp dB))) ∧
        ∃ (m : (Pseudofunctor.CoGrothendieck.map V.proj).obj
            ((Pseudofunctor.CoGrothendieck.map embed.left).obj (schemePointObject cB)) ⟶ (A i).u)
          (hm : m.base = (A i).immersion.normalConeToBase),
          (Over.isoMk (Iso.refl (Over.mk (A i).immersion.normalConeToBase).left)
              ((Category.id_comp m.base).trans hm) :
            Over.mk (A i).immersion.normalConeToBase ≅ Over.mk m.base).hom ≫
            bundleChartMorphism V m =
              normalConeToTotalSpace (A i).immersion (N.pullback (A i).u) (q i) ∧
          Nonempty (IsTerminal (CostructuredArrow.mk
            (show (Pseudofunctor.CoGrothendieck.map (embed.left.vcomp V.proj)).obj
              (schemePointObject cB) ⟶ (A i).u from m))) ∧
          ∃ (h : (Pseudofunctor.CoGrothendieck.map V.proj).obj
                ((Pseudofunctor.CoGrothendieck.map embed.left).obj
                  (schemePointObject cB)) =
              (Pseudofunctor.CoGrothendieck.map D.zeroProjection.left).obj
                (schemePointObject cB))
            (δ : (Pseudofunctor.CoGrothendieck.map
                (D.zero.inclusionOver D.total).left).obj (schemePointObject cB) ⟶
                schemePointObject dB)
            (c : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj
                (schemePointObject dB) ⟶ schemePointObject (A i).t),
            δ.base = s ∧ c.base = (Scheme.IdealSheafData.deformationSpace
              (A i).immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; (A i).T) ↘ (A i).T) ∧
            (Pseudofunctor.CoGrothendieck.map w.left).map m ≫ (A i).arrow =
              (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
                (coGrothendieckMapIso (Classical.choice D.zeroProjection_comm)).hom.app
                  (schemePointObject cB) ≫
                (Pseudofunctor.CoGrothendieck.map D.projection.left).map δ ≫ c := by
  let cell := Classical.choice D.zeroProjection_comm
  obtain ⟨θ, hθ⟩ := exists_iso_map_comp D.zeroProjection.left w.left
    (D.zero.inclusionOver D.total).left D.projection.left cell
  have hθb : ∀ z, (θ.hom.app z).base = 𝟙 _ := fun z => congrArg (fun f => f.base) (hθ z)
  have hθ_eq : ∀ z, θ.hom.app z = (coGrothendieckMapIso cell).hom.app z := fun z =>
    (hθ z).trans (coGrothendieckMapIso_hom_app cell z).symm
  have hch := fun i => exists_chart_arrows D (A i) (hA i) (j i) (hj i)
  choose s dB cB hdata hsp hδ₀ hc₀ using hch
  choose δ hδ using hδ₀
  choose c hcb hc using hc₀
  obtain ⟨par, hpar, hpar₁, hpar₂⟩ := exists_parameter_points D.parameter
  obtain ⟨pc⟩ := D.zero_isFibre.twoCell
  have := fun i => (A i).closed
  have hcone := fun i => exists_coneChart_arrow θ hθb (A i).arrow (A i).cartesian (c i)
    (δ i) (A i).immersion.normalConeToBase ((specialFibre_projection (hsp i)).trans
      (congrArg₂ (· ≫ ·) (hδ i).symm (hcb i).symm))
  choose m hm hmb using hcone
  obtain ⟨σ, hσ⟩ := exists_coneSection hZ θ hθb
    (fun k => D.zero.isClosedImmersion.exists_map_eq k) N par hpar
    (hpar₂ (D.zero.inclusionOver D.total).left (D.zero.toStackOver D.total).toBase _ ⟨pc⟩)
    (fun i => (A i).t) hA (fun i => (A i).arrow) (fun i => (A i).cartesian)
    (fun i => (schemePointObject (dB i)).fiber) c hcb hc _ (fun i => hpar₁ (dB i) _ (hdata i).2.2.1)
    s (fun i => (hdata i).1) hsp (fun i => (schemePointObject (cB i)).fiber) δ hδ m hm
    (fun i => (Category.id_comp _).trans (hmb i).symm) q hcov hq
  obtain ⟨e, he, hu⟩ := exists_map_of_bundle_section W.X hW r N V hVsec D.zeroProjection.left σ
  refine ⟨Over.homMk e ((vcomp_assoc_schemeStack e V.proj W.toBase).trans
    ((congrArg (fun k : StackInGroupoids.Hom _ W.X => k.vcomp W.toBase) he).trans
      (Over.w D.zeroProjection))), he, fun i => ⟨s i, dB i, cB i, hdata i, ?_⟩⟩
  obtain ⟨h, hy⟩ := hu (schemePointObject (cB i))
  obtain ⟨m', hm', hm'V, hm'e⟩ := exists_bundleChartMorphism_eq V e D.zeroProjection.left
    (schemePointObject (cB i)) (m i) h (A i).immersion.normalConeToBase
    ((Category.id_comp _).trans (hmb i).symm) _ (hy.trans (congrArg _ (hσ i)))
  refine ⟨m', hm', hm'V, isTerminal_vcomp_arrow e V.proj he (m i) ?_ h m' hm'e, ?_⟩
  · -- the chart of the zero fibre is the base change of the chart of the centre
    refine isTerminal_coneChart_arrow θ (A i).arrow (A i).cartesian (c i) (hc i) (δ i) ?_ (m i) (hm i)
    refine isTerminal_arrow_of_isClosedImmersion D.zero.isClosedImmersion (δ i)
      ((hδ i).symm ▸ mono_of_isPullback_zeroSection (hsp i)) fun e₁ ε => ?_
    obtain ⟨g, hg⟩ := hpar₂ (D.zero.inclusionOver D.total).left (D.zero.toStackOver D.total).toBase _ ⟨pc⟩ e₁
    obtain ⟨v, hv⟩ := exists_factor_special_fibre (A i).immersion _ (s i) (hsp i) ε.base g
      (((congrArg (ε.base ≫ ·) (hpar₁ (dB i) _ (hdata i).2.2.1)).symm.trans (hpar ε)).trans hg)
    exact ⟨v, (congrArg (v ≫ ·) (hδ i)).trans hv⟩
  · refine ⟨h, δ i, c i, hδ i, hcb i, ?_⟩
    calc
      (Pseudofunctor.CoGrothendieck.map w.left).map m' ≫ (A i).arrow =
          (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h ≫ m i) ≫ (A i).arrow := by
            rw [hm'e]
      _ = ((Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
            (Pseudofunctor.CoGrothendieck.map w.left).map (m i)) ≫ (A i).arrow := by
            rw [Functor.map_comp]
      _ = (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
            ((Pseudofunctor.CoGrothendieck.map w.left).map (m i) ≫ (A i).arrow) :=
            Category.assoc _ _ _
      _ = (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
            (θ.hom.app (schemePointObject (cB i)) ≫
              (Pseudofunctor.CoGrothendieck.map D.projection.left).map (δ i) ≫ c i) := by
            rw [hm i]
      _ = (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
            ((coGrothendieckMapIso cell).hom.app (schemePointObject (cB i)) ≫
              (Pseudofunctor.CoGrothendieck.map D.projection.left).map (δ i) ≫ c i) := by
            rw [hθ_eq (schemePointObject (cB i))]

/-- **The map of the zero fibre given by linear maps on étale charts.** Let `D` be a deformation space of
a closed immersion `w : W ⟶ Z` into a Deligne–Mumford stack and let `N` be a bundle of rank `r` on `W`.
Linear maps from the dual of `N` to the conormal sheaves of a covering family of étale charts of `w`
which agree on common étale charts give a map over `W` from the zero fibre of `D` to the total space
of `N`, which on each chart is the map from the normal cone given by the linear map. The chart of the zero fibre
is the base change of the chart of `W`. -/
theorem exists_coneMap_of_chart_maps {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsDeligneMumford Z.X) (hW : IsDeligneMumford W.X) (r : ℕ)
    (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r)
    {I : Type*} (A : I → ClosedBaseChangeChart w.left)
    (hA : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (A i).t)
    (j : ∀ i, StackInGroupoids.Hom (schemeStack (A i).u.base) W.X)
    (hj : ∀ i, ((j i).app ⟨op (A i).u.base⟩).toFunctor.obj ⟨⟨𝟙 (A i).u.base⟩⟩ = (A i).u.fiber)
    (q : ∀ i, (N.pullback (A i).u).dual.obj ⟶ (A i).immersion.conormal.obj)
    (hcov : ∀ x : Z.X.toSchPseudofunctor.CoGrothendieck, ∃ (x' : Z.X.toSchPseudofunctor.CoGrothendieck)
      (e : x' ⟶ x) (i : I), Etale e.base ∧ Surjective e.base ∧
        Nonempty (x' ⟶ schemePointObject (A i).t))
    (hq : ∀ (i i₁ : I) (p : Z.X.toSchPseudofunctor.CoGrothendieck)
      (r₁ : p ⟶ schemePointObject (A i).t) (r₂ : p ⟶ schemePointObject (A i₁).t)
      (_ : Etale r₁.base) (_ : Etale r₂.base) (u' : W.X.toSchPseudofunctor.CoGrothendieck)
      (i' : (Pseudofunctor.CoGrothendieck.map w.left).obj u' ⟶ p)
      [AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from i'.base)]
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk i')))
      (g₁ : u' ⟶ (A i).u) (g₂ : u' ⟶ (A i₁).u)
      (_ : (Pseudofunctor.CoGrothendieck.map w.left).map g₁ ≫ (A i).arrow = i' ≫ r₁)
      (_ : (Pseudofunctor.CoGrothendieck.map w.left).map g₂ ≫ (A i₁).arrow = i' ≫ r₂)
      (sq₁ : IsPullback (show u'.base ⟶ p.base from i'.base) g₁.base r₁.base (A i).immersion)
      (sq₂ : IsPullback (show u'.base ⟶ p.base from i'.base) g₂.base r₂.base (A i₁).immersion),
      (dualPullbackIsoOfIso g₁.base (N.pullback (A i).u) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₁)).inv ≫
        (Scheme.Modules.pullback g₁.base).map (q i) ≫ conormalCartesianMap sq₁ =
      (dualPullbackIsoOfIso g₂.base (N.pullback (A i₁).u) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₂)).inv ≫
        (Scheme.Modules.pullback g₂.base).map (q i₁) ≫ conormalCartesianMap sq₂) :
    ∃ (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r N)
      (embed : StackOver.Hom (D.zero.toStackOver D.total) (bundleTotalSpace hW V)),
      embed.left.vcomp (bundleProj hW V).left = D.zeroProjection.left ∧
      ∀ i, ∃ (s : (Over.mk (A i).immersion.normalConeToBase).left ⟶
          (Scheme.IdealSheafData.deformationSpace (A i).immersion.ker).left)
        (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
          (A i).immersion.ker).left) D.total.X)
        (cB : StackInGroupoids.Hom (schemeStack (Over.mk (A i).immersion.normalConeToBase).left)
          (D.zero.toStackOver D.total).X),
        (IsCanonicalDeformationSpecialFibre (A i).immersion s ∧
        IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
          (A i).immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; (A i).T) ↘ (A i).T)))
          D.projection.left (A i).t ∧
        dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
          (A i).immersion.ker).hom ≫ AffineSpace.map PUnit.{u + 1}
            (show (A i).T ⟶ B from Z.str (((A i).t.app ⟨op (A i).T⟩).toFunctor.obj
              ⟨⟨𝟙 (A i).T⟩⟩))) ∧
        IsTwoCartesian cB (schemeStackMap (Over.mk (A i).immersion.normalConeToBase).hom)
          D.zeroProjection.left (j i) ∧
        Nonempty (@Iso ((schemeStack (Over.mk
            (A i).immersion.normalConeToBase).left).toSchPseudofunctor ⟶
            D.total.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (cB.vcomp (D.zero.inclusionOver D.total).left)
          ((schemeStackMap s).vcomp dB))) ∧
        ∃ (m : (Pseudofunctor.CoGrothendieck.map V.proj).obj
            ((Pseudofunctor.CoGrothendieck.map embed.left).obj (schemePointObject cB)) ⟶ (A i).u)
          (hm : m.base = (A i).immersion.normalConeToBase),
          (Over.isoMk (Iso.refl (Over.mk (A i).immersion.normalConeToBase).left)
              ((Category.id_comp m.base).trans hm) :
            Over.mk (A i).immersion.normalConeToBase ≅ Over.mk m.base).hom ≫
            bundleChartMorphism V m =
              normalConeToTotalSpace (A i).immersion (N.pullback (A i).u) (q i) ∧
          Nonempty (IsTerminal (CostructuredArrow.mk
            (show (Pseudofunctor.CoGrothendieck.map (embed.left.vcomp V.proj)).obj
              (schemePointObject cB) ⟶ (A i).u from m))) ∧
          ∃ (h : (Pseudofunctor.CoGrothendieck.map V.proj).obj
                ((Pseudofunctor.CoGrothendieck.map embed.left).obj
                  (schemePointObject cB)) =
              (Pseudofunctor.CoGrothendieck.map D.zeroProjection.left).obj
                (schemePointObject cB))
            (δ : (Pseudofunctor.CoGrothendieck.map
                (D.zero.inclusionOver D.total).left).obj (schemePointObject cB) ⟶
                schemePointObject dB)
            (c : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj
                (schemePointObject dB) ⟶ schemePointObject (A i).t),
            δ.base = s ∧ c.base = (Scheme.IdealSheafData.deformationSpace
              (A i).immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; (A i).T) ↘ (A i).T) ∧
            (Pseudofunctor.CoGrothendieck.map w.left).map m ≫ (A i).arrow =
              (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
                (coGrothendieckMapIso (Classical.choice D.zeroProjection_comm)).hom.app
                  (schemePointObject cB) ≫
                (Pseudofunctor.CoGrothendieck.map D.projection.left).map δ ≫ c := by
  obtain ⟨V, hV⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec W.X hW r N hN
  obtain ⟨embed, he, hch⟩ :=
    exists_coneMap_of_chart_maps_for_bundle D hZ hW r N V hV A hA j hj q hcov hq
  exact ⟨V, embed, he, hch⟩

end HodgeAtoms.Stack
