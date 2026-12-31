module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The underlying algebraic space of the chart over `D` cut out of `p₀` by an open
immersion `ι : D ⟶ U₀` is the algebraic space of the scheme `D`. -/
theorem atlasOpenChart_V {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι) :
    (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V = AlgSpace.ofScheme.obj D := by
  rfl

/-- The full atlas chart over `U₀` (cut out by the identity open immersion) maps to the
chart object whose underlying algebraic space is `U₀` and whose structural morphism
is `p₀`, by the identity algebraic-space morphism. -/
def atlasOpenChart_id_hom {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀) :
    atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance) ⟶
      { V := AlgSpace.ofScheme.obj U₀, v := p₀, isEtale := hEt₀ } := by
  simp only [atlasOpenChart]
  refine ⟨𝟙 _, ?_⟩
  simp only [Functor.map_id]
  exact Iso.refl _

/-- The presheaf morphism induced by the structural morphism of the chart over `D`, followed
by a morphism `π` to a discrete presheaf, is the composite of `ι` with the presheaf morphism
induced by `p₀` followed by `π`, transported along the identification of the chart with `D`. -/
theorem atlasOpenChart_homOfStrongTrans_vcomp {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    {M : AlgSpace.{u}}
    (π : StackInGroupoids.Hom Y (ofAlgSpace M)) :
    homOfStrongTrans ((atlasOpenChart U₀ p₀ hEt₀ D ι hι).v.vcomp π) =
      eqToHom (by
        rw [atlasOpenChart_V U₀ p₀ hEt₀ D ι hι]
        exact AlgSpace.ofScheme_obj_obj D) ≫
        (yoneda.map ι ≫ homOfStrongTrans (p₀.vcomp π)) := by
  rfl

/-- A morphism from the functor of points of a scheme `S` to the chart over `D` cut out of
`p₀` by an open immersion `ι : D ⟶ U₀` comes from a morphism of schemes `S ⟶ D`. -/
theorem atlasOpenChart_schemeMap {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    {S : Scheme.{u}} (ψ : (AlgSpace.ofScheme.obj S).obj ⟶
      (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj) :
    ∃ π : S ⟶ D, ObjectProperty.homMk ψ =
      AlgSpace.ofScheme.map π ≫ eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ D ι hι).symm := by
  refine ⟨yoneda.preimage ψ, ?_⟩
  apply ObjectProperty.hom_ext
  change ψ = (AlgSpace.ofScheme.map (yoneda.preimage ψ)).hom
  rw [AlgSpace.ofScheme_map_hom]
  exact (yoneda.map_preimage ψ).symm

/-- The morphism of the small étale site between two atlas charts induced by a morphism of
schemes over `U₀`. -/
def atlasOpenChartHom {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    {D' D : Scheme.{u}} {ι' : D' ⟶ U₀} {hι' : IsOpenImmersion ι'}
    {ι : D ⟶ U₀} {hι : IsOpenImmersion ι} (π : D' ⟶ D) (hπ : π ≫ ι = ι') :
    atlasOpenChart U₀ p₀ hEt₀ D' ι' hι' ⟶ atlasOpenChart U₀ p₀ hEt₀ D ι hι where
  φ := eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ D' ι' hι') ≫ AlgSpace.ofScheme.map π ≫
    eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ D ι hι).symm
  iso := by
    change @Iso (Pseudofunctor.ofPresheaf (yoneda.obj D') ⟶
        Y.toSchPseudofunctor) _
      ((ofPresheafHom (yoneda.map ι')).vcomp
        (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
          Y.toSchPseudofunctor from p₀))
      (Pseudofunctor.ofPresheafMap (yoneda.map π) ≫
        ((ofPresheafHom (yoneda.map ι)).vcomp
          (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
            Y.toSchPseudofunctor from p₀)))
    rw [← hπ, Functor.map_comp]
    have key : Pseudofunctor.ofPresheafMap (yoneda.map π ≫ yoneda.map ι) ≫
        (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
          Y.toSchPseudofunctor from p₀) ≅
        (Pseudofunctor.ofPresheafMap (yoneda.map π)).vcomp
          (Pseudofunctor.ofPresheafMap (yoneda.map ι)) ≫
          (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
            Y.toSchPseudofunctor from p₀) :=
      { hom := Pseudofunctor.StrongTrans.whiskerRight
          (Pseudofunctor.ofPresheafMapComp (yoneda.map π) (yoneda.map ι)).hom _
        inv := Pseudofunctor.StrongTrans.whiskerRight
          (Pseudofunctor.ofPresheafMapComp (yoneda.map π) (yoneda.map ι)).inv _
        hom_inv_id := by
          show ((Pseudofunctor.ofPresheafMapComp (yoneda.map π) (yoneda.map ι)).hom ▷
              (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
                Y.toSchPseudofunctor from p₀)) ≫
            ((Pseudofunctor.ofPresheafMapComp (yoneda.map π) (yoneda.map ι)).inv ▷
              (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
                Y.toSchPseudofunctor from p₀)) = 𝟙 _
          erw [← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight]
        inv_hom_id := by
          show ((Pseudofunctor.ofPresheafMapComp (yoneda.map π) (yoneda.map ι)).inv ▷
              (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
                Y.toSchPseudofunctor from p₀)) ≫
            ((Pseudofunctor.ofPresheafMapComp (yoneda.map π) (yoneda.map ι)).hom ▷
              (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
                Y.toSchPseudofunctor from p₀)) = 𝟙 _
          erw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight] }
    refine key.trans ?_
    exact Pseudofunctor.StrongTrans.associator _ _ _

/-- The underlying algebraic-space morphism of a morphism between two atlas charts is the
morphism of schemes between them, transported along the identifications of the underlying
algebraic spaces of the charts with those of the schemes. -/
theorem atlasOpenChartHom_φ {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    {D' D : Scheme.{u}} {ι' : D' ⟶ U₀} {hι' : IsOpenImmersion ι'}
    {ι : D ⟶ U₀} {hι : IsOpenImmersion ι} (π : D' ⟶ D) (hπ : π ≫ ι = ι') :
    EtaleSiteHom.φ (atlasOpenChartHom U₀ p₀ hEt₀ π hπ) =
      eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ D' ι' hι') ≫ AlgSpace.ofScheme.map π ≫
        eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ D ι hι).symm := by
  rfl

/-- If a morphism `m` from a chart `Z_S` to the full chart over `U₀` factors through the
chart morphism `c : chart_D ⟶ chart_{U₀}` along an algebraic-space morphism `πalg` to
`chart_D`, then `πalg` underlies a morphism `Z_S ⟶ chart_D` of the small étale site. -/
theorem atlasOpenChart_exists_hom_of_factors {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    {D : Scheme.{u}} {ι : D ⟶ U₀} {hι : IsOpenImmersion ι}
    (Z_S : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (πalg : Z_S.V ⟶ (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V)
    (m : Z_S ⟶ atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance))
    (c : atlasOpenChart U₀ p₀ hEt₀ D ι hι ⟶
      atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance))
    (hfactor : EtaleSiteHom.φ m = πalg ≫ EtaleSiteHom.φ c) :
    ∃ f : Z_S ⟶ atlasOpenChart U₀ p₀ hEt₀ D ι hι, EtaleSiteHom.φ f = πalg := by
  refine ⟨⟨πalg, ?_⟩, rfl⟩
  have hcomp : (EtaleSiteHom.φ m).hom = πalg.hom ≫ (EtaleSiteHom.φ c).hom := by
    rw [hfactor]
    rfl
  refine m.iso.trans ?_
  rw [hcomp]
  refine (Bicategory.whiskerRightIso
    (Pseudofunctor.ofPresheafMapComp πalg.hom (EtaleSiteHom.φ c).hom) _).trans ?_
  refine (Bicategory.associator _ _ _).trans ?_
  exact Bicategory.whiskerLeftIso _ c.iso.symm

/-- Representability of an atlas open chart's structural morphism is representability
of its composite definition: the morphism induced by `ι` composed with `p₀`. -/
theorem atlasOpenChart_v_isRepresentableWith_iff {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    {P : BaseHomProperty.{u}} :
    IsRepresentableWith P (atlasOpenChart U₀ p₀ hEt₀ D ι hι).v ↔
      IsRepresentableWith P ((ofPresheafHom (yoneda.map ι)).vcomp
        (show (ofAlgSpace
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
            Y.toSchPseudofunctor from p₀)) := by
  rw [atlasOpenChart]
  exact Iff.rfl

/-- An isomorphism between the composites to `Y` of two scheme morphisms `a b : T ⟶ D`
gives an element of the fibre product presheaf of the atlas chart with itself at `T`,
with first and second components `a` and `b`. -/
theorem atlasOpenChart_chartFibreElement {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    {T : Scheme.{u}} (a b : T ⟶ D)
    (θ : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp
        (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
          Y.toSchPseudofunctor from p₀))
      ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp
        (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
          Y.toSchPseudofunctor from p₀))) :
    ∃ p : (chartFibrePresheaf (atlasOpenChart U₀ p₀ hEt₀ D ι hι)
        (atlasOpenChart U₀ p₀ hEt₀ D ι hι)).obj (op T),
      p.fst.as = cast (show (AlgSpace.ofScheme.obj D).obj.obj (op T) =
          (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.obj (op T) from by
          rw [atlasOpenChart_V U₀ p₀ hEt₀ D ι hι])
        ((AlgSpace.ofScheme.map a).hom.app (op T) (𝟙 T)) ∧
      p.snd.as = cast (show (AlgSpace.ofScheme.obj D).obj.obj (op T) =
          (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.obj (op T) from by
          rw [atlasOpenChart_V U₀ p₀ hEt₀ D ι hι])
        ((AlgSpace.ofScheme.map b).hom.app (op T) (𝟙 T)) := by
  haveI := TauCeti.AlgebraicGeometry.StackInGroupoids.isGroupoid_obj Y ⟨op T⟩
  haveI : IsIso ((θ.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T)))) :=
    IsGroupoid.all_isIso _
  have hcast : (AlgSpace.ofScheme.obj D).obj.obj (op T) =
      (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.obj (op T) := by
    rw [atlasOpenChart_V U₀ p₀ hEt₀ D ι hι]
  have hEA : ((atlasOpenChart U₀ p₀ hEt₀ D ι hι).v.app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (cast hcast
          ((AlgSpace.ofScheme.map a).hom.app (op T) (𝟙 T))))) =
      (((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp
        (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
          Y.toSchPseudofunctor from p₀)).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))) := by
    cases hcast
    rfl
  have hEB : ((atlasOpenChart U₀ p₀ hEt₀ D ι hι).v.app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (cast hcast
          ((AlgSpace.ofScheme.map b).hom.app (op T) (𝟙 T))))) =
      (((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp
        (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
          Y.toSchPseudofunctor from p₀)).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))) := by
    cases hcast
    rfl
  refine ⟨⟨Discrete.mk (cast hcast ((AlgSpace.ofScheme.map a).hom.app (op T) (𝟙 T))),
    Discrete.mk (cast hcast ((AlgSpace.ofScheme.map b).hom.app (op T) (𝟙 T))),
    eqToIso hEA ≪≫ asIso ((θ.app ⟨op T⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 T)))) ≪≫ (eqToIso hEB).symm⟩, ?_, ?_⟩
  · rfl
  · rfl

attribute [local instance] CategoryTheory.uliftCategory

/-- The morphism of schemes underlying a scheme point of the atlas open chart over `D`: a
point of the chart with test scheme `T` is a morphism `T ⟶ D`. -/
def atlasOpenChartPointSchemeMap {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    (j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements) : j.1.unop ⟶ D :=
  j.2

/-- The underlying scheme morphism of a chart point is compatible with morphisms of chart
points: along `g : j ⟶ j'` it precomposes with the underlying morphism of schemes. -/
theorem atlasOpenChartPointSchemeMap_comp {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    {j j' : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements} (g : j ⟶ j') :
    atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j' =
      g.1.unop ≫ atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j :=
  g.2.symm

/-- The morphism in the big site of `Y` from the test-scheme object of a chart point to the
atlas point over `U₀`, induced by the underlying morphism of schemes to `D` followed by
`ι`. -/
def atlasOpenChartPointHom {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    (j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements) :
    etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j ⟶ schemePointObject p₀ where
  base := atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j ≫ ι
  fiber := by
    let q : (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
        U₀)).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor := p₀
    exact (q.naturality
      (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j ≫ ι).op.toLoc).hom.toNatTrans.app
        (ULift.up.{u + 1, u} (Discrete.mk (𝟙 U₀)))

/-- The base of the chart point morphism is the underlying morphism to `D` composed with
`ι`. -/
theorem atlasOpenChartPointHom_base {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    (j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements) :
    (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j).base =
      atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j ≫ ι := by
  rfl

/-- The chart point morphisms are compatible along morphisms of chart points: the morphism
at `j'` is the morphism at `j` precomposed with the big-site arrow induced by
`g : j ⟶ j'`. -/
theorem atlasOpenChartPointHom_comp {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    {j j' : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements} (g : j ⟶ j') :
    atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j' =
      etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g ≫
        atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j := by
  let q : (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor ⟶
      Y.toSchPseudofunctor := p₀
  let p0 : (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.CoGrothendieck :=
    ⟨U₀, ULift.up.{u + 1, u} (Discrete.mk (𝟙 U₀))⟩
  let src : (ofAlgSpace (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V).toSchPseudofunctor.CoGrothendieck :=
    ⟨j'.1.unop, ULift.up.{u + 1, u} (Discrete.mk j'.2)⟩
  let tgt : (ofAlgSpace (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V).toSchPseudofunctor.CoGrothendieck :=
    ⟨j.1.unop, ULift.up.{u + 1, u} (Discrete.mk j.2)⟩
  let f : src ⟶ tgt := ⟨g.1.unop, homOfEq (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj g.2.symm⟩
  let pk : (k : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements) →
      (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.CoGrothendieck :=
    fun k => (Pseudofunctor.CoGrothendieck.map (ofPresheafHom (yoneda.map ι))).obj
      ⟨k.1.unop, ULift.up.{u + 1, u} (Discrete.mk k.2)⟩
  let bg : pk j' ⟶ pk j :=
    (Pseudofunctor.CoGrothendieck.map (ofPresheafHom (yoneda.map ι))).map f
  let ak : (k : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements) → pk k ⟶ p0 :=
    fun k => ⟨atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι k ≫ ι, 𝟙 _⟩
  have hcompP : ak j' = bg ≫ ak j := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · change atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j' ≫ ι =
        g.1.unop ≫ (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j ≫ ι)
      rw [atlasOpenChartPointSchemeMap_comp U₀ p₀ hEt₀ D ι hι g, Category.assoc]
    · exact Subsingleton.elim _ _
  have hak : ∀ k, (Pseudofunctor.CoGrothendieck.map q).map (ak k) =
      atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι k := by
    intro k
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine (congrArg (· ≫ _) ((q.app { as := op (pk k).base }).toFunctor.map_id (pk k).fiber)).trans ?_
    refine (Category.id_comp _).trans ?_
    exact (Category.comp_id _).symm
  have hbg : (Pseudofunctor.CoGrothendieck.map q).map bg =
      etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g := by
    let r : (ofAlgSpace (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V).toSchPseudofunctor ⟶
        (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor :=
      ofPresheafHom (yoneda.map ι)
    have h := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq r q).symm f
    erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at h
    exact h
  exact (hak j').symm.trans ((congrArg (Pseudofunctor.CoGrothendieck.map q).map hcompP).trans
    ((Functor.map_comp _ bg (ak j)).trans (by rw [hbg, hak j]; rfl)))

theorem zariskiRestrictionSiteFunctor_obj_atlasOpenChart {Y : StackInGroupoids.{u}}
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) (V : U.Opens) :
    (zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha).obj V =
      atlasOpenChart U a ha V V.ι inferInstance := by
  rfl

end HodgeAtoms.Stack
