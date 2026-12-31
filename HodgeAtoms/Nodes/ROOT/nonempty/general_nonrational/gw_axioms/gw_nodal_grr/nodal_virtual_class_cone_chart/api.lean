module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.normal_cone_to_total_space_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_conormal_cartesian_iso

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On a nodal chart the degree-one map defining the refined cone embedding is an
isomorphism on conormals, even if the pulled-back centre is not regularly immersed. -/
theorem RefinedGysinGeometry.exists_nodalConeChart {B : Scheme.{u}}
    {Y' Y Z : StackOver B} {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (G : RefinedGysinGeometry i g 2 hW) (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left)
    (T_Y : Over B) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
    (etY : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
    (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
    (cartY : IsTwoCartesian j_Y (schemeStackMap i_Y) i.left t_Y.left)
    (T_Z : Over B) (t_Z : StackOver.Hom (schemeOverStack T_Z) Z)
    (etZ : IsRepresentableWith (HoldsViaSome @Etale) t_Z.left)
    (U_Z : Scheme.{u}) (i_Z : U_Z ⟶ T_Z.left) [AlgebraicGeometry.IsClosedImmersion i_Z]
    (j_Z : StackInGroupoids.Hom (schemeStack U_Z) (StackOver.twoFibreProduct g i).X)
    (cartZ : IsTwoCartesian j_Z (schemeStackMap i_Z)
      (StackOver.twoFibreProductFst g i).left t_Z.left)
    (r : T_Z.left ⟶ T_Y.left) (h : U_Z ⟶ U_Y) (sq : IsPullback i_Z h r i_Y)
    (compatT :
      let f : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
        (schemeStackMap r).vcomp t_Y.left
      let f' : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
        t_Z.left.vcomp g.left
      Nonempty (f ≅ f'))
    (compatU :
      let f : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        (schemeStackMap h).vcomp j_Y
      let f' : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        j_Z.vcomp (StackOver.twoFibreProductSnd g i).left
      Nonempty (f ≅ f'))
    {R : Type u} [CommRing R] [T_Z.left.Over (Spec (.of R))]
    (hn : AtWorstNodalOfRelativeDimensionOne (T_Z.left ↘ Spec (.of R)))
    (hk : letI := hn.syntomic; i_Z.ker = T_Z.left.singularLocus R) :
    let u_Z : Pseudofunctor.CoGrothendieck (StackOver.twoFibreProduct g i).X.toSchPseudofunctor :=
      ⟨U_Z, (j_Z.app ⟨op U_Z⟩).toFunctor.obj ⟨⟨𝟙 U_Z⟩⟩⟩
    let E_Z := (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left
      G.baseNormalModule).pullback u_Z
    let C_Z := (Over.mk i_Z.normalConeToBase)
    let d_Z := Scheme.IdealSheafData.deformationSpace i_Z.ker
    ∃ (s_Z : C_Z.left ⟶ d_Z.left)
      (a_Z : StackInGroupoids.Hom (schemeStack d_Z.left) G.deformation.total.X)
      (c_Z : StackInGroupoids.Hom (schemeStack C_Z.left)
        (G.deformation.zero.toStackOver G.deformation.total).X),
      IsCanonicalDeformationSpecialFibre i_Z s_Z ∧
      IsTwoCartesian a_Z
        (schemeStackMap (d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left)))
        G.deformation.projection.left t_Z.left ∧
      a_Z.vcomp G.deformation.parameter =
        schemeStackMap (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom) ∧
      IsTwoCartesian c_Z (schemeStackMap C_Z.hom)
        G.deformation.zeroProjection.left j_Z ∧
      (let f : (schemeStack C_Z.left).toSchPseudofunctor ⟶
           G.deformation.total.X.toSchPseudofunctor :=
         c_Z.vcomp (G.deformation.zero.inclusionOver G.deformation.total).left
       let f' : (schemeStack C_Z.left).toSchPseudofunctor ⟶
           G.deformation.total.X.toSchPseudofunctor :=
         (schemeStackMap s_Z).vcomp a_Z
       Nonempty (f ≅ f')) ∧
      let y_Z : Pseudofunctor.CoGrothendieck G.bundle.total.toSchPseudofunctor :=
        ⟨C_Z.left, ((c_Z.vcomp G.embed.left).app ⟨op C_Z.left⟩).toFunctor.obj ⟨⟨𝟙 C_Z.left⟩⟩⟩
      ∃ (a_m : (Pseudofunctor.CoGrothendieck.map G.bundle.proj).obj y_Z ⟶ u_Z)
        (ha_m : a_m.base = C_Z.hom) (q : E_Z.dual.obj ≅ i_Z.conormal.obj),
        (Over.isoMk (Iso.refl C_Z.left) ((Category.id_comp a_m.base).trans ha_m) :
          C_Z ≅ Over.mk a_m.base).hom ≫
          bundleChartMorphism G.bundle a_m = normalConeToTotalSpace i_Z E_Z q.hom := by
  have hreg := isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale
    hi t_Y.left etY i_Y j_Y cartY
  haveI hcon := isIso_conormalCartesianMap_of_nodal_singularLocus hn hreg hk sq
  obtain ⟨κ, _, test⟩ := G.chartConormalCompatibility.2 T_Y t_Y etY U_Y i_Y j_Y cartY
  obtain ⟨a, ha, s, b, c, hs, hb, hp, hc, hinc, m, hm, hmap⟩ :=
    test T_Z t_Z etZ U_Z i_Z j_Z cartZ r h sq compatT compatU
  let uY : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
    ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
  let E := G.baseNormalModule.pullback uY
  let tr := stackFiniteLocallyFree_trans G.baseNormalModule a
  let dual := (Scheme.Modules.pullbackCongr ha.symm).app E.dual.obj ≪≫
    dualPullbackIsoOfIso a.base E _ tr
  let q := dual.symm ≪≫ (Scheme.Modules.pullback h).mapIso κ ≪≫ asIso (conormalCartesianMap sq)
  refine ⟨s, b, c, hs, hb, hp, hc, hinc, m, hm, q, ?_⟩
  exact hmap.trans (normalConeToTotalSpace_eq_degreeOneOfIso i_Z _ q.hom)

end HodgeAtoms.Stack
