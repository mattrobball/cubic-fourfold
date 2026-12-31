module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.canonical_special_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_morphism
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Chart data for a compatible Z-chart of a deformation space of the pulled-back closed
immersion `W = Z ×_Y Y' → Z`: for a pair of charts `(T_Z, U_Z)` over `(T_Y, U_Y)` with a
compatible identification of the `Y'`-valued charts, there are the arrow `a_h` over `h`, the
canonical special-fibre and deformation charts `s_Z, a_Z, c_Z`, with the parameter equation and
the special-fibre inclusion relation. -/
theorem exists_coneEmbedding_zChartData
    {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (deformation : StackDeformationSpace (StackOver.twoFibreProductFst g i))
    (T_Y : Over (Spec (CommRingCat.of K)))
    (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
    (T_Z : Over (Spec (CommRingCat.of K)))
    (t_Z : StackOver.Hom (schemeOverStack T_Z) Z)
    (ht_Z : IsRepresentableWith (HoldsViaSome @Etale) t_Z.left)
    (U_Z : Scheme.{u}) (i_Z : U_Z ⟶ T_Z.left) [AlgebraicGeometry.IsClosedImmersion i_Z]
    (j_Z : StackInGroupoids.Hom (schemeStack U_Z) (StackOver.twoFibreProduct g i).X)
    (hcart_Z : IsTwoCartesian j_Z (schemeStackMap i_Z)
      (StackOver.twoFibreProductFst g i).left t_Z.left)
    (r : T_Z.left ⟶ T_Y.left) (h : U_Z ⟶ U_Y) (sq : IsPullback i_Z h r i_Y)
    (hUZ :
      let f : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        (schemeStackMap h).vcomp j_Y
      let f' : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        j_Z.vcomp (StackOver.twoFibreProductSnd g i).left
      Nonempty (f ≅ f')) :
    let u_Y : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
      ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
    let u_Z : Pseudofunctor.CoGrothendieck (StackOver.twoFibreProduct g i).X.toSchPseudofunctor :=
      ⟨U_Z, (j_Z.app ⟨op U_Z⟩).toFunctor.obj ⟨⟨𝟙 U_Z⟩⟩⟩
    let C_Z := (Over.mk i_Z.normalConeToBase)
    let d_Z := Scheme.IdealSheafData.deformationSpace i_Z.ker
    ∃ (a_h : (Pseudofunctor.CoGrothendieck.map
        (StackOver.twoFibreProductSnd g i).left).obj u_Z ⟶ u_Y)
      (_ : a_h.base = h)
      (s_Z : C_Z.left ⟶ d_Z.left)
      (a_Z : StackInGroupoids.Hom (schemeStack d_Z.left) deformation.total.X)
      (c_Z : StackInGroupoids.Hom (schemeStack C_Z.left)
        (deformation.zero.toStackOver deformation.total).X),
      IsCanonicalDeformationSpecialFibre i_Z s_Z ∧
      IsTwoCartesian a_Z
        (schemeStackMap (d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left)))
        deformation.projection.left t_Z.left ∧
      a_Z.vcomp deformation.parameter =
        schemeStackMap (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom) ∧
      IsTwoCartesian c_Z (schemeStackMap C_Z.hom)
        deformation.zeroProjection.left j_Z ∧
      (let f : (schemeStack C_Z.left).toSchPseudofunctor ⟶
           deformation.total.X.toSchPseudofunctor :=
         c_Z.vcomp (deformation.zero.inclusionOver deformation.total).left
       let f' : (schemeStack C_Z.left).toSchPseudofunctor ⟶
           deformation.total.X.toSchPseudofunctor :=
         (schemeStackMap s_Z).vcomp a_Z
       Nonempty (f ≅ f')) := by
  obtain ⟨δ, hδ⟩ := exists_schemePointObject_arrow j_Z
    (StackOver.twoFibreProductSnd g i).left h j_Y (by
      obtain ⟨e⟩ := hUZ
      exact ⟨e.symm⟩)
  subst h
  obtain ⟨c_arr, hc_arr, hc_term⟩ := IsTwoCartesian.exists_terminal_arrow hcart_Z
  subst i_Z
  obtain ⟨s_Z, a_Z, c_Z, hs_Z, hsp_Z, hcart_aZ, hparam_Z0, hcart_cZ, hincl_Z⟩ :=
    deformation.exists_chart_data t_Z.left ht_Z j_Z c_arr hc_term
  have hstrZ : Z.str (((Over.Hom.left t_Z).app { as := op T_Z.left }).toFunctor.obj
      { down := { as := (𝟙 T_Z.left : T_Z.left ⟶ T_Z.left) } }) = T_Z.hom := by
    have hw : t_Z.left.vcomp Z.toBase = schemeStackMap T_Z.hom := Over.w t_Z
    have happ := congrArg (fun k : (schemeStack T_Z.left).toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor =>
        pt (yoneda.obj (Spec (CommRingCat.of K))) ((k.app ⟨op T_Z.left⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T_Z.left ⟶ T_Z.left)) from ⟨⟨𝟙 T_Z.left⟩⟩))) hw
    refine happ.trans ?_
    rw [schemeStackMap_def]
    exact Category.id_comp T_Z.hom
  have hparam_Z : a_Z.vcomp deformation.parameter =
      schemeStackMap ((Scheme.IdealSheafData.deformationSpace c_arr.base.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} T_Z.hom) := by
    rw [hparam_Z0]
    exact congrArg schemeStackMap (congrArg
      (fun f : T_Z.left ⟶ Spec (CommRingCat.of K) =>
        (Scheme.IdealSheafData.deformationSpace c_arr.base.ker).hom ≫
          AffineSpace.map PUnit.{u + 1} f) hstrZ)
  exact ⟨δ, rfl, s_Z, a_Z, c_Z, hs_Z, hcart_aZ, hparam_Z, hcart_cZ, hincl_Z⟩

end HodgeAtoms.Stack

