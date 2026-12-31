module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.conormal_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.bundle_charts
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.normal_cone_to_total_space_iso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- **The normal cone of a transverse base change.** If a regular closed immersion `i` of codimension `d`
stays regular of codimension `d` after base change along `g`, the normal cone of the base change is the
whole pulled back normal bundle: the embedding of the cone in the bundle is an equivalence. -/
theorem RefinedGysinGeometry.embed_isFiberwiseEquiv_of_regular {B : Scheme.{u}} {Y' Y Z : StackOver B}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi' : IsStackRegularClosedImmersionOfCodimension d (StackOver.twoFibreProductFst g i).left) :
    F.embed.left.IsFiberwiseEquiv := by
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 ?_
  obtain ⟨⟨T_Y, t_Y, hY₁, -, U_Y, i_Y, hiY, j_Y, sqY, T_Z, t_Z, hZ₁, hZ₂, U_Z, i_Z, hiZ, j_Z, sqZ, r, h, sq,
    c₁, c₂⟩, hch⟩ := F.chartConormalCompatibility
  obtain ⟨κ, -, hκ⟩ := hch T_Y t_Y hY₁ U_Y i_Y j_Y sqY
  obtain ⟨a_h, ha_h, s_Z, a_Z, c_Z, -, -, -, -, -, a_m, ha_m, hm⟩ :=
    hκ T_Z t_Z hZ₁ U_Z i_Z j_Z sqZ r h sq c₁ c₂
  have hrY : i_Y.IsRegularImmersion d :=
    isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale hi t_Y.left hY₁ i_Y j_Y sqY
  have hrZ : i_Z.IsRegularImmersion d :=
    isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale hi' t_Z.left hZ₁ i_Z j_Z sqZ
  have : IsIso (conormalCartesianMap sq) := isIso_conormalCartesianMap_of_isRegularImmersion hrY hrZ sq
  refine isEquivalence_of_closed_of_bundle_charts F.bundle F.embed.left F.embedClosed fun x => ?_
  obtain ⟨x', p, hp, hs, ⟨k⟩⟩ := exists_etale_cover_to_atlas (Z := StackOver.twoFibreProduct g i) j_Z
    (isRepresentableWith_fst_of_isTwoCartesian sqZ hZ₁)
    (isRepresentableWith_fst_of_isTwoCartesian sqZ hZ₂) x
  refine ⟨x', p, hp, hs, _, k,
    ⟨_, (c_Z.app ⟨op (Over.mk i_Z.normalConeToBase).left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩, a_m,
    bundleChartMorphism F.bundle a_m, ?_, (bundleChartMorphism_eq_iff F.bundle a_m _).1 rfl⟩
  let uY : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
    ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
  let E := F.baseNormalModule.pullback uY
  let dual := (Scheme.Modules.pullbackCongr ha_h.symm).app E.dual.obj ≪≫
    dualPullbackIsoOfIso a_h.base E _ (stackFiniteLocallyFree_trans F.baseNormalModule a_h)
  let q := dual.symm ≪≫ (Scheme.Modules.pullback h).mapIso κ ≪≫ asIso (conormalCartesianMap sq)
  have hl := congrArg Over.Hom.left (hm.trans (normalConeToTotalSpace_eq_degreeOneOfIso i_Z _ q.hom))
  have hl' := (Category.id_comp _).symm.trans hl
  have hq : IsIso (normalConeToTotalSpace i_Z _ q.hom) := isIso_normalConeToTotalSpace i_Z hrZ _ q.hom
  exact (congrArg (fun f => IsIso f) hl').mpr
    (@Functor.map_isIso _ _ _ _ _ _ (Over.forget U_Z) _ hq)

end HodgeAtoms.Stack
