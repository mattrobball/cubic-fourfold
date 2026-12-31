module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_embedding.normalConeDegreeOneOfIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u





/-- Chart-level conormal and graded-algebra compatibility for a refined Gysin diagram: there exist
compatible étale surjective scheme charts of `Y` and `Z` over `B` pulling back `i` and `p₁` to a
Cartesian square of closed immersions of schemes (so the chart tests are covering, not vacuous);
and on every étale chart of `Y` where `i` pulls back to `i_Y : U_Y ⟶ T_Y`, the dual of
`baseNormalModule` identifies with `Scheme.Hom.conormal i_Y` so that `baseNormalToCone` matches the
canonical degree-one isomorphism `i_Y.normalCone ≅ totalSpaceScheme U_Y (E₀|_{U_Y})` (the degree-one maps
are the sealed `normalConeDegreeOneOfIso` applied to the gluing isomorphism
`HodgeAtoms.normalConeAmbientGluingIso`, whose first pullback projection is the canonical comparison
`HodgeAtoms.normalConeAmbientComparison` and which satisfies `normalConeDegreeOneOfIso_spec`), while on
every compatible étale chart of `Z` forming a Cartesian square `(r, h)` with `i_Y`, the cone
embedding `embed` agrees with the relative-spectrum morphism induced by `conormalCartesianMap`. -/
def IsConormalChartCompatible {B : Scheme.{u}} {Y' Y Z : StackOver B}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) {d : ℕ}
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (deformation : StackDeformationSpace (StackOver.twoFibreProductFst g i))
    (baseDeformation : StackDeformationSpace i)
    (baseCentreDM : IsDeligneMumford Y'.X)
    (baseNormalModule : StackFiniteLocallyFreeModule Y'.X)
    (baseBundle : AlgebraicVectorBundleTotalSpaceZeroSection Y'.X baseCentreDM d baseNormalModule)
    (baseNormalToCone : StackOver.Hom (bundleTotalSpace baseCentreDM baseBundle)
      (baseDeformation.zero.toStackOver baseDeformation.total))
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection
      (StackOver.twoFibreProduct g i).X hW.1 d
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left baseNormalModule))
    (embed : StackOver.Hom (deformation.zero.toStackOver deformation.total)
      (bundleTotalSpace hW.1 bundle)) : Prop :=
  (∃ (T_Y : Over B) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
     (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
     (_ : IsRepresentableWith (HoldsViaSome @Surjective) t_Y.left)
     (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) (_ : AlgebraicGeometry.IsClosedImmersion i_Y)
     (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
     (_ : IsTwoCartesian j_Y (schemeStackMap i_Y) i.left t_Y.left)
     (T_Z : Over B) (t_Z : StackOver.Hom (schemeOverStack T_Z) Z)
     (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Z.left)
     (_ : IsRepresentableWith (HoldsViaSome @Surjective) t_Z.left)
     (U_Z : Scheme.{u}) (i_Z : U_Z ⟶ T_Z.left) (_ : AlgebraicGeometry.IsClosedImmersion i_Z)
     (j_Z : StackInGroupoids.Hom (schemeStack U_Z) (StackOver.twoFibreProduct g i).X)
     (_ : IsTwoCartesian j_Z (schemeStackMap i_Z)
       (StackOver.twoFibreProductFst g i).left t_Z.left)
     (r : T_Z.left ⟶ T_Y.left) (h : U_Z ⟶ U_Y) (_ : IsPullback i_Z h r i_Y),
     (let f : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
        (schemeStackMap r).vcomp t_Y.left
      let f' : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
        t_Z.left.vcomp g.left
      Nonempty (f ≅ f')) ∧
     (let f : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        (schemeStackMap h).vcomp j_Y
      let f' : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        j_Z.vcomp (StackOver.twoFibreProductSnd g i).left
      Nonempty (f ≅ f'))) ∧
  ∀ (T_Y : Over B) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
    (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
    (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
    (_ : IsTwoCartesian j_Y (schemeStackMap i_Y) i.left t_Y.left),
    let u_Y : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
      ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
    let E₀_Y := baseNormalModule.pullback u_Y
    ∃ κ_Y : E₀_Y.dual.obj ≅ i_Y.conormal.obj,
      (let C₀_Y := (Over.mk i_Y.normalConeToBase)
       let d_Y := Scheme.IdealSheafData.deformationSpace i_Y.ker
       let deg1_Y : (Scheme.Modules.pullback C₀_Y.hom).obj i_Y.conormal.obj ⟶
           (Scheme.Modules.pullback C₀_Y.hom).obj (𝟙_ U_Y.Modules) :=
         (normalConeDegreeOneOfIso i_Y (HodgeAtoms.normalConeAmbientGluingIso i_Y)).app (op C₀_Y) (𝟙 C₀_Y)
       let φ_Y : C₀_Y ⟶
           (MorphismProperty.Over.forget _ _ U_Y).obj ((totalSpaceScheme U_Y).obj E₀_Y) :=
         (relativeSpecSymmetricAlgebraPullbackHomEquiv
           ((FiniteLocallyFreeSheaf.toQuasicoherent U_Y).obj E₀_Y.dual) C₀_Y).symm
           ((Scheme.Modules.pullback C₀_Y.hom).map κ_Y.hom ≫ deg1_Y ≫
             (Scheme.Modules.pullbackObjUnitIso C₀_Y.hom).hom)
       IsIso φ_Y ∧
       ∃ (s_Y : C₀_Y.left ⟶ d_Y.left)
         (a_Y : StackInGroupoids.Hom (schemeStack d_Y.left) baseDeformation.total.X)
         (c_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left)
           (baseDeformation.zero.toStackOver baseDeformation.total).X)
         (n_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left) baseBundle.total),
         IsCanonicalDeformationSpecialFibre i_Y s_Y ∧
         IsTwoCartesian a_Y
           (schemeStackMap (d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)))
           baseDeformation.projection.left t_Y.left ∧
         a_Y.vcomp baseDeformation.parameter =
           schemeStackMap (d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom) ∧
         IsTwoCartesian c_Y (schemeStackMap C₀_Y.hom)
           baseDeformation.zeroProjection.left j_Y ∧
         (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
              baseDeformation.total.X.toSchPseudofunctor :=
            c_Y.vcomp (baseDeformation.zero.inclusionOver baseDeformation.total).left
          let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
              baseDeformation.total.X.toSchPseudofunctor :=
            (schemeStackMap s_Y).vcomp a_Y
          Nonempty (f ≅ f')) ∧
         (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
              (baseDeformation.zero.toStackOver baseDeformation.total).X.toSchPseudofunctor :=
            n_Y.vcomp baseNormalToCone.left
          let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
              (baseDeformation.zero.toStackOver baseDeformation.total).X.toSchPseudofunctor :=
            c_Y
          Nonempty (f ≅ f')) ∧
         let y_Y : Pseudofunctor.CoGrothendieck baseBundle.total.toSchPseudofunctor :=
           ⟨C₀_Y.left, (n_Y.app ⟨op C₀_Y.left⟩).toFunctor.obj ⟨⟨𝟙 C₀_Y.left⟩⟩⟩
         ∃ (a_n : (Pseudofunctor.CoGrothendieck.map baseBundle.proj).obj y_Y ⟶ u_Y)
           (ha_n : a_n.base = C₀_Y.hom),
           (Over.isoMk (Iso.refl C₀_Y.left) ((Category.id_comp a_n.base).trans ha_n) :
             C₀_Y ≅ Over.mk a_n.base).hom ≫
             bundleChartMorphism baseBundle a_n = φ_Y) ∧
      (∀ (T_Z : Over B) (t_Z : StackOver.Hom (schemeOverStack T_Z) Z)
         (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Z.left)
         (U_Z : Scheme.{u}) (i_Z : U_Z ⟶ T_Z.left) [AlgebraicGeometry.IsClosedImmersion i_Z]
         (j_Z : StackInGroupoids.Hom (schemeStack U_Z) (StackOver.twoFibreProduct g i).X)
         (_ : IsTwoCartesian j_Z (schemeStackMap i_Z)
           (StackOver.twoFibreProductFst g i).left t_Z.left)
         (r : T_Z.left ⟶ T_Y.left) (h : U_Z ⟶ U_Y) (sq : IsPullback i_Z h r i_Y)
         (_ :
           let f : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
             (schemeStackMap r).vcomp t_Y.left
           let f' : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
             t_Z.left.vcomp g.left
           Nonempty (f ≅ f'))
         (_ :
           let f : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
             (schemeStackMap h).vcomp j_Y
           let f' : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
             j_Z.vcomp (StackOver.twoFibreProductSnd g i).left
           Nonempty (f ≅ f')),
         let u_Z : Pseudofunctor.CoGrothendieck (StackOver.twoFibreProduct g i).X.toSchPseudofunctor :=
           ⟨U_Z, (j_Z.app ⟨op U_Z⟩).toFunctor.obj ⟨⟨𝟙 U_Z⟩⟩⟩
         let E_Z := (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left
           baseNormalModule).pullback u_Z
         let C_Z := (Over.mk i_Z.normalConeToBase)
         let d_Z := Scheme.IdealSheafData.deformationSpace i_Z.ker
         let deg1_Z : (Scheme.Modules.pullback C_Z.hom).obj i_Z.conormal.obj ⟶
             (Scheme.Modules.pullback C_Z.hom).obj (𝟙_ U_Z.Modules) :=
           (normalConeDegreeOneOfIso i_Z (HodgeAtoms.normalConeAmbientGluingIso i_Z)).app (op C_Z) (𝟙 C_Z)
         ∃ (a_h : (Pseudofunctor.CoGrothendieck.map
             (StackOver.twoFibreProductSnd g i).left).obj u_Z ⟶ u_Y)
           (ha_h : a_h.base = h)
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
            Nonempty (f ≅ f')) ∧
           let y_Z : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor :=
             ⟨C_Z.left, ((c_Z.vcomp embed.left).app ⟨op C_Z.left⟩).toFunctor.obj ⟨⟨𝟙 C_Z.left⟩⟩⟩
           let τ : (FiniteLocallyFreeSheaf.pullback a_h.base).obj E₀_Y ≅ E_Z :=
             stackFiniteLocallyFree_trans baseNormalModule a_h
           let τDual : (Scheme.Modules.pullback h).obj E₀_Y.dual.obj ≅ E_Z.dual.obj :=
             (Scheme.Modules.pullbackCongr ha_h.symm).app E₀_Y.dual.obj ≪≫
               dualPullbackIsoOfIso a_h.base E₀_Y E_Z τ
           let e_chart : C_Z ⟶
               (MorphismProperty.Over.forget _ _ U_Z).obj ((totalSpaceScheme U_Z).obj E_Z) :=
             (relativeSpecSymmetricAlgebraPullbackHomEquiv
               ((FiniteLocallyFreeSheaf.toQuasicoherent U_Z).obj E_Z.dual) C_Z).symm
               ((Scheme.Modules.pullback C_Z.hom).map
                   (τDual.inv ≫ (Scheme.Modules.pullback h).map κ_Y.hom ≫
                     conormalCartesianMap sq) ≫
                 deg1_Z ≫ (Scheme.Modules.pullbackObjUnitIso C_Z.hom).hom)
           ∃ (a_m : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj y_Z ⟶ u_Z)
             (ha_m : a_m.base = C_Z.hom),
             (Over.isoMk (Iso.refl C_Z.left) ((Category.id_comp a_m.base).trans ha_m) :
               C_Z ≅ Over.mk a_m.base).hom ≫
               bundleChartMorphism bundle a_m = e_chart)



end HodgeAtoms.Stack
