module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.normal_cone_to_total_space_iso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_chart_transition
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.bundle_chart_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_compatibility
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_data
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_deformation_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.iso_vcomp_proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism of charts over a stack implies equality of their structure maps. -/
theorem schemeChart_over_of_iso {B : Scheme.{u}} {Y Z : StackOver B}
    (g : StackOver.Hom Z Y) {T T' : Over B}
    (a : StackOver.Hom (schemeOverStack T) Y) (b : StackOver.Hom (schemeOverStack T') Z)
    (r : T'.left ⟶ T.left)
    (e : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp a.left) (b.left.vcomp g.left)) : r ≫ T.hom = T'.hom := by
  have ha : a.left.vcomp Y.toBase = schemeStackMap T.hom := Over.w a
  have hb : b.left.vcomp Z.toBase = schemeStackMap T'.hom := Over.w b
  have hg : g.left.vcomp Y.toBase = Z.toBase := Over.w g
  have h₁ : schemeStackMap (r ≫ T.hom) =
      ((schemeStackMap r).vcomp a.left).vcomp Y.toBase := by
    rw [schemeStackMap_comp_eq, ← ha]
    exact vcomp_assoc_schemeStack (schemeStackMap r) a.left Y.toBase
  have h₂ : (b.left.vcomp g.left).vcomp Y.toBase = schemeStackMap T'.hom := by
    exact (vcomp_assoc_schemeStack b.left g.left Y.toBase).symm.trans
      ((congrArg (fun k : StackInGroupoids.Hom Z.X (schemeStack B) => b.left.vcomp k) hg).trans hb)
  apply eq_of_schemeStackMap_iso
  rw [h₁, ← h₂]
  exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e Y.toBase

/-- The original bundle chart formula supplies the induced conormal formula
on every compatible étale chart of the base change. -/
theorem exists_refinedGysin_zChartFormula {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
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
      (bundleTotalSpace hW.1 bundle))
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    (l : StackInGroupoids.Hom (baseDeformation.zero.toStackOver baseDeformation.total).X
      baseBundle.total)
    (hl : @Iso _ Pseudofunctor.StrongTrans.homCategory (baseNormalToCone.left.vcomp l)
      (Pseudofunctor.StrongTrans.id baseBundle.total.toSchPseudofunctor))
    (b : StackInGroupoids.Hom bundle.total baseBundle.total)
    (hPull : ∀ z : bundle.total.toSchPseudofunctor.CoGrothendieck,
      ∃ φ : (map (StackOver.twoFibreProductSnd g i).left).obj ((map bundle.proj).obj z) ⟶
          (map baseBundle.proj).obj ((map b).obj z), φ.base = 𝟙 z.base ∧
        (baseNormalModule.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map φ.op
          (baseBundle.universal.1 (op ((map b).obj z))) = bundle.universal.1 (op z))
    (dm : StackOver.Hom deformation.total baseDeformation.total)
    (hdp : dm.left.vcomp baseDeformation.parameter = deformation.parameter)
    (hd : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (dm.left.vcomp baseDeformation.projection.left) (deformation.projection.left.vcomp g.left)))
    (he : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((embed.left.vcomp (b.vcomp baseNormalToCone.left)).vcomp
        (baseDeformation.zero.inclusionOver baseDeformation.total).left)
      ((deformation.zero.inclusionOver deformation.total).left.vcomp dm.left))
    (hc : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (embed.left.vcomp bundle.proj) deformation.zeroProjection.left)
    (T_Y : Over (Spec (CommRingCat.of K))) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
    (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) [hiy : AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X) :
    let u_Y : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
      ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
    let E₀_Y := baseNormalModule.pullback u_Y
    ∀ κ_Y : E₀_Y.dual.obj ≅ i_Y.conormal.obj,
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
             bundleChartMorphism baseBundle a_n = φ_Y) →
      (∀ (T_Z : Over (Spec (CommRingCat.of K))) (t_Z : StackOver.Hom (schemeOverStack T_Z) Z)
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
               bundleChartMorphism bundle a_m = e_chart) := by
  refine fun κ hbase T_Z t_Z ht_Z U_Z i_Z hiz j_Z hcart r h sq hr hu => ?_
  obtain ⟨-, s₀, a₀, c₀, n, hs₀, ha₀, hpar₀, -, ⟨hc₀⟩, ⟨hn⟩, an, han, hchart⟩ := hbase
  obtain ⟨-, -, s, a, c, hs, ha, hpar, hcartc, ⟨hincl⟩⟩ :=
    exists_coneEmbedding_zChartData i g deformation T_Y U_Y i_Y j_Y T_Z t_Z ht_Z
      U_Z i_Z j_Z hcart r h sq hu
  obtain ⟨er⟩ := hr
  obtain ⟨m, hmp, ⟨hm⟩⟩ := exists_chart_deformationComparison (g := g)
    (t_Y := t_Y) (t_Z := t_Z) baseDeformation deformation dm hdp hd r
    (schemeChart_over_of_iso g t_Y t_Z r er) ⟨er⟩ _ _ a₀ ha₀ hpar₀ a ha hpar
  let z := schemePointObject (c.vcomp embed.left)
  obtain ⟨φ, hφ, hsec⟩ := hPull z
  obtain ⟨ec⟩ := hcartc.twoCell
  let hπ := iso_vcomp_proj c embed.left bundle.proj deformation.zeroProjection.left
    ((schemeStackMap i_Z.normalConeToBase).vcomp j_Z) hc ec
  obtain ⟨ξ, am, ah, hξ, ham, hah, hw⟩ := exists_compatible_specialFibreChartArrows
    (D := deformation.total) (D₀ := baseDeformation.total) (Q := Y') baseCentreDM hsep
    deformation.zero baseDeformation.zero sq s s₀ hs hs₀ m hmp a a₀ dm.left c c₀ embed.left
    b n baseNormalToCone.left l hm hincl hc₀ he hn hl bundle.proj baseBundle.proj
    (StackOver.twoFibreProductSnd g i).left j_Z j_Y hπ an han φ hφ
  refine ⟨ah, hah, s, a, c, hs, ha, hpar, hcartc, ⟨hincl⟩, am, ham, ?_⟩
  let F := baseNormalModule.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hsec' : F.map (φ ≫ (map baseBundle.proj).map ξ).op
      (baseBundle.universal.1 (op (schemePointObject n))) = bundle.universal.1 (op z) := by
    have hn' : F.map ((map baseBundle.proj).map ξ).op
        (baseBundle.universal.1 (op (schemePointObject n))) =
        baseBundle.universal.1 (op ((map b).obj z)) := baseBundle.universal.2 ξ.op
    exact (F.map_comp_apply ((map baseBundle.proj).map ξ).op φ.op
      (baseBundle.universal.1 (op (schemePointObject n)))).trans
        ((congrArg (F.map φ.op) hn').trans hsec)
  refine bundleChartMorphism_of_commuting_square (StackOver.twoFibreProductSnd g i).left
    baseNormalModule baseBundle bundle (y := schemePointObject n) (z := z) an am ah (φ ≫ (map baseBundle.proj).map ξ) hsec' hw _ _ _ _ hchart ?_
  have H := @normalConeToTotalSpace_chart_transition _ baseNormalModule _ _ ah
    T_Y.left T_Z.left i_Y i_Z r hiy hiz h hah sq κ.hom
  have hb : (show i_Z.normalCone ⟶ i_Y.normalCone from
      (φ ≫ (map baseBundle.proj).map ξ).base) =
        Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ :=
    (congrArg₂ (fun (f : i_Z.normalCone ⟶ i_Z.normalCone) (g : i_Z.normalCone ⟶ i_Y.normalCone) =>
      f ≫ g) hφ hξ).trans (Category.id_comp _)
  let E : FiniteLocallyFreeSheaf U_Y := baseNormalModule.pullback (schemePointObject j_Y)
  let E' : FiniteLocallyFreeSheaf U_Z := baseNormalModule.pullback
    ((map (StackOver.twoFibreProductSnd g i).left).obj (schemePointObject j_Z))
  let δ : (Scheme.Modules.pullback h).obj E.dual.obj ≅ E'.dual.obj :=
    (Scheme.Modules.pullbackCongr hah.symm).app E.dual.obj ≪≫
      dualPullbackIsoOfIso ah.base E E' (stackFiniteLocallyFree_trans baseNormalModule ah)
  let q' : E'.dual.obj ⟶ i_Z.conormal.obj :=
    δ.inv ≫ (Scheme.Modules.pullback h).map κ.hom ≫ conormalCartesianMap sq
  have eY := congrArg (fun f => f.left)
    (normalConeToTotalSpace_eq_degreeOneOfIso i_Y E κ.hom)
  have eZ := congrArg (fun f => f.left)
    (normalConeToTotalSpace_eq_degreeOneOfIso i_Z E' q')
  have transport {A B C D : Scheme.{u}} {f f' : A ⟶ B} {a a' : B ⟶ C}
      {b b' : A ⟶ D} {g : D ⟶ C} (hf : f = f') (ha : a = a') (hb : b = b')
      (hc : f' ≫ a' = b' ≫ g) :
      f ≫ 𝟙 B ≫ a = (𝟙 A ≫ b) ≫ g := by
    rw [Category.id_comp, Category.id_comp, hf, ha, hb, hc]
  exact transport hb eY eZ H

end HodgeAtoms.Stack
