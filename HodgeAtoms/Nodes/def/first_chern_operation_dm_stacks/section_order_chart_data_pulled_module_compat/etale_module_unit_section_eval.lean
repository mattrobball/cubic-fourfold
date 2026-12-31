module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow
import StacksFrontier.AlgebraicGeometry.Spaces.AlgebraPullbackChartSectionTranspose
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleStructureMapChart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.global_coproduct_epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api.R_map_app
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback.section_api.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.geometric_unit_yoneda_section_eval
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.unit_map_api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.normalChartModulePullbackComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_map_val_app.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map

public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack.IntegralSubstack
universe u

private theorem etaleGeom_eq_fu {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (g : StackInGroupoids.Hom X' X) :
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology X'.toSchPseudofunctor
    let F := sectionPairFunctor g hX hX'
    letI : HasWeakSheafify K (Type (u + 1)) := (instHasSheafifyType (J := K)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    letI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasBinaryProducts X hX
    letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasPullbacks X.toSchPseudofunctor
    letI : PreservesLimitsOfShape (Discrete WalkingPair) F := sectionPairFunctor_preservesBinaryProducts g hX hX'
    letI : PreservesLimitsOfShape WalkingCospan F := sectionPairFunctor_preservesPullbacks g hX hX'
    letI : Epi (Sigma.desc fun c => terminal.from (F.obj c)) := sectionPair_globalCoproductEpi g hX hX'
    ∀ (hs : ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      S ∈ J c → Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { a : d ⟶ c // S.arrows a }) => F.map i.2.1)),
      (inducedEtaleRingedToposMorphism g hX hX').geometric = f_u J K F hs := by
  intro J K F hs
  rw [inducedEtaleRingedToposMorphism.eq_def]
  change inducedEtaleGeometricMorphism g hX hX' = _
  rw [inducedEtaleGeometricMorphism.eq_def]

private theorem siteMate_eval {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (g : StackInGroupoids.Hom X' X) :
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology X'.toSchPseudofunctor
    let F := sectionPairFunctor g hX hX'
    letI : HasWeakSheafify K (Type (u + 1)) := (instHasSheafifyType (J := K)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    letI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasBinaryProducts X hX
    letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasPullbacks X.toSchPseudofunctor
    letI : PreservesLimitsOfShape (Discrete WalkingPair) F := sectionPairFunctor_preservesBinaryProducts g hX hX'
    letI : PreservesLimitsOfShape WalkingCospan F := sectionPairFunctor_preservesPullbacks g hX hX'
    letI : Epi (Sigma.desc fun c => terminal.from (F.obj c)) := sectionPair_globalCoproductEpi g hX hX'
    ∀ (hs : ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      S ∈ J c → Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { a : d ⟶ c // S.arrows a }) => F.map i.2.1))
      (G : GeometricMorphism J K) (hG : G = f_u J K F hs)
      (A : Sheaf J (Type (u + 1))) (B : Sheaf K (Type (u + 1)))
      (a : A ⟶ (f_u J K F hs).R.obj B) (b : G.L.obj A ⟶ B)
      (h : HEq a (G.adj.homEquiv A B b))
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (x : A.obj.obj (op V)) (s : (F.obj V).obj.obj (op W))
      (pt : (G.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
      (hp : HEq pt ((inverse_image_sheafified_representable J K F hs V).inv.hom.app (op W) s)),
      HEq ((a.hom.app (op V) x).hom.app (op W) s)
        (b.hom.app (op W) ((G.L.map (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm x))).hom.app (op W) pt)) := by
  intro J K F hs G hG A B a b h V W x s pt hp
  letI : HasWeakSheafify K (Type (u + 1)) := (instHasSheafifyType (J := K)).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  letI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasBinaryProducts X hX
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasPullbacks X.toSchPseudofunctor
  letI : PreservesLimitsOfShape (Discrete WalkingPair) F := sectionPairFunctor_preservesBinaryProducts g hX hX'
  letI : PreservesLimitsOfShape WalkingCospan F := sectionPairFunctor_preservesPullbacks g hX hX'
  letI : Epi (Sigma.desc fun c => terminal.from (F.obj c)) := sectionPair_globalCoproductEpi g hX hX'
  exact f_u_mate_section_eval_transport J K F hs G hG A B a b h V W x s pt hp

private theorem siteSectionTransport {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (g : StackInGroupoids.Hom X' X) :
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology X'.toSchPseudofunctor
    let F := sectionPairFunctor g hX hX'
    letI : HasWeakSheafify K (Type (u + 1)) := (instHasSheafifyType (J := K)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    letI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasBinaryProducts X hX
    letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := etaleSite_hasPullbacks X.toSchPseudofunctor
    letI : PreservesLimitsOfShape (Discrete WalkingPair) F := sectionPairFunctor_preservesBinaryProducts g hX hX'
    letI : PreservesLimitsOfShape WalkingCospan F := sectionPairFunctor_preservesPullbacks g hX hX'
    letI : Epi (Sigma.desc fun c => terminal.from (F.obj c)) := sectionPair_globalCoproductEpi g hX hX'
    ∀ (hs : ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      S ∈ J c → Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { a : d ⟶ c // S.arrows a }) => F.map i.2.1))
      (hη : (inducedEtaleRingedToposMorphism g hX hX').geometric = f_u J K F hs)
      (A : Sheaf J (Type (u + 1))) (B : Sheaf K (Type (u + 1)))
      (a₀ : A ⟶ (inducedEtaleRingedToposMorphism g hX hX').geometric.R.obj B)
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (x : A.obj.obj (op V)) (s : (F.obj V).obj.obj (op W)),
    let hR : (inducedEtaleRingedToposMorphism g hX hX').geometric.R.obj B =
        (f_u J K F hs).R.obj B := congrArg (fun k : GeometricMorphism J K => k.R.obj B) hη
    HEq ((a₀.hom.app (op V) x).hom.app (op W) s)
      (((a₀ ≫ eqToHom hR).hom.app (op V) x).hom.app (op W) s) := by
  intro J K F hs hη A B a₀ V W x s hR
  let a := a₀ ≫ eqToHom hR
  have hmaps : HEq a₀ a := (comp_eqToHom_heq a₀ hR).symm
  have hsec := Stacks.CategoryTheory.Sheaf.hom_app_heq rfl hR hmaps (op V) x
  have hsec' : HEq (a₀.hom.app (op V) x) (a.hom.app (op V) x) := by
    simpa only [cast_eq] using hsec
  have hf := Stacks.CategoryTheory.Sheaf.hom_app_heq rfl rfl hsec' (op W) s
  simpa only [cast_eq] using hf

attribute [local irreducible] Sheaf.modulePullbackDirectImageAdjunction Sheaf.modulePullback

/-- Evaluation of the module pullback unit at an étale section pair. -/
@[blueprint "etale_module_unit_section_eval"]
theorem etaleModuleUnit_section_eval
    {X X' : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing X'.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    ∀ (x : (U.obj M).obj.obj (op V)),
    let pt := HodgeAtoms.dmSectionPairPoint g hX hX' s
    let unitSection := (((Sheaf.modulePullbackUnitOnTypes η M).hom.app (op V) x).hom.app (op W) s)
    HEq unitSection
      ((Sheaf.modulePullbackUnitUnderlyingMap η M).hom.app (op W)
        ((η.geometric.L.map (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
          (Type (u + 1))).homEquiv _ (U.obj M)).symm (yonedaEquiv.symm x))).hom.app (op W) pt)) := by
  intro R T η U x pt unitSection
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _)
      (Sheaf.modulePullbackRingMap η).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _)
        (Sheaf.modulePullbackRingMap η).hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := etaleTopology X'.toSchPseudofunctor)
    (K := etaleTopology X'.toSchPseudofunctor) (Sheaf.modulePullbackRingMap η)).isRightAdjoint
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology X'.toSchPseudofunctor
  let F := sectionPairFunctor g hX hX'
  letI : HasWeakSheafify K (Type (u + 1)) := (instHasSheafifyType (J := K)).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  letI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  letI : PreservesLimitsOfShape (Discrete WalkingPair) F :=
    sectionPairFunctor_preservesBinaryProducts g hX hX'
  letI : PreservesLimitsOfShape WalkingCospan F := sectionPairFunctor_preservesPullbacks g hX hX'
  letI : Epi (Sigma.desc fun c => terminal.from (F.obj c)) :=
    sectionPair_globalCoproductEpi g hX hX'
  have hs := sectionPairCoveringForFu g hX hX'
  have hη : η.geometric = f_u J K F hs := etaleGeom_eq_fu hX hX' g hs
  let B := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf T) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})).obj ((Sheaf.modulePullback R T η).obj M)
  let a₀ : U.obj M ⟶ η.geometric.R.obj B := Sheaf.modulePullbackUnitOnTypes η M
  let hR : η.geometric.R.obj B = (f_u J K F hs).R.obj B :=
    congrArg (fun k : GeometricMorphism J K => k.R.obj B) hη
  let a : U.obj M ⟶ (f_u J K F hs).R.obj B := a₀ ≫ eqToHom hR
  let b : η.geometric.L.obj (U.obj M) ⟶ B := Sheaf.modulePullbackUnitUnderlyingMap η M
  have hmate : HEq a (η.geometric.adj.homEquiv (U.obj M) B b) := by
    have hg : a₀ = η.geometric.adj.homEquiv (U.obj M) B b := by
      exact Sheaf.modulePullbackUnitOnTypes_geometricMate η M
    exact (comp_eqToHom_heq a₀ hR).trans (heq_of_eq hg)
  have hpoint : HEq pt ((inverse_image_sheafified_representable J K F hs V).inv.hom.app
    (op W) s) := by
    dsimp only [pt]
    exact heq_of_eq (HodgeAtoms.dmSectionPairPoint_eq g hX hX' s)
  let q := (η.geometric.L.map (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ (U.obj M)).symm
    (yonedaEquiv.symm x))).hom.app (op W) pt
  have ht : HEq ((a.hom.app (op V) x).hom.app (op W) s) (b.hom.app (op W) q) := by
    clear_value a b
    clear unitSection a₀ hR
    clear_value B
    exact siteMate_eval hX hX' g hs η.geometric hη (U.obj M) B a b
      hmate V W x s pt hpoint
  have hleft : HEq unitSection ((a.hom.app (op V) x).hom.app (op W) s) := by
    have hc : HEq ((a₀.hom.app (op V) x).hom.app (op W) s)
        (((a₀ ≫ eqToHom hR).hom.app (op V) x).hom.app (op W) s) := by
      clear unitSection hmate ht q hpoint a b
      clear_value a₀ B
      exact siteSectionTransport hX hX' g hs hη (U.obj M) B a₀ V W x s
    exact hc
  exact hleft.trans ht

end HodgeAtoms.Stack.IntegralSubstack
