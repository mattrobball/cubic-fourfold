module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_cartesian_flat_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_level
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.space_flat_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.base_change_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.descent_square

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "Cmp" d:arg p:arg =>
  @CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type 1) _
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1

/-- **The square of Čech nerves of a product.** The atlas maps of `B = D × Y` over `D` and `Y` give a
commuting square of Čech nerves over that of the ground field. -/
theorem productCech_square {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))} {π : StackInGroupoids.Hom B D}
    {v : StackInGroupoids.Hom B (schemeStack Y)} {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt)
    (m : G.base.U ⟶ A.source.U) (em : SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v)
    (_ : m ≫ A.chartMap = T.chartComparison.baseMap ≫ I.baseMap) :
    let f := presentationCechMap (SDM Y) hS A
    let fπ := smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap T.chartComparison.baseComm
    let c := smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em
    let c₀ := smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm
    c ≫ f = fπ ≫ c₀ := by
  have hmap : m ≫ A.chartMap = T.chartComparison.baseMap ≫ I.baseMap := by assumption
  dsimp only
  let cellV : v ≫ 𝟙 (schemeStack Y).toSchPseudofunctor ≅ 𝟙 B.toSchPseudofunctor ≫ v :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) v).symm
  let cellY : schemeStackMap y ≫ 𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ≅
      𝟙 (schemeStack Y).toSchPseudofunctor ≫ schemeStackMap y :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap y)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (schemeStackMap y)).symm
  let cellPi : π ≫ 𝟙 D.toSchPseudofunctor ≅ 𝟙 B.toSchPseudofunctor ≫ π :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) π).symm
  let cellD : d ≫ 𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ≅
      𝟙 D.toSchPseudofunctor ≫ d :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) d).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) d).symm
  let c := smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em
  let f := presentationCechMap (SDM Y) hS A
  let fπ := smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
    T.chartComparison.baseComm
  let c₀ := smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm
  show c ≫ f = fπ ≫ c₀
  obtain ⟨_, vc⟩ :=
    relativeCechSquareSourceMap_hasPoints (SDM Y).isAlgebraicStack hB
      (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable B)
      v v cellV A.source G.base m em
  obtain ⟨_, vf⟩ :=
    relativeCechSquareSourceMap_hasPoints hS (SDM Y).isAlgebraicStack
      (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
      (𝟙 (schemeStack Y).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack (Spec (CommRingCat.of K))))
      (stackIdentity_isRepresentable (schemeStack Y))
      (schemeStackMap y) (schemeStackMap y) cellY A.base A.source A.chartMap A.chartComm
  obtain ⟨_, vfπ⟩ :=
    relativeCechSquareSourceMap_hasPoints hD hB
      (𝟙 D.toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
      (stackIdentity_isRepresentable D) (stackIdentity_isRepresentable B)
      π π cellPi F.base G.base T.chartComparison.baseMap T.chartComparison.baseComm
  obtain ⟨_, vc₀⟩ :=
    relativeCechSquareSourceMap_hasPoints hS hD
      (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
      (𝟙 D.toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack (Spec (CommRingCat.of K))))
      (stackIdentity_isRepresentable D)
      d d cellD A.base F.base I.baseMap I.baseComm
  rw [relativeCechSquareHasPoints_iff] at vc vf vfπ vc₀
  apply NatTrans.ext
  funext n
  apply ObjectProperty.hom_ext
  ext W x
  let MS := (relativeCechAlgebraicSpaceModels hS
    (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
    (stackIdentity_isRepresentable (schemeStack (Spec (CommRingCat.of K)))) A.base n).1.2
  let MX := (relativeCechAlgebraicSpaceModels (SDM Y).isAlgebraicStack
    (𝟙 (schemeStack Y).toSchPseudofunctor)
    (stackIdentity_isRepresentable (schemeStack Y)) A.source n).1.2
  let MD := (relativeCechAlgebraicSpaceModels hD (𝟙 D.toSchPseudofunctor)
    (stackIdentity_isRepresentable D) F.base n).1.2
  let MB := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) G.base n).1.2
  let J := Fin (n.unop.len + 1)
  let z := (MB.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let xC := (c.app n).hom.app W x
  let xFπ := (fπ.app n).hom.app W x
  have hcIso : (MX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xC⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellV em J ⟨W⟩ z := ((vc n W).1 x).some
  have hfIso : (MS.inv.app ⟨W⟩).toFunctor.obj ⟨⟨(f.app n).hom.app W xC⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellY A.chartComm J ⟨W⟩
        ((MX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xC⟩⟩) := ((vf n W).1 xC).some
  have hfπIso : (MD.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xFπ⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellPi T.chartComparison.baseComm J ⟨W⟩ z :=
    ((vfπ n W).1 x).some
  have hc₀Iso : (MS.inv.app ⟨W⟩).toFunctor.obj ⟨⟨(c₀.app n).hom.app W xFπ⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellD I.baseComm J ⟨W⟩
        ((MD.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xFπ⟩⟩) := ((vc₀ n W).1 xFπ).some
  have mapPoint : ∀ {F G F' G' H H' : SchPseudofunctor.{0}}
      {φ : F ⟶ G} {φ' : F' ⟶ G'} {ψ : G' ⟶ G} {ψ' : F' ⟶ F}
      {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
      (comm : ψ' ≫ φ ≅ φ' ≫ ψ) (eb : b ≫ t ≅ t' ≫ ψ)
      {y₁ y₂ : (relativeCechLevel.{1, 0, 0, 1} J φ' t').obj ⟨W⟩}
      (α : y₁ ≅ y₂),
      relativeCechSquarePoint.{1, 0, 0, 1} comm eb J ⟨W⟩ y₁ ≅
        relativeCechSquarePoint.{1, 0, 0, 1} comm eb J ⟨W⟩ y₂ := by
    intro F G F' G' H H' φ φ' ψ ψ' t t' b comm eb y₁ y₂ α
    rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
    let αL : y₁.fst ≅ y₂.fst :=
      ⟨α.hom.fst, α.inv.fst, congrArg CategoricalPullback.Hom.fst α.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst α.inv_hom_id⟩
    let αR : y₁.snd ≅ y₂.snd :=
      ⟨α.hom.snd, α.inv.snd, congrArg CategoricalPullback.Hom.snd α.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd α.inv_hom_id⟩
    refine CategoricalPullback.mkIso ((ψ'.app ⟨W⟩).toFunctor.mapIso αL)
      ⟨fun i => (b.app ⟨W⟩).toFunctor.map (αR.hom i),
       fun i => (b.app ⟨W⟩).toFunctor.map (αR.inv i),
       funext fun i => by
         change (b.app ⟨W⟩).toFunctor.map (αR.hom i) ≫ (b.app ⟨W⟩).toFunctor.map (αR.inv i) = 𝟙 _
         rw [← Functor.map_comp]
         exact (congrArg _ (congrFun αR.hom_inv_id i)).trans ((b.app ⟨W⟩).toFunctor.map_id _),
       funext fun i => by
         change (b.app ⟨W⟩).toFunctor.map (αR.inv i) ≫ (b.app ⟨W⟩).toFunctor.map (αR.hom i) = 𝟙 _
         rw [← Functor.map_comp]
         exact (congrArg _ (congrFun αR.inv_hom_id i)).trans ((b.app ⟨W⟩).toFunctor.map_id _)⟩ ?_
    funext i
    let cW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)
    let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb ⟨W⟩)
    have hnatC := cW.hom.naturality α.hom.fst
    have hnatE := eW.inv.naturality (α.hom.snd i)
    have hwα : (φ'.app ⟨W⟩).toFunctor.map α.hom.fst ≫ y₂.iso.hom i =
        y₁.iso.hom i ≫ (t'.app ⟨W⟩).toFunctor.map (α.hom.snd i) := congrFun α.hom.w i
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    change (φ.app ⟨W⟩).toFunctor.map ((ψ'.app ⟨W⟩).toFunctor.map α.hom.fst) ≫
        (cW.hom.app y₂.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₂.iso.hom i) ≫ eW.inv.app (y₂.snd i)) =
      (cW.hom.app y₁.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
        (t.app ⟨W⟩).toFunctor.map ((b.app ⟨W⟩).toFunctor.map (α.hom.snd i))
    rw [← Category.assoc]
    erw [hnatC]
    rw [Category.assoc, Category.assoc]
    apply congrArg (cW.hom.app y₁.fst ≫ ·)
    rw [← Category.assoc]
    change ((ψ.app ⟨W⟩).toFunctor.map ((φ'.app ⟨W⟩).toFunctor.map α.hom.fst) ≫
        (ψ.app ⟨W⟩).toFunctor.map (y₂.iso.hom i)) ≫ eW.inv.app (y₂.snd i) =
      ((ψ.app ⟨W⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
        (t.app ⟨W⟩).toFunctor.map ((b.app ⟨W⟩).toFunctor.map (α.hom.snd i))
    rw [← Functor.map_comp, hwα, Functor.map_comp, Category.assoc]
    erw [hnatE]
    rw [Category.assoc]
    rfl
  have hpt : relativeCechSquarePoint.{1, 0, 0, 1} cellY A.chartComm J ⟨W⟩
        (relativeCechSquarePoint.{1, 0, 0, 1} cellV em J ⟨W⟩ z) ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellD I.baseComm J ⟨W⟩
        (relativeCechSquarePoint.{1, 0, 0, 1} cellPi T.chartComparison.baseComm J ⟨W⟩ z) := by
    simp only [relativeCechSquarePoint_eq]
    let i0 : J := ⟨0, Nat.succ_pos _⟩
    let dChart : SchemeMap m ≫ SchemeMap A.chartMap ≅
        SchemeMap T.chartComparison.baseMap ≫ SchemeMap I.baseMap :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map m)
        (yoneda.map A.chartMap)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hmap] :
            yoneda.map m ≫ yoneda.map A.chartMap =
              yoneda.map T.chartComparison.baseMap ≫ yoneda.map I.baseMap)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map T.chartComparison.baseMap)
          (yoneda.map I.baseMap)
    let dW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dChart ⟨W⟩)
    have hsnd : ∀ i, ((SchemeMap A.chartMap).app ⟨W⟩).toFunctor.obj
          (((SchemeMap m).app ⟨W⟩).toFunctor.obj (z.snd i)) ≅
        ((SchemeMap I.baseMap).app ⟨W⟩).toFunctor.obj
          (((SchemeMap T.chartComparison.baseMap).app ⟨W⟩).toFunctor.obj (z.snd i)) :=
      fun i => dW.app (z.snd i)
    have hθv : ∀ i, ((v.app ⟨W⟩).toFunctor.obj z.fst) ≅
        (A.source.map.app ⟨W⟩).toFunctor.obj (((SchemeMap m).app ⟨W⟩).toFunctor.obj (z.snd i)) :=
      fun i => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellV ⟨W⟩)).app z.fst ≪≫
        (v.app ⟨W⟩).toFunctor.mapIso
          ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
            congrFun z.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp em ⟨W⟩)).app (z.snd i)).symm
    have hθy : ∀ i, (((schemeStackMap y).app ⟨W⟩).toFunctor.obj ((v.app ⟨W⟩).toFunctor.obj z.fst)) ≅
        (A.base.map.app ⟨W⟩).toFunctor.obj
          (((SchemeMap A.chartMap).app ⟨W⟩).toFunctor.obj
            (((SchemeMap m).app ⟨W⟩).toFunctor.obj (z.snd i))) :=
      fun i => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellY ⟨W⟩)).app _ ≪≫
        ((schemeStackMap y).app ⟨W⟩).toFunctor.mapIso (hθv i) ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).app _).symm
    have hθπ : ∀ i, ((π.app ⟨W⟩).toFunctor.obj z.fst) ≅
        (F.base.map.app ⟨W⟩).toFunctor.obj
          (((SchemeMap T.chartComparison.baseMap).app ⟨W⟩).toFunctor.obj (z.snd i)) :=
      fun i => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellPi ⟨W⟩)).app z.fst ≪≫
        (π.app ⟨W⟩).toFunctor.mapIso
          ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
            congrFun z.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp T.chartComparison.baseComm ⟨W⟩)).app
          (z.snd i)).symm
    have hθd : ∀ i, ((d.app ⟨W⟩).toFunctor.obj ((π.app ⟨W⟩).toFunctor.obj z.fst)) ≅
        (A.base.map.app ⟨W⟩).toFunctor.obj
          (((SchemeMap I.baseMap).app ⟨W⟩).toFunctor.obj
            (((SchemeMap T.chartComparison.baseMap).app ⟨W⟩).toFunctor.obj (z.snd i))) :=
      fun i => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellD ⟨W⟩)).app _ ≪≫
        (d.app ⟨W⟩).toFunctor.mapIso (hθπ i) ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp I.baseComm ⟨W⟩)).app _).symm
    refine CategoricalPullback.mkIso
      (hθy i0 ≪≫ (A.base.map.app ⟨W⟩).toFunctor.mapIso (hsnd i0) ≪≫ (hθd i0).symm)
      ⟨fun i => (hsnd i).hom, fun i => (hsnd i).inv,
       funext fun i => (hsnd i).hom_inv_id, funext fun i => (hsnd i).inv_hom_id⟩ ?_
    funext i
    exact HodgeAtoms.schemeStack_hom_subsingleton _ _ _
  let counit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp MS.counit ⟨W⟩)
  have δtot := hfIso ≪≫ mapPoint cellY A.chartComm hcIso ≪≫ hpt ≪≫
    (mapPoint cellD I.baseComm hfπIso).symm ≪≫ hc₀Iso.symm
  exact hom_eq (relativeCechAlgebraicSpaceModels hS
      (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack (Spec (CommRingCat.of K)))) A.base n).1.1.obj
    (T := W.unop)
    (((counit.app ⟨⟨(f.app n).hom.app W xC⟩⟩).symm ≪≫
      (MS.hom.app ⟨W⟩).toFunctor.mapIso δtot ≪≫
      counit.app ⟨⟨(c₀.app n).hom.app W xFπ⟩⟩).hom)

/-- **Base change of the cotangent complex on the Čech nerves of a product.** If the atlas of `B = D × Y` is
the product of the atlases of `D` and `Y`, then the cotangent complex of the map of Čech nerves of `B ⟶ D` is
the pullback of that of `Y` over the field. -/
theorem productCech_baseChange_isIso {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))} {π : StackInGroupoids.Hom B D}
    {v : StackInGroupoids.Hom B (schemeStack Y)} {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt)
    (m : G.base.U ⟶ A.source.U) (em : SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v)
    (_ : IsTwoCartesian v π (schemeStackMap y) d)
    (_ : IsPullback m T.chartComparison.baseMap A.chartMap I.baseMap)
    (_ : A.base = schemeStackSmoothAtlas (Spec (CommRingCat.of K)))
    (_ : A.source = schemeStackSmoothAtlas Y) :
    let f := presentationCechMap (SDM Y) hS A
    let fπ := smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap T.chartComparison.baseComm
    let c := smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em
    let c₀ := smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm
    ∀ (w : c ≫ f = fπ ≫ c₀)
      (δ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed c)) ((Ringed c₀).comp (Ringed fπ))),
      δ.toGeometricIso.beta = Cmp f c ≪≫ eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
        (Cmp c₀ fπ).symm →
      IsIso (ringedToposCotangentBaseChange.{1} (Ringed f) (Ringed fπ) (Ringed c₀) (Ringed c) δ) := by
  have hcartHyp : IsTwoCartesian v π (schemeStackMap y) d := by assumption
  have hatlasHyp : IsPullback m T.chartComparison.baseMap A.chartMap I.baseMap := by assumption
  have hbaseHyp : A.base = schemeStackSmoothAtlas (Spec (CommRingCat.of K)) := by assumption
  have hsourceHyp : A.source = schemeStackSmoothAtlas Y := by assumption
  dsimp only
  intro w δ hδ
  refine simplicialCotangentBaseChange_isIso_of_levelwise
    (presentationCechMap (SDM Y) hS A)
    (smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
      T.chartComparison.baseComm)
    (smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em)
    (smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm)
    w δ ?_ ?_
  · exact hδ
  · intro n _ _
    dsimp only
    have hwn : (smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em).app n ≫
        (presentationCechMap (SDM Y) hS A).app n =
      (smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
        T.chartComparison.baseComm).app n ≫
        (smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm).app n :=
      congrArg (fun mm => mm.app n) w
    let en := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (congrArg (fun k : _ ⟶ _ => InducedCategory.Hom.hom k) hwn)
    let U₀ := (representedSmoothCech (schemeStack Y) (SDM Y).isAlgebraicStack A.source).obj n
    let V₀ := (representedSmoothCech (schemeStack (Spec (CommRingCat.of K))) hS A.base).obj n
    let U'₀ := (representedSmoothCech B hB G.base).obj n
    let V'₀ := (representedSmoothCech D hD F.base).obj n
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ en
    obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso hV₀ hU'₀ en
    obtain ⟨δn, hδn⟩ := simplicialSpaceEtaleDegreeRingedSquareIso
      (presentationCechMap (SDM Y) hS A)
      (smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
        T.chartComparison.baseComm)
      (smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em)
      (smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm) w n θ
    refine ⟨δn, θ, β, hβ, congrArg (fun e => e.alpha) hθ, hδn, ?_⟩
    let idS : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor := 𝟙 _
    let hIdS := stackIdentity_isRepresentable (schemeStack (Spec (CommRingCat.of K)))
    obtain ⟨hπSmooth, r, hr, hrSnd⟩ :=
      relativeDmCotangentPresentation_cechLevel_etale (SDM Y) hS A n
    have hπFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
        (relativeCechSourceAugmentation hS idS hIdS A.base n) :=
      ⟨hπSmooth.1, hπSmooth.2.1, fun T t => by
        obtain ⟨R, πE, hsm⟩ := hπSmooth.2.2 T t
        exact ⟨R, πE, by have := hsm; infer_instance⟩⟩
    exact algSpaceCotangentBaseChange_isIso_of_cartesian_flatCharts
      (f := schemeStackMap y) (SDM Y) hS
      ((presentationCechMap (SDM Y) hS A).app n)
      ((smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
        T.chartComparison.baseComm).app n)
      ((smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em).app n)
      ((smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm).app n)
      hwn (productCech_level_isPullback hB hD hS hcartHyp A F.base G.base m em T.chartComparison.baseMap
        T.chartComparison.baseComm I.baseMap I.baseComm hatlasHyp w n)
      (relativeCechSourceAugmentation hS idS hIdS A.base n)
      ((HodgeAtoms.Stack.ofPresheafHom
          ((smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm).app n).hom).vcomp
            (relativeCechSourceAugmentation hS idS hIdS A.base n))
      hπFlat (isRepresentableWith_flat_of_field V'₀ _) ⟨Iso.refl _⟩ r hr hrSnd δn hδn

/-- **The differential on the Čech nerves of a product.** The differential of `t : X ⟶ Y`, followed by the
map to the cotangent complex of the composite of the Čech maps of `X ⟶ B ⟶ D`, is the descended map of the
square of Čech nerves over `Y`. -/
theorem productCech_total {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))} {π : StackInGroupoids.Hom B D}
    {v : StackInGroupoids.Hom B (schemeStack Y)} {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt)
    (m : G.base.U ⟶ A.source.U) (em : SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v)
    (_ : T.chartComparison.sourceMap ≫ I.sourceMap = G.chartMap ≫ m) :
    let f := presentationCechMap (SDM Y) hS A
    let fπ := smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap T.chartComparison.baseComm
    let c := smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em
    let c₀ := smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm
    let p₁ := presentationCechMap hX hB G
    let ε := relativeCotangentAugmentation (SDM Y).isAlgebraicStack (𝟙 (schemeStack Y).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) A.source (SDM Y)
    let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let η := inducedEtaleRingedToposMorphism t (SDM Y) hX
    ∀ (w : c ≫ f = fπ ≫ c₀)
      (δ₀ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed c)) ((Ringed c₀).comp (Ringed fπ))),
      δ₀.toGeometricIso.beta = Cmp f c ≪≫ eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
        (Cmp c₀ fπ).symm →
      ∃ (δ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed (p₁ ≫ c)))
          ((Ringed c₀).comp ((Ringed fπ).comp (Ringed p₁))))
        (e : RingedToposMorphism.Iso (ε.comp (Ringed (p₁ ≫ c))) (η.comp ε'))
        (κ : (ringedToposTotalLeftPullback _ _ (Ringed (p₁ ≫ c))).obj
            (ringedToposCotangentComplex.{1} (Ringed f)) ≅
          (ringedToposTotalLeftPullback _ _ (Ringed p₁)).obj
            ((ringedToposTotalLeftPullback _ _ (Ringed c)).obj
              (ringedToposCotangentComplex.{1} (Ringed f)))),
        ringedToposCotangentBaseChange.{1} (Ringed f) ((Ringed fπ).comp (Ringed p₁)) (Ringed c₀)
            (Ringed (p₁ ≫ c)) δ =
          κ.hom ≫ (ringedToposTotalLeftPullback _ _ (Ringed p₁)).map
              (ringedToposCotangentBaseChange.{1} (Ringed f) (Ringed fπ) (Ringed c₀) (Ringed c) δ₀) ≫
            cechCompositeCotangentMap fπ p₁ ∧
        ringedToposCotangentDescendedMap ε ε' η (Ringed (p₁ ≫ c)) (Ringed c₀) (Ringed f)
            ((Ringed fπ).comp (Ringed p₁)) e δ =
          (RelativeDmCotangentDescent (SDM Y) hX hS hD (schemeStackMap y) (p.vcomp π) t d dt A F).val ≫
            dmCotangentToCechComposite hX hB hD G F T.chartComparison := by
  have hSeq : T.chartComparison.sourceMap ≫ I.sourceMap = G.chartMap ≫ m := by assumption
  intro f fπ c c₀ p₁ ε ε' η w δ₀ hδ₀
  have hCech := productCechSourceMaps_agree hX hB hD hS A G F T I m em hSeq
  have HI := I.totalSquares (SDM Y) hX hS hD
  have HJ := T.chartComparison.totalSquares hX hX hD hB
  obtain ⟨δ, σP, κ, h₁, h₂⟩ := exists_cotangentBaseChange_unit f c₀
    (presentationCechMap hX hD F) _ _ (p₁ ≫ c) fπ p₁ c hCech rfl HI.1.choose HJ.1.choose w
    HI.1.choose_spec.choose HJ.1.choose_spec.choose δ₀
    HI.1.choose_spec.choose_spec HJ.1.choose_spec.choose_spec hδ₀
  obtain ⟨e, he⟩ := exists_productCechDescent_square hX hB hD hS A G F T I m em δ σP h₁
  exact ⟨δ, e, κ, h₂, he⟩

end HodgeAtoms.Stack
