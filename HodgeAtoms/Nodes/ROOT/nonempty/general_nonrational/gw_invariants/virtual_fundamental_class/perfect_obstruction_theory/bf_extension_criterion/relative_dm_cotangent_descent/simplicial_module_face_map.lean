module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.global_coproduct_epimorphism
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_actions.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false in
/-- A family of section maps natural in the target chart and pointwise linear on
section pairs defines a morphism into the étale module direct image. -/
@[blueprint "simplicial_face_module_hom"]
private theorem simplicialFaceModuleHom {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (A : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    let P := sectionPairFunctor g hX hY
    let G := inducedEtaleRingedToposMorphism g hX hY
    let F := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor)
      (forget AddCommGrpCat.{u+1})
    ∀ (b : ∀ W, A.val.obj (op W) → (P.obj W ⟶ F.obj B)),
      (∀ {W W'} (a : W' ⟶ W) x, b W' (A.val.map a.op x) = P.map a ≫ b W x) →
      (∀ W U (q : (P.obj W).obj.obj (op U)),
        let ev := fun x => show B.val.obj (op U) from (b W x).hom.app (op U) q
        (∀ x y, ev (x + y) = ev x + ev y) ∧
        (∀ (r : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op W)) x,
          ev (r • x) = (show (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj
            (op U) from cotangentPulledBackRingSections G.geometric G.structureMap
              ((sectionPairsToEtaleInverseImage hX hY g W).hom.app (op U) q) r) • ev x)) →
      ∃ t : A ⟶ (moduleDirectImage G).obj B, ∀ W x,
        (show P.obj W ⟶ F.obj B from t.val.app (op W) x) = b W x := by
  intro P G F b hn hl
  let N := (moduleDirectImage G).obj B
  let z (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : A.val.obj (op W)) :
      N.val.obj (op W) := b W x
  have hadd (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x y : A.val.obj (op W)) :
      z W (x + y) = z W x + z W y := by
    change b W (x+y) = (show P.obj W ⟶ F.obj B from z W x + z W y)
    ext U q
    have h := (chartPair_moduleOperations (X := Y) (S := X) g hX hY W U.unop q B).1
      (z W x) (z W y)
    exact ((hl W U.unop q).1 x y).trans h.symm
  have hsmul (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (r : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op W))
      (x : A.val.obj (op W)) : z W (r • x) = r • z W x := by
    let i := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
    have : IsIso i := isIso_toSheafify_structurePresheaf X
    obtain ⟨s, hs⟩ : ∃ s : globalFunctions W.V.obj, i.app (op W) s = r :=
      ⟨inv (i.app (op W)) r, ConcreteCategory.congr_hom (IsIso.inv_hom_id (i.app (op W))) r⟩
    subst r
    change b W _ = (show P.obj W ⟶ F.obj B from
      (show (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op W)
        from i.app (op W) s) • z W x)
    ext U q
    have h := (chartPair_moduleOperations (X := Y) (S := X) g hX hY W U.unop q B).2 s (z W x)
    refine Eq.trans ((hl W U.unop q).2 (i.app (op W) s) x) ?_
    have he := (sectionPairRingEvaluation g hX hY).2 W U.unop q s
    dsimp only [i, G]
    erw [he]
    exact h.symm
  let t : A ⟶ N := ⟨{
    app := fun W => @ModuleCat.ofHom _ _ (A.val.obj W) (N.val.obj W)
      _ (A.val.obj W).isModule _ (N.val.obj W).isModule {
      toFun := z W.unop
      map_add' := hadd W.unop
      map_smul' := hsmul W.unop }
    naturality := by
      intro W W' a
      ext x
      exact hn a.unop x }⟩
  exact ⟨t, fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a direct image at a section pair just applies the represented morphism. -/
@[blueprint "simplicial_face_pair_evaluation"]
theorem simplicialFacePairEvaluation {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (G : Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W))
    (s : (sectionPairFunctor g hX hX').obj V ⟶ G) :
    evaluateDirectImageSection (F := G) (inducedEtaleRingedToposMorphism g hX hX').geometric
      ((sectionPairsToEtaleInverseImage hX hX' g V).hom.app (op W) q) s =
      s.hom.app (op W) q := by
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology X'.toSchPseudofunctor
  let E := AlgebraicSpaceEtaleObject X.toSchPseudofunctor
  let P := sectionPairFunctor g hX hX'
  let η := inducedEtaleRingedToposMorphism g hX hX'
  have : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  have : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  have : HasBinaryProducts E := etaleSite_hasBinaryProducts X hX
  have : HasPullbacks E := etaleSite_hasPullbacks X.toSchPseudofunctor
  have : PreservesLimitsOfShape (Discrete WalkingPair) P :=
    sectionPairFunctor_preservesBinaryProducts g hX hX'
  have : PreservesLimitsOfShape WalkingCospan P := sectionPairFunctor_preservesPullbacks g hX hX'
  have : Epi (Sigma.desc fun c : E => terminal.from (P.obj c)) :=
    sectionPair_globalCoproductEpi g hX hX'
  have hsieve : ∀ (c : E) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : E, {a : d ⟶ c // S.arrows a}) => P.map i.2.1) := by
    intro c S hS
    have hcov := sectionPair_coveringSieve_epi g hX hX' c S hS
    let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      Sigma.ι (fun j : Σ d : E, {a : d ⟶ c // S.arrows a} => P.obj j.1)
        ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
    apply epi_of_epi_fac (f := reindex) (h := Sigma.desc
      (fun i : (S.arrows.uncurry : Type _) => P.map i.1.2))
    apply Sigma.hom_ext
    intro i
    simp [reindex]
  have hstep := (f_u_representable_eval J K P hsieve).2 G V s
  rw [inverse_image_sheafified_representable_inv] at hstep
  rw [sectionPairsToEtaleInverseImage_eq]
  exact congrArg (fun (m : P.obj V ⟶ G) => m.hom.app (op W) q) hstep

set_option backward.isDefEq.respectTransparency false in
/-- An étale section pair specifies a total arrow, naturally in both charts. -/
@[blueprint "simplicial_face_section_pair_arrows"]
theorem simplicialFaceArrows
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let P := sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k))
    ∃ ar : ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k)), (P.obj W).obj.obj (op U) →
          ((Incl D k).obj U ⟶ (Incl D n).obj W),
      (∀ W U q, (ar W U q).hom.right = φ ∧ (ar W U q).hom.left = q.1) ∧
      (∀ W {U V} (a : V ⟶ U) q, ar W V ((P.obj W).obj.map a.op q) =
        (Incl D k).map a ≫ ar W U q) ∧
      (∀ {W W'} (a : W ⟶ W') U q, ar W' U ((P.map a).hom.app (op U) q) =
        ar W U q ≫ (Incl D n).map a) := by
  classical
  intro P
  have hpair : ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
      (q : (P.obj W).obj.obj (op U)),
      ∃ f : (Incl D k).obj U ⟶ (Incl D n).obj W,
        f.hom.right = φ ∧ f.hom.left = q.1 := by
    intro W U q
    refine ⟨ObjectProperty.homMk ⟨q.1, φ, ?_⟩, rfl, rfl⟩
    apply InducedCategory.hom_ext
    ext A x
    exact Discrete.eq_of_hom ((q.2.hom.as.app (.mk A)).toNatTrans.app ⟨⟨x⟩⟩)
  let ar (W : Chart (D.obj n)) (U : Chart (D.obj k)) (q : (P.obj W).obj.obj (op U)) :=
    Classical.choose (hpair W U q)
  have ar_spec (W : Chart (D.obj n)) (U : Chart (D.obj k)) (q : (P.obj W).obj.obj (op U)) :
      (ar W U q).hom.right = φ ∧ (ar W U q).hom.left = q.1 :=
    Classical.choose_spec (hpair W U q)
  have ar_res (W : Chart (D.obj n)) {U V : Chart (D.obj k)} (a : V ⟶ U)
      (q : (P.obj W).obj.obj (op U)) :
      ar W V ((P.obj W).obj.map a.op q) = (Incl D k).map a ≫ ar W U q := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · rw [(ar_spec _ _ _).2]
      change _ = ((Incl D k).map a).hom.left ≫ (ar W U q).hom.left
      rw [(ar_spec _ _ _).2]
      have e : ((Incl D k).map a).hom.left = a.φ := by
        apply InducedCategory.hom_ext
        exact eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf (Y := D) k a)
      rw [e]
      exact sectionPairPresheaf_map_fst (X := ofAlgSpace (D.obj n))
        (X' := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) W a q
    · rw [(ar_spec _ _ _).1]
      change φ = ((Incl D k).map a).hom.right ≫ (ar W U q).hom.right
      erw [eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree (Y := D) k a),
        Category.id_comp, (ar_spec W U q).1]
  refine ⟨ar, ar_spec, ar_res, ?_⟩
  intro W W' a U q
  apply ObjectProperty.hom_ext
  apply Comma.hom_ext
  · rw [(ar_spec _ _ _).2]
    change _ = (ar W U q).hom.left ≫ ((Incl D n).map a).hom.left
    rw [(ar_spec _ _ _).2]
    have e : ((Incl D n).map a).hom.left = a.φ := by
      apply InducedCategory.hom_ext
      exact eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf (Y := D) n a)
    rw [e]
    exact sectionPairFunctor_map_fst (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
      (SpaceMap (D.map φ)) (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) a U q
  · rw [(ar_spec _ _ _).1]
    change φ = (ar W U q).hom.right ≫ ((Incl D n).map a).hom.right
    erw [eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree (Y := D) n a),
      Category.comp_id, (ar_spec W U q).1]

set_option backward.isDefEq.respectTransparency false in
/-- Objectwise module direct-image maps defined by restriction along the face arrows. -/
@[blueprint "simplicial_face_section_map"]
private theorem simplicialFaceSectionMap
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    (∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
      (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
      (q : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
      (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : (SimplicialSpaceEtaleSite.structureSheaf D).obj.obj (op ((Incl D n).obj W)),
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x) =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op x)) →
    let P := sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k))
    let Rn := SimplicialSpaceEtaleSite.degreeModuleRestriction D n
    let Rk := SimplicialSpaceEtaleSite.degreeModuleRestriction D k
    let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
      sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
    ∃ ar : ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k)), (P.obj W).obj.obj (op U) →
          ((Incl D k).obj U ⟶ (Incl D n).obj W),
      (∀ W U q, (ar W U q).hom.right = φ ∧ (ar W U q).hom.left = q.1) ∧
      ∀ M : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
      ∃ b : ∀ W, (Rn.obj M).val.obj (op W) → (P.obj W ⟶ F.obj (Rk.obj M)),
        (∀ {W W'} (a : W' ⟶ W) x, b W' ((Rn.obj M).val.map a.op x) = P.map a ≫ b W x) ∧
        (∀ W U (q : (P.obj W).obj.obj (op U)),
          let ev := fun x => show (Rk.obj M).val.obj (op U) from (b W x).hom.app (op U) q
          (∀ x y, ev (x + y) = ev x + ev y) ∧
          (∀ (r : (ringCatSheaf (Ring (D.obj n))).obj.obj (op W)) x,
            ev (r • x) = (show (ringCatSheaf (Ring (D.obj k))).obj.obj (op U)
              from cotangentPulledBackRingSections g.geometric g.structureMap
                ((sectionPairsToEtaleInverseImage
                  (algebraicSpace_isDeligneMumford (D.obj n))
                  (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app
                    (op U) q) r) • ev x)) ∧
        ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k)) (q : (P.obj W).obj.obj (op U))
          (x : (Rn.obj M).val.obj (op W)),
          (b W x).hom.app (op U) q =
            ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M).inv.val.app
              (op U) (M.val.map (ar W U q).op
                (((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M).hom.val.app
                  (op W) x)) := by
  classical
  intro g hcompat P Rn Rk F
  obtain ⟨ar, ar_spec, ar_res, ar_post⟩ := simplicialFaceArrows (D := D) φ
  refine ⟨ar, ar_spec, ?_⟩
  intro M
  let Mn := Rn.obj M
  let Mk := Rk.obj M
  let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
  let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
  let pairMap : ∀ (W : Chart (D.obj n)) (x : Mn.val.obj (op W)),
      (P.obj W) ⟶ F.obj Mk := by
    intro W x
    let app (U : (Chart (D.obj k))ᵒᵖ) :
        (P.obj W).obj.obj U ⟶ (F.obj (Rk.obj M)).obj.obj U :=
      { hom' := { toFun := fun (q : (P.obj W).obj.obj U) =>
      let f := ar W U.unop q
      (F.map ek.inv).hom.app U (M.val.map f.op (en.hom.val.app (op W) x)) } }
    let α : (P.obj W).obj ⟶ (F.obj Mk).obj :=
      { app := app
        naturality := by
          intro U V a
          ext q
          let f := ar W U.unop q
          let y := en.hom.val.app (op W) x
          change ek.inv.val.app V
            (M.val.map (ar W V.unop ((P.obj W).obj.map a q)).op y) =
              Mk.val.map a (ek.inv.val.app U (M.val.map f.op y))
          rw [← PresheafOfModules.naturality_apply]
          erw [ar_res W a.unop q, op_comp, PresheafOfModules.map_comp_apply]
          rfl }
    exact ObjectProperty.homMk α
  have hn : ∀ {W W' : Chart (D.obj n)} (a : W' ⟶ W) (x : Mn.val.obj (op W)),
      pairMap W' (Mn.val.map a.op x) = P.map a ≫ pairMap W x := by
    intro W W' a x
    ext U q
    change ek.inv.val.app U (M.val.map (ar W' U.unop q).op
        (en.hom.val.app (op W') (Mn.val.map a.op x))) =
      ek.inv.val.app U (M.val.map (ar W U.unop ((P.map a).hom.app U q)).op
        (en.hom.val.app (op W) x))
    rw [PresheafOfModules.naturality_apply, ar_post, op_comp, PresheafOfModules.map_comp_apply]
    rfl
  refine ⟨pairMap, hn, ?_, fun _ _ _ _ => rfl⟩
  intro W U q ev
  let f := ar W U q
  constructor
  · intro x y
    change ek.inv.val.app (op U) (M.val.map f.op (en.hom.val.app (op W) (x+y))) =
      ek.inv.val.app (op U) (M.val.map f.op (en.hom.val.app (op W) x)) +
      ek.inv.val.app (op U) (M.val.map f.op (en.hom.val.app (op W) y))
    simp only [map_add]
  · intro r x
    let a := (simplicialDegreeStructureSheafIso (X := D) n).hom.app (op W) r
    let r' : (ringCatSheaf (Ring (D.obj k))).obj.obj (op U) :=
      cotangentPulledBackRingSections g.geometric g.structureMap
        ((sectionPairsToEtaleInverseImage
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app
            (op U) q) r
    have hr : (SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op a =
        (simplicialDegreeStructureSheafIso (X := D) k).hom.app (op U) r' := by
      have hc := hcompat W U f (ar_spec _ _ _).1 q (ar_spec _ _ _).2 a
      dsimp only [a] at hc
      erw [Iso.hom_inv_id_app_apply] at hc
      have he : r' = (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
          ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op a) := hc
      erw [he, Iso.inv_hom_id_app_apply]
    change ek.inv.val.app (op U) (M.val.map f.op (en.hom.val.app (op W) (r • x))) =
      r' • ek.inv.val.app (op U) (M.val.map f.op (en.hom.val.app (op W) x))
    erw [← map_smul (ek.inv.val.app (op U)).hom r',
      map_smul (en.hom.val.app (op W)).hom r x]
    apply congrArg (ek.inv.val.app (op U))
    refine (M.val.map_smul f.op a (en.hom.val.app (op W) x)).trans ?_
    exact congrArg (fun c : (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.obj
      (op ((Incl D k).obj U)) => c • (show M.val.obj (op ((Incl D k).obj U))
        from M.val.map f.op (en.hom.val.app (op W) x))) hr

set_option backward.isDefEq.respectTransparency false in
/-- A square of morphisms to direct images commutes if its section maps commute. -/
@[blueprint "simplicial_face_direct_image_square"]
private theorem simplicialFaceDirectImageSquare {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {A A' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {B B' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (u : A ⟶ A') (v : B ⟶ B') :
    let P := sectionPairFunctor g hX hY
    let Δ := moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)
    let F := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})
    ∀ (b : ∀ W, A.val.obj (op W) → (P.obj W ⟶ F.obj B))
      (b' : ∀ W, A'.val.obj (op W) → (P.obj W ⟶ F.obj B'))
      (t : A ⟶ Δ.obj B) (t' : A' ⟶ Δ.obj B'),
      (∀ W x, (show P.obj W ⟶ F.obj B from t.val.app (op W) x) = b W x) →
      (∀ W x, (show P.obj W ⟶ F.obj B' from t'.val.app (op W) x) = b' W x) →
      (∀ (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ) x, b' W.unop (u.val.app W x) = b W.unop x ≫ F.map v) →
      u ≫ t' = t ≫ Δ.map v := by
  intro P Δ F b b' t t' ht ht' h
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  ext x
  refine (ht' W.unop (u.val.app W x)).trans ((h W x).trans ?_)
  refine Eq.trans ?_ (inducedEtaleDirectImage_map_apply g hX hY v W.unop (t.val.app W x)).symm
  exact (congrArg (fun r : P.obj W.unop ⟶ F.obj B => r ≫ F.map v) (ht W.unop x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The underlying mate of the adjoint transpose recovers section-pair values. -/
@[blueprint "simplicial_face_mate_evaluation"]
private theorem simplicialFaceMateEvaluation {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (A : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    let P := sectionPairFunctor g hX hY
    let G := inducedEtaleRingedToposMorphism g hX hY
    let F := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})
    let adj := modulePullbackDirectImageAdjunction _ _ G
    ∀ (t : A ⟶ (moduleDirectImage G).obj B)
      (b : ∀ W, A.val.obj (op W) → (P.obj W ⟶ F.obj B)),
      (∀ W x, (show P.obj W ⟶ F.obj B from t.val.app (op W) x) = b W x) →
      ∀ W U (q : (P.obj W).obj.obj (op U)) (x : A.val.obj (op W)),
        evaluateDirectImageSection (F := F.obj B) G.geometric
          ((sectionPairsToEtaleInverseImage hX hY g W).hom.app (op U) q)
          ((modulePullbackMateOnTypes G A B ((adj.homEquiv A B).symm t)).hom.app (op W) x) =
            (b W x).hom.app (op U) q := by
  intro P G F adj t b ht W U q x
  have he : modulePullbackMateOnTypes G A B ((adj.homEquiv A B).symm t) =
      (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map t := by
    refine (modulePullbackMateOnTypes_apply G A B ((adj.homEquiv A B).symm t)).trans ?_
    erw [(adj.homEquiv A B).apply_symm_apply t]
    exact Category.comp_id _
  rw [he]
  exact (simplicialFacePairEvaluation g hX hY (F.obj B) W U q (t.val.app (op W) x)).trans
    (congrArg (fun l : P.obj W ⟶ F.obj B => l.hom.app (op U) q) (ht W x))

set_option backward.isDefEq.respectTransparency false in
/-- Transporting total restriction to the two degrees commutes with a module morphism. -/
@[blueprint "simplicial_face_section_naturality"]
private theorem simplicialFaceSectionNaturality
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ}
    {M N : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (u : M ⟶ N) (W : Chart (D.obj n)) (U : Chart (D.obj k))
    (f : (Incl D k).obj U ⟶ (Incl D n).obj W) :
    let Rn := SimplicialSpaceEtaleSite.degreeModuleRestriction D n
    let Rk := SimplicialSpaceEtaleSite.degreeModuleRestriction D k
    let en := eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)
    let ek := eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)
    ∀ x : (Rn.obj M).val.obj (op W),
      (ek.app N).inv.val.app (op U) (N.val.map f.op
        ((en.app N).hom.val.app (op W) ((Rn.map u).val.app (op W) x))) =
      (Rk.map u).val.app (op U) ((ek.app M).inv.val.app (op U)
        (M.val.map f.op ((en.app M).hom.val.app (op W) x))) := by
  intro Rn Rk en ek x
  have hn := congrArg (fun l => l.val.app (op W) x) (en.hom.naturality u)
  have hk := congrArg (fun l => l.val.app (op U)
    (M.val.map f.op ((en.app M).hom.val.app (op W) x))) (ek.inv.naturality u)
  dsimp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at hn hk
  erw [hn, ← hk]
  exact congrArg ((ek.app N).inv.val.app (op U))
    (PresheafOfModules.naturality_apply u.val f.op ((en.app M).hom.val.app (op W) x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A natural family of section maps represented in the module direct image
transposes to a natural map of pullbacks with the given section values. -/
@[blueprint "simplicial_face_natural_transpose"]
private theorem simplicialFaceNaturalTranspose {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {I : Type*} [Category I]
    (A : I ⥤ SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (B : I ⥤ SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    let P := sectionPairFunctor g hX hY
    let G := inducedEtaleRingedToposMorphism g hX hY
    let F := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})
    ∀ (b : ∀ M W, (A.obj M).val.obj (op W) → (P.obj W ⟶ F.obj (B.obj M))),
      (∀ M, ∃ t : A.obj M ⟶ (moduleDirectImage G).obj (B.obj M), ∀ W x,
        (show P.obj W ⟶ F.obj (B.obj M) from t.val.app (op W) x) = b M W x) →
      (∀ {M N} (v : M ⟶ N) (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ) x,
        b N W.unop ((A.map v).val.app W x) = b M W.unop x ≫ F.map (B.map v)) →
      ∃ τ : A ⋙ modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor) G ⟶ B,
        ∀ M W U (q : (P.obj W).obj.obj (op U)) (x : (A.obj M).val.obj (op W)),
          evaluateDirectImageSection (F := F.obj (B.obj M)) G.geometric
            ((sectionPairsToEtaleInverseImage hX hY g W).hom.app (op U) q)
            ((modulePullbackMateOnTypes G (A.obj M) (B.obj M) (τ.app M)).hom.app (op W) x) =
              (b M W x).hom.app (op U) q := by
  intro P G F b hex hn
  choose t ht using hex
  let β : A ⟶ B ⋙ moduleDirectImage G :=
    { app := t
      naturality := fun {M N} v =>
        simplicialFaceDirectImageSquare g hX hY (A.map v) (B.map v)
          (b M) (b N) (t M) (t N) (ht M) (ht N) (hn v) }
  let adj := modulePullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor) G
  let τ : A ⋙ modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor) G ⟶ B :=
    { app := fun M => (adj.homEquiv (A.obj M) (B.obj M)).symm (β.app M)
      naturality := by
        intro M N v
        change (modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor) G).map (A.map v) ≫ (adj.homEquiv _ _).symm (β.app N) =
          (adj.homEquiv _ _).symm (β.app M) ≫ B.map v
        rw [← Adjunction.homEquiv_naturality_left_symm, β.naturality,
          CategoryTheory.Functor.comp_map, Adjunction.homEquiv_naturality_right_symm] }
  exact ⟨τ, fun M => simplicialFaceMateEvaluation g hX hY (A.obj M) (B.obj M)
    (t M) (b M) (ht M)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of a total module along a face, transposed to module pullback. -/
@[blueprint "simplicial_module_face_map"]
theorem simplicialModule_faceMap
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let G := modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g
    (∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
      (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
      (q : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
      (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : (SimplicialSpaceEtaleSite.structureSheaf D).obj.obj (op ((Incl D n).obj W)),
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x) =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op x)) →
    ∃ (τ : SimplicialSpaceEtaleSite.degreeModuleRestriction D n ⋙ G ⟶
        SimplicialSpaceEtaleSite.degreeModuleRestriction D k),
      ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
        let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
        let t := modulePullbackMateOnTypes g Mn Mk (τ.app M)
        let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
        let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
        ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
          (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
          (q : ((sectionPairFunctor (SpaceMap (D.map φ))
            (algebraicSpace_isDeligneMumford (D.obj n))
            (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
          (_ : f.hom.left = q.1),
        let p := (sectionPairsToEtaleInverseImage
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
        ∀ x : M.val.obj (op ((Incl D n).obj W)),
          let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
            sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
          ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
            (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x := by
  intro g G hcompat
  classical
  obtain ⟨ar, ar_spec, hβ_ex⟩ := simplicialFaceSectionMap (D := D) φ hcompat
  let Rn := SimplicialSpaceEtaleSite.degreeModuleRestriction D n
  let Rk := SimplicialSpaceEtaleSite.degreeModuleRestriction D k
  choose b hb using hβ_ex
  have hex (M : SheafOfModules.{u+1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) :=
    simplicialFaceModuleHom (X := ofAlgSpace (D.obj n)) (Y := ofAlgSpace (D.obj k))
      (SpaceMap (D.map φ)) (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (Rn.obj M) (Rk.obj M) (b M)
      (hb M).1 (hb M).2.1
  have hnat : ∀ {M N : SheafOfModules.{u+1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))} (u : M ⟶ N)
      (W : (Chart (D.obj n))ᵒᵖ) x,
      b N W.unop ((Rn.map u).val.app W x) = b M W.unop x ≫
        (SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
          sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u+1})).map
            (Rk.map u) := by
    intro M N u W x
    ext U q
    have h := simplicialFaceSectionNaturality (D := D) (k := k) (n := n)
      u W.unop U.unop (ar W.unop U.unop q) x
    exact ((hb N).2.2 W.unop U.unop q ((Rn.map u).val.app W x)).trans
      (h.trans (congrArg ((Rk.map u).val.app U) ((hb M).2.2 W.unop U.unop q x)).symm)
  obtain ⟨τ, hτ⟩ := simplicialFaceNaturalTranspose (X := ofAlgSpace (D.obj n))
    (Y := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ)) (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k)) Rn Rk b hex hnat
  refine ⟨τ, ?_⟩
  intro M Mn Mk t en ek W U f hf q hq p x F'
  have hfa : ar W U q = f := by
    apply ObjectProperty.hom_ext
    exact Comma.hom_ext _ _ ((ar_spec W U q).2.trans hq.symm)
      ((ar_spec W U q).1.trans hf.symm)
  let y := en.inv.val.app (op W) x
  have he := hτ M W U q y
  have hvalue := he.trans ((hb M).2.2 W U q y)
  refine (congrArg (ek.hom.val.app (op U)) hvalue).trans ?_
  have hen : en.hom.val.app (op W) y = x :=
    congrArg (fun m => m.val.app (op W) x) en.inv_hom_id
  erw [hen, hfa]
  exact congrArg (fun m => m.val.app (op U) (M.val.map f.op x)) ek.inv_hom_id

end HodgeAtoms.Stack
