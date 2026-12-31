module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.etale_two_cell_section_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.evaluation_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

/-!
# The map around a square of stacks on sections pulled back along section pairs

In a square of Deligne-Mumford stacks, the map of pullbacks around the square takes a section
pulled back along two successive section pairs of one side to the value of the given map pulled
back along two successive section pairs of the other side with the same composite.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
/-- The map from a sheafified representable given by a section. -/
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)

set_option quotPrecheck false in
local notation "Jet" X:max => etaleTopology (StackInGroupoids.toSchPseudofunctor X)

set_option quotPrecheck false in
local notation "Rep" X:max V:max =>
  (presheafToSheaf (etaleTopology (StackInGroupoids.toSchPseudofunctor X)) (Type _)).obj
    (yoneda.obj V)

/-- Two successive section pairs on one side of a square and two on the other side with the same
composite give matching points of the two iterated inverse images. -/
theorem etaleSquareIso_alpha_sectionPairs {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (f : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : F'.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (i' : F'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) (c : g ≫ i ≅ i' ≫ f)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (σ' : (sectionPairPresheaf f V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W))
    (H : (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫ Bicategory.whiskerLeftIso W.v c⟩ :
          (sectionPairPresheaf (i' ≫ f) V hX hF').obj (op W)) =
      etaleCompositeSectionPair f i' hX hX' hF' V V' W σ' τ') :
    ((etaleRingedToposSquareIso hF hX hF' hX' i f g i' c).toGeometricIso.alpha.hom.app
        (Rep X V)).hom.app (op W)
      (((inducedEtaleRingedToposMorphism g hF hF').geometric.L.map
        (SecMap (Jet F) U ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj (Rep X V))
          ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ))).hom.app (op W)
        ((sectionPairsToEtaleInverseImage hF hF' g U).hom.app (op W) τ)) =
      ((inducedEtaleRingedToposMorphism i' hX' hF').geometric.L.map
        (SecMap (Jet X') V' ((inducedEtaleRingedToposMorphism f hX hX').geometric.L.obj (Rep X V))
          ((sectionPairsToEtaleInverseImage hX hX' f V).hom.app (op V') σ'))).hom.app (op W)
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ') := by
  let Q := Rep X V
  let L := (inducedEtaleRingedToposMorphism g hF hF').geometric.L
  let L' := (inducedEtaleRingedToposMorphism i' hX' hF').geometric.L
  let c₁ := etaleCompositionGeometricInverseImageIso i g hX hF hF'
  let c₂ := etaleCompositionGeometricInverseImageIso f i' hX hX' hF'
  let t := (etaleRingedToposTwoCellIso hX hF' c).toGeometricIso.alpha
  have s₁ := etaleCompositionGeometricInverseImageIso_inv_sections i g hX hF hF' V U W σ τ
  have s₂ := etaleCompositionGeometricInverseImageIso_inv_sections f i' hX hX' hF' V V' W σ' τ'
  have hα : (etaleRingedToposSquareIso hF hX hF' hX' i f g i' c).toGeometricIso.alpha.hom.app Q =
      c₁.inv.app Q ≫ t.hom.app Q ≫ c₂.hom.app Q := by
    rw [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
      ringedToposIsoSymm_alpha, etaleRingedToposCompositionIso_toGeometricIso_alpha,
      etaleRingedToposCompositionIso_toGeometricIso_alpha]
    rfl
  have s₃ : (t.hom.app Q).hom.app (op W)
      ((sectionPairsToEtaleInverseImage hX hF' (g ≫ i) V).hom.app (op W)
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ)) =
      (sectionPairsToEtaleInverseImage hX hF' (i' ≫ f) V).hom.app (op W)
        (etaleCompositeSectionPair f i' hX hX' hF' V V' W σ' τ') :=
    (etaleRingedToposTwoCellIso_alpha_sectionPairs hX hF' c V W _).trans
      (congrArg ((sectionPairsToEtaleInverseImage hX hF' (i' ≫ f) V).hom.app (op W)) H)
  -- a section and the map it gives determine each other
  have ev : ∀ {G : Sheaf (Jet F') (Type (u + 1))} (a b : G.obj.obj (op W)),
      SecMap (Jet F') W G a = SecMap (Jet F') W G b → a = b := fun a b h =>
    yonedaEquiv.symm.injective
      (((sheafificationAdjunction (Jet F') (Type (u + 1))).homEquiv _ _).symm.injective h)
  have r₁ := (congrArg₂ (fun x y => x ≫ L.map y ≫ c₁.inv.app Q)
    (sheafifiedYonedaMap_comp (Jet F') (U := W) (F := (sectionPairFunctor g hF hF').obj U) τ
      (sectionPairsToEtaleInverseImage hF hF' g U))
    (sheafifiedYonedaMap_comp (Jet F) (U := U) (F := (sectionPairFunctor i hX hF).obj V) σ
      (sectionPairsToEtaleInverseImage hX hF i V))).symm.trans
    (s₁.trans (sheafifiedYonedaMap_comp (Jet F') _
      (sectionPairsToEtaleInverseImage hX hF' (g ≫ i) V)))
  have r₂ := (congrArg₂ (fun x y => x ≫ L'.map y ≫ c₂.inv.app Q)
    (sheafifiedYonedaMap_comp (Jet F') (U := W) (F := (sectionPairFunctor i' hX' hF').obj V') τ'
      (sectionPairsToEtaleInverseImage hX' hF' i' V'))
    (sheafifiedYonedaMap_comp (Jet X') (U := V') (F := (sectionPairFunctor f hX hX').obj V) σ'
      (sectionPairsToEtaleInverseImage hX hX' f V))).symm.trans
    (s₂.trans (sheafifiedYonedaMap_comp (Jet F') _
      (sectionPairsToEtaleInverseImage hX hF' (i' ≫ f) V)))
  have p₁ := ev _ _ ((sheafifiedYonedaMap_comp (Jet F') _ (L.map _ ≫ c₁.inv.app Q)).symm.trans r₁)
  have p₂ := ev _ _ ((sheafifiedYonedaMap_comp (Jet F') _ (L'.map _ ≫ c₂.inv.app Q)).symm.trans r₂)
  rw [hα]
  refine (congrArg (fun z => (c₂.hom.app Q).hom.app (op W) ((t.hom.app Q).hom.app (op W) z))
    p₁).trans ?_
  refine (congrArg ((c₂.hom.app Q).hom.app (op W)) (s₃.trans p₂.symm)).trans ?_
  exact congrArg (fun m : L'.obj _ ⟶ L'.obj _ => m.hom.app (op W)
    ((L'.map (SecMap (Jet X') V' _ ((sectionPairsToEtaleInverseImage hX hX' f V).hom.app
      (op V') σ'))).hom.app (op W)
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ')))
    (Iso.inv_hom_id_app c₂ Q)

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- In a square of Deligne-Mumford stacks, let `σ`, `τ` be section pairs along `i`, `g` and `σ'`,
`τ'` section pairs along `f`, `i'` with the same composite. The transpose along `g` of the map
around the square of `φ`, taken at the pullback along `σ` of a section `m` and then at `τ`, is the
value of the transpose of `φ` at `m`, taken at `σ'` and pulled back along `τ'`. -/
theorem squarePullbackMap_sectionPairs {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (σ' : (sectionPairPresheaf f V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W))
    (H : (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c⟩ :
          (sectionPairPresheaf (i'.vcomp f) V hX hF').obj (op W)) =
      etaleCompositeSectionPair f i' hX hX' hF' V V' W σ' τ')
    (m : M.val.obj (op V)) :
    evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing
            (StackInGroupoids.toSchPseudofunctor F'))) ⋙
          sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor F'))
            (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i' hX' hF').obj N))
        (inducedEtaleRingedToposMorphism g hF hF').geometric
        ((sectionPairsToEtaleInverseImage hF hF' g U).hom.app (op W) τ)
        (((dmModulePullbackAdj g hF hF').homEquiv _ _
          (squarePullbackMap hF hX hF' hX' i f g i' c φ)).val.app (op U)
          (evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing
            (StackInGroupoids.toSchPseudofunctor F))) ⋙
          sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor F))
            (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i hX hF).obj M))
            (inducedEtaleRingedToposMorphism i hX hF).geometric
            ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ)
            (((dmModulePullbackAdj i hX hF).unit.app M).val.app (op V) m))) =
      evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing
            (StackInGroupoids.toSchPseudofunctor F'))) ⋙
          sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor F'))
            (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback i' hX' hF').obj N))
        (inducedEtaleRingedToposMorphism i' hX' hF').geometric
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ')
        (((dmModulePullbackAdj i' hX' hF').unit.app N).val.app (op V')
          (evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing
            (StackInGroupoids.toSchPseudofunctor X'))) ⋙
          sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor X'))
            (forget AddCommGrpCat.{u + 1})).obj
          (N))
            (inducedEtaleRingedToposMorphism f hX hX').geometric
            ((sectionPairsToEtaleInverseImage hX hX' f V).hom.app (op V') σ')
            (((dmModulePullbackAdj f hX hX').homEquiv _ _ φ).val.app (op V) m))) := by
  have hpt := etaleSquareIso_alpha_sectionPairs hF hX hF' hX' i f g i' c V U V' W σ τ σ' τ' H
  have hsq := modulePullback_evaluation_square (inducedEtaleRingedToposMorphism i hX hF)
    (inducedEtaleRingedToposMorphism g hF hF') (inducedEtaleRingedToposMorphism f hX hX')
    (inducedEtaleRingedToposMorphism i' hX' hF')
    (etaleRingedToposSquareIso hF hX hF' hX' i f g i' c).toGeometricIso
    (dmModulePullbackAdj i hX hF) (dmModulePullbackAdj g hF hF') (dmModulePullbackAdj f hX hX')
    (dmModulePullbackAdj i' hX' hF') _ φ
    (toSheaf_dmModulePullbackSquare_conjugate hF hX hF' hX' i f g i' c _) _ _ _ _ hpt m
  have hS : squarePullbackMap hF hX hF' hX' i f g i' c φ =
      ((dmModulePullbackComp g i hF' hF hX ≪≫
          (by
            unfold dmModulePullback
            exact Sheaf.modulePullbackTwoIso.{u + 1}
              (etaleRingedToposTwoCellIso hX hF' c)) ≪≫
          (dmModulePullbackComp i' f hF' hX' hX).symm).hom.app M ≫
          (dmModulePullback i' hX' hF').map φ) := by
    rw [squarePullbackMap_def, etalePullbackTwoIso_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    rfl
  rw [hS]
  exact hsq

end HodgeAtoms
