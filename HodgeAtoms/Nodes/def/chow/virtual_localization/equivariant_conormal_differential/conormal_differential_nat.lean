module

public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.dmConormalBaseChangeRingMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.inverse_image_section_locally_pulled_back
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.evaluation_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.IsDmConormalBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false

section Helpers

private theorem eval_moduleDirectImage_map {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S) {M N : SheafOfModules.{w} (ringCatSheaf S)} (c : M ⟶ N)
    {V : C} {U : D}
    (a : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (s : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op V)) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj N)
        φ.geometric a (((Sheaf.moduleDirectImage φ).map c).val.app (op V) s) =
      c.val.app (op U)
        (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M)
          φ.geometric a s) := by
  erw [Sheaf.moduleDirectImage_map_app φ c (op V)]
  exact evaluateDirectImageSection_map φ.geometric
    ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map c) a s

private theorem ringed_unit_eq_geometric_unit {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w}) (W : C) (s : A.obj.obj (op W)) :
    let t := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
      (𝟙 ((Sheaf.ringedInverseImage g).obj A))
    (t.hom.app (op W) s : (g.R.obj (g.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj A))).obj.obj (op W)) =
      (g.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj A)).hom.app (op W) s := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let : Limits.PreservesFiniteProducts g.L := inferInstance
  let : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts g.R := inferInstance
  let : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  let : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  let E₁ := Sheaf.sheafCommRingEquivCommRingObj J
  let E₂ := Sheaf.sheafCommRingEquivCommRingObj K
  let L' := (finiteProductCommRingObjectTransport.1 (Sheaf J (Type w)) (Sheaf K (Type w)) g.L).1
  let R' := (finiteProductCommRingObjectTransport.1 (Sheaf K (Type w)) (Sheaf J (Type w)) g.R).1
  let tr := finiteProductCommRingObjectTransport.2.2.2.2
    (Sheaf J (Type w)) (Sheaf K (Type w)) g.L g.R g.adj
  let a : L' ⊣ R' := tr.1
  have hU : (a.unit.app (E₁.functor.obj A)).hom =
      g.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj A) :=
    eq_of_heq (tr.2.2.2.1 (E₁.functor.obj A))
  have hA := congrArg (fun m => m.hom.app (op W) s) hU
  have h1 : (E₂.symm.toAdjunction.homEquiv (L'.obj (E₁.functor.obj A))
      (E₂.inverse.obj (L'.obj (E₁.functor.obj A))))
      (𝟙 (E₂.inverse.obj (L'.obj (E₁.functor.obj A)))) =
      𝟙 (L'.obj (E₁.functor.obj A)) := by
    ext; rfl
  have h2 : a.homEquiv (E₁.functor.obj A) (L'.obj (E₁.functor.obj A))
      (𝟙 (L'.obj (E₁.functor.obj A))) = a.unit.app (E₁.functor.obj A) := by
    rw [Adjunction.homEquiv_unit]
    erw [R'.map_id, Category.comp_id]
  have hComp : (((E₁.toAdjunction.comp a).comp E₂.symm.toAdjunction).homEquiv A
      (E₂.inverse.obj (L'.obj (E₁.functor.obj A)))
      (𝟙 (E₂.inverse.obj (L'.obj (E₁.functor.obj A))))).hom.app (op W) s =
      ((a.unit.app (E₁.functor.obj A)).hom).hom.app (op W) s := by
    erw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
    change ((E₁.toAdjunction.homEquiv A _) ((a.homEquiv (E₁.functor.obj A) _)
        ((E₂.symm.toAdjunction.homEquiv (L'.obj (E₁.functor.obj A)) _)
          (𝟙 (E₂.inverse.obj (L'.obj (E₁.functor.obj A))))))).hom.app (op W) s = _
    erw [h1, h2]
    rfl
  exact hComp.trans hA

private theorem pulledBackRingSections_comm {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K)
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : (Sheaf.ringedInverseImage g).obj A ⟶ A')
    (β : (Sheaf.ringedInverseImage g).obj B ⟶ B')
    (hcomm : (Sheaf.ringedInverseImage g).map φ ≫ β = α ≫ φ')
    {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    (cotangentPulledBackRingSections g β p).comp (φ.hom.app (op V)).hom =
      (φ'.hom.app (op U)).hom.comp (cotangentPulledBackRingSections g α p) := by
  ext r
  let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g
  let t_a := adj.homEquiv A A' α
  let t_b := adj.homEquiv B B' β
  have hcomm_adj : φ ≫ t_b = t_a ≫ (Sheaf.ringedDirectImage g).map φ' := by
    have h1 := congrArg (adj.homEquiv A B') hcomm
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right] at h1
    exact h1
  have hval := congrArg (fun m : A ⟶ (Sheaf.ringedDirectImage g).obj B' =>
    m.hom.app (op V) r) hcomm_adj
  change t_b.hom.app (op V) (φ.hom.app (op V) r) =
    ((Sheaf.ringedDirectImage g).map φ').hom.app (op V) (t_a.hom.app (op V) r) at hval
  have hb := (cotangentPulledBackRingSections_exists g β p).choose_spec (φ.hom.app (op V) r)
  have ha := (cotangentPulledBackRingSections_exists g α p).choose_spec r
  change cotangentPulledBackRingSections g β p (φ.hom.app (op V) r) = _ at hb
  change cotangentPulledBackRingSections g α p r = _ at ha
  change cotangentPulledBackRingSections g β p (φ.hom.app (op V) r) =
    φ'.hom.app (op U) (cotangentPulledBackRingSections g α p r)
  rw [hb, ha, hval]
  let f' : (sheafCompose K (forget CommRingCat.{w})).obj A' ⟶
      (sheafCompose K (forget CommRingCat.{w})).obj B' :=
    (sheafCompose K (forget CommRingCat.{w})).map φ'
  let y : (g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj.obj (op V) :=
    t_a.hom.app (op V) r
  change evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj B')
      g p ((g.R.map f').hom.app (op V) y) =
    f'.hom.app (op U)
      (evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj A')
        g p y)
  exact (evaluateDirectImageSection_map g f' p y)

private noncomputable abbrev dmConormalRingMapHom'
    {F X : StackInGroupoids.{u}} (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (i : StackInGroupoids.Hom F X) :=
  (sheafCompose (etaleTopology F.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism i hX hF).structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology F.toSchPseudofunctor)).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))

private noncomputable def dmConormalKernelSectionIso'
    {F' X' : StackInGroupoids.{u}} (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i' : StackInGroupoids.Hom F' X')
    (V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor) :
    let uMap' := SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _)
      (dmConormalRingMapHom' hF' hX' i')
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V') ≅
      ModuleCat.of _ (LinearMap.ker (uMap'.val.app (op V')).hom) := by
  let uMap' := SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _)
    (dmConormalRingMapHom' hF' hX' i')
  have : (SheafOfModules.evaluation
      (ringCatSheaf (dmConormalAmbientRing i' hX' hF')) (op V')).PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  exact (PreservesKernel.iso
      (SheafOfModules.evaluation (ringCatSheaf (dmConormalAmbientRing i' hX' hF')) (op V')) uMap') ≪≫
    ModuleCat.kernelIsoKer (uMap'.val.app (op V'))

private theorem dmConormalKernelSectionIso'_eq
    {F' X' : StackInGroupoids.{u}} (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i' : StackInGroupoids.Hom F' X')
    (V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (x' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V')) :
    ((dmConormalKernelSectionIso' hF' hX' i' V').hom x').1 =
      dmConormalKernelInclusion i' hX' hF' V' x' := by
  let uMap' := SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _)
    (dmConormalRingMapHom' hF' hX' i')
  let A' := dmConormalAmbientRing i' hX' hF'
  have : (SheafOfModules.evaluation (ringCatSheaf A') (op V')).PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  let pIso := PreservesKernel.iso (SheafOfModules.evaluation (ringCatSheaf A') (op V')) uMap'
  let kIso := ModuleCat.kernelIsoKer (uMap'.val.app (op V'))
  have h1 := congrArg (fun m => m (pIso.hom x'))
    (PreservesKernel.iso_inv_ι (SheafOfModules.evaluation (ringCatSheaf A') (op V')) uMap')
  have h2 := congrArg (fun m => m ((dmConormalKernelSectionIso' hF' hX' i' V').hom x'))
    (ModuleCat.kernelIsoKer_inv_kernel_ι (uMap'.val.app (op V')))
  have h3 : kIso.inv ((dmConormalKernelSectionIso' hF' hX' i' V').hom x') = pIso.hom x' := by
    change (kIso.hom ≫ kIso.inv) (pIso.hom x') = pIso.hom x'
    rw [Iso.hom_inv_id]; rfl
  have h4 : pIso.inv (pIso.hom x') = x' := by
    change (pIso.hom ≫ pIso.inv) x' = x'
    rw [Iso.hom_inv_id]; rfl
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [h3] at h2
  rw [h4] at h1
  exact h2.symm.trans (h1.symm.trans (dmConormalKernelInclusion_def i' hX' hF' V' x').symm)

end Helpers


section Naturality

/-- The base-change ring map carries a section of the kernel of `i⁻¹ O_X ⟶ O_F` to a section of
the kernel of `i'⁻¹ O_{X'} ⟶ O_{F'}`. -/
theorem exists_dmConormalKernelInclusion_baseChange
    {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X)
    (q : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom F' F)
    (i' : StackInGroupoids.Hom F' X')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    {V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V₁))).obj.obj (op V'))
    (x₁ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V₁))
    : ∃ x' : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V'),
      dmConormalKernelInclusion i' hX' hF' V' x' =
        cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
          (dmConormalBaseChangeRingMap hF hX hF' hX' i q g i' c) a
          (dmConormalKernelInclusion i hX hF V₁ x₁) := by
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let φ := ri.structureMap
  let α := dmConormalBaseChangeRingMap hF hX hF' hX' i q g i' c
  have hα : ((Sheaf.ringedInverseImage rg.geometric).map φ) ≫ rg.structureMap =
      α ≫ ri'.structureMap :=
    dmConormalBaseChangeRingMap_square hF hX hF' hX' i q g i' c
  have hzero : φ.hom.app (op V₁) (dmConormalKernelInclusion i hX hF V₁ x₁) = 0 := by
    rw [dmConormalKernelInclusion_def]
    exact congrArg (fun m => m x₁)
      (congrArg (fun t => t.val.app (op V₁))
        (kernel.condition (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _)
          (dmConormalRingMapHom' hF hX i))))
  have hker : ri'.structureMap.hom.app (op V')
      (cotangentPulledBackRingSections rg.geometric α a
        (dmConormalKernelInclusion i hX hF V₁ x₁)) = 0 := by
    have hcomm := congrArg (fun h => h (dmConormalKernelInclusion i hX hF V₁ x₁))
      (pulledBackRingSections_comm rg.geometric φ ri'.structureMap α rg.structureMap hα a)
    refine Eq.trans hcomm.symm ?_
    exact (congrArg (cotangentPulledBackRingSections rg.geometric rg.structureMap a) hzero).trans
      (map_zero _)
  let y : LinearMap.ker ((SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _)
      (dmConormalRingMapHom' hF' hX' i')).val.app (op V')).hom :=
    ⟨cotangentPulledBackRingSections rg.geometric α a (dmConormalKernelInclusion i hX hF V₁ x₁),
      hker⟩
  refine ⟨(dmConormalKernelSectionIso' hF' hX' i' V').inv y, ?_⟩
  refine (dmConormalKernelSectionIso'_eq hF' hX' i' V' _).symm.trans ?_
  exact congrArg Subtype.val
    (congrArg (fun m => m y) (dmConormalKernelSectionIso' hF' hX' i' V').inv_hom_id)

/-- The value at a point of the transpose of the conormal base change followed by a map `d'`. -/
private theorem dmConormalBaseChange_comp_transpose_value
    {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X)
    (q : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom F' F)
    (i' : StackInGroupoids.Hom F' X')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    {V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V₁))).obj.obj (op V'))
    (x₁ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V₁))
    (x' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V'))
    (hx' : dmConormalKernelInclusion i' hX' hF' V' x' =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
        (dmConormalBaseChangeRingMap hF hX hF' hX' i q g i' c) a
        (dmConormalKernelInclusion i hX hF V₁ x₁))
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor))}
    (d' : dmConormalModule i' hX' hF' ⟶ N) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙ sheafCompose (etaleTopology F'.toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj N)
        (inducedEtaleRingedToposMorphism g hF hF').geometric a
        (((dmModulePullbackAdj g hF hF').homEquiv _ _
          (dmConormalBaseChange hF hX hF' hX' i q g i' c ≫ d')).val.app (op V₁)
          (dmConormalClass i hX hF V₁ x₁)) =
      d'.val.app (op V') (dmConormalClass i' hX' hF' V' x') := by
  have hb := (dmConormalBaseChange_spec hF hX hF' hX' i q g i' c).app_dmConormalClass V₁ V' a x₁ x' hx'
  rw [dmEvaluateDirectImage_def] at hb
  rw [(dmModulePullbackAdj g hF hF').homEquiv_naturality_right]
  refine Eq.trans ?_ (congrArg (d'.val.app (op V')) hb)
  exact eval_moduleDirectImage_map (inducedEtaleRingedToposMorphism g hF hF') d' a _

/-- The two transposes agree on the classes of pulled-back functions. -/
private theorem dmConormalBaseChange_comp_differential_on_classes
    {F X Y F' X' Y' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y)
    (q : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom F' F)
    (i' : StackInGroupoids.Hom F' X') (p' : StackInGroupoids.Hom X' Y')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    (ψ : (dmModulePullback q hX hX').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1)
    (hψ : DmRelativeDifferentialOnSections hY hX hY' hX' p p' q ψ)
    {V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (a_i : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V₁))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
    (x₁ : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V₁))
    (hx₁ : dmConormalKernelInclusion i hX hF V₁ x₁ =
      dmConormalPulledBackFunction i hX hF a_i s) :
    ((dmModulePullbackAdj g hF hF').homEquiv _ _
        (dmConormalBaseChange hF hX hF' hX' i q g i' c ≫
          dmConormalDifferential hF' hX' hY' i' p')).val.app (op V₁)
        (dmConormalClass i hX hF V₁ x₁) =
      ((dmConormalDifferential hF hX hY i p) ≫ (dmModulePullbackAdj g hF hF').homEquiv _ _
        ((dmModulePullbackComp g i hF' hF hX ≪≫
          (by
            unfold dmModulePullback
            exact Sheaf.modulePullbackTwoIso.{u + 1}
              (etaleRingedToposTwoCellIso hX hF' c)) ≪≫
          (dmModulePullbackComp i' q hF' hX' hX).symm).hom.app
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ≫
          (dmModulePullback i' hX' hF').map ψ)).val.app (op V₁)
        (dmConormalClass i hX hF V₁ x₁) := by
  refine evaluateDirectImageSection_ext (inducedEtaleRingedToposMorphism g hF hF').geometric
    (F := (SheafOfModules.toSheaf _ ⋙
      sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
      ((dmModulePullback i' hX' hF').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1)) ?_
  intro V' a
  obtain ⟨x', hx'⟩ := exists_dmConormalKernelInclusion_baseChange hF hX hF' hX' i q g i' c a x₁
  refine (dmConormalBaseChange_comp_transpose_value hF hX hF' hX' i q g i' c a x₁ x' hx'
    (dmConormalDifferential hF' hX' hY' i' p')).trans ?_
  exact dmConormalDifferential_class_baseChange hF hX hY hF' hX' hY' i p q g i' p' c ψ hψ
    (dmConormalDifferential_spec hF hX hY i p) (dmConormalDifferential_spec hF' hX' hY' i' p')
    a_i s hx₁ a hx' _ rfl

/-- Two maps out of the conormal module are equal when they agree on the classes of pulled-back
functions. -/
private theorem dmConormalModule_hom_ext_on_classes {F X : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (i : StackInGroupoids.Hom F X)
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))}
    (tL tR : dmConormalModule i hX hF ⟶ N)
    (h : ∀ {V₁ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
      {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (a_i : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj W))).obj.obj (op V₁))
      (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
      (x₁ : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V₁)),
      dmConormalKernelInclusion i hX hF V₁ x₁ = dmConormalPulledBackFunction i hX hF a_i s →
      tL.val.app (op V₁) (dmConormalClass i hX hF V₁ x₁) =
        tR.val.app (op V₁) (dmConormalClass i hX hF V₁ x₁)) : tL = tR := by
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let K_F := etaleTopology F.toSchPseudofunctor
  let ψ_i := dmConormalRingMapHom' hF hX i
  let kerMod := cotangentKernelInSourceRing.{u + 1} ri.structureMap
  obtain ⟨e₀, he₀⟩ := dmConormalClass_homEquiv i hX hF N
  apply e₀.injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  cases Vop with | op V =>
  ext x
  refine (he₀ tL V x).trans (Eq.trans ?_ (he₀ tR V x).symm)
  let NT := (SheafOfModules.toSheaf _ ⋙ sheafCompose K_F (forget AddCommGrpCat.{u + 1})).obj N
  let A := structureSheafCommRing X.toSchPseudofunctor
  let A_T := (sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj A
  have hSepF := (isSheaf_iff_isSheaf_of_type K_F NT.obj).mp NT.property _
    (inverseImage_section_locally_pulledBack ri.geometric A_T V
      (dmConormalKernelInclusion i hX hF V x))
  refine hSepF.isSeparatedFor.ext fun V₁ v hv => ?_
  rcases hv with ⟨W, a_i, s, hs⟩
  let x₁ := kerMod.val.map v.op x
  have h1' : (dmConormalAmbientRing i hX hF).obj.map v.op (dmConormalKernelInclusion i hX hF V x) =
      dmConormalPulledBackFunction i hX hF a_i s := by
    have h := (cotangentPulledBackRingSections_exists ri.geometric
      (𝟙 (dmConormalAmbientRing i hX hF)) a_i).choose_spec s
    exact hs.trans ((congrArg (evaluateDirectImageSection (F := ri.geometric.L.obj A_T) ri.geometric a_i)
      (ringed_unit_eq_geometric_unit ri.geometric A W s).symm).trans
        (h.symm.trans (dmConormalPulledBackFunction_def i hX hF a_i s).symm))
  have hnatK : dmConormalKernelInclusion i hX hF V₁ x₁ =
      (dmConormalAmbientRing i hX hF).obj.map v.op (dmConormalKernelInclusion i hX hF V x) := by
    rw [dmConormalKernelInclusion_def, dmConormalKernelInclusion_def]
    exact congrArg (fun m => m x)
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ_i)).val.naturality v.op)
  have hnatC : (dmConormalModule i hX hF).val.map v.op (dmConormalClass i hX hF V x) =
      dmConormalClass i hX hF V₁ x₁ := by
    obtain ⟨e₁, he₁⟩ := dmConormalClass_homEquiv i hX hF (dmConormalModule i hX hF)
    have h := congrArg (fun m => m x) ((e₁ (𝟙 _)).val.naturality v.op)
    exact (congrArg (fun z => (dmConormalModule i hX hF).val.map v.op z) (he₁ (𝟙 _) V x)).symm.trans
      (h.symm.trans (he₁ (𝟙 _) V₁ x₁))
  have hnat : ∀ t : dmConormalModule i hX hF ⟶ N,
      N.val.map v.op (t.val.app (op V) (dmConormalClass i hX hF V x)) =
        t.val.app (op V₁) (dmConormalClass i hX hF V₁ x₁) := fun t =>
    (congrArg (fun m => m (dmConormalClass i hX hF V x)) (t.val.naturality v.op)).symm.trans
      (congrArg (t.val.app (op V₁)) hnatC)
  exact (hnat tL).trans ((h a_i s x₁ (hnatK.trans h1')).trans (hnat tR).symm)

/-- Naturality of the conormal differential `dmConormalDifferential` under conormal base change
`dmConormalBaseChange` and a compatible morphism on relative differentials satisfying
`DmRelativeDifferentialOnSections`. -/
theorem dmConormalBaseChange_comp_differential
    {F X Y F' X' Y' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y)
    (q : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom F' F)
    (i' : StackInGroupoids.Hom F' X') (p' : StackInGroupoids.Hom X' Y')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    (ψ : (dmModulePullback q hX hX').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hY' hX').structureMap).1)
    (hψ : DmRelativeDifferentialOnSections hY hX hY' hX' p p' q ψ) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1
    let sq : dmModulePullback i hX hF ⋙ dmModulePullback g hF hF' ≅
        dmModulePullback q hX hX' ⋙ dmModulePullback i' hX' hF' :=
      dmModulePullbackComp g i hF' hF hX ≪≫
        (by
          unfold dmModulePullback
          exact Sheaf.modulePullbackTwoIso.{u + 1}
            (etaleRingedToposTwoCellIso hX hF' c)) ≪≫
        (dmModulePullbackComp i' q hF' hX' hX).symm
    dmConormalBaseChange hF hX hF' hX' i q g i' c ≫
        dmConormalDifferential hF' hX' hY' i' p' =
      (dmModulePullback g hF hF').map (dmConormalDifferential hF hX hY i p) ≫
        sq.hom.app Ω ≫ (dmModulePullback i' hX' hF').map ψ := by
  intro Ω sq
  apply ((dmModulePullbackAdj g hF hF').homEquiv _ _).injective
  refine Eq.trans ?_ ((dmModulePullbackAdj g hF hF').homEquiv_naturality_left
    (dmConormalDifferential hF hX hY i p)
    (sq.hom.app Ω ≫ (dmModulePullback i' hX' hF').map ψ)).symm
  exact dmConormalModule_hom_ext_on_classes hF hX i _ _ fun a_i s x₁ hx₁ =>
    dmConormalBaseChange_comp_differential_on_classes hF hX hY hF' hX' hY' i p q g i' p' c ψ hψ
      a_i s x₁ hx₁

end Naturality

end HodgeAtoms
