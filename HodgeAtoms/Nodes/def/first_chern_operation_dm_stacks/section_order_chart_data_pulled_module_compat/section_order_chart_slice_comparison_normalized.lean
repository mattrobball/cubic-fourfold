module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.slice_chart_geometric_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_projection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_transport_ringinv_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_transport_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api.operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.normalChartModulePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.slice_chart_geometric_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

section
universe w
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- A comparison with restriction intertwines all binary operations. -/
private theorem chartComparison_binary (g : GeometricMorphism J K)
    (F : D ⥤ C) [F.IsContinuous K J]
    (e : g.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (A B T : Sheaf J (Type w)) (m : A ⊗ B ⟶ T) (V : Dᵒᵖ)
    (a : (g.L.obj A).obj.obj V) (b : (g.L.obj B).obj.obj V) :
    letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
    letI : g.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts g.L
    (e.hom.app T).hom.app V ((Functor.LaxMonoidal.μ g.L A B ≫ g.L.map m).hom.app V (a,b)) =
      m.hom.app (F.op.obj V) ((e.hom.app A).hom.app V a, (e.hom.app B).hom.app V b) := by
  let : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let : g.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts g.L
  let μ := Functor.LaxMonoidal.μ g.L A B
  let p := μ.hom.app V (a,b)
  have hpair : (e.hom.app (A ⊗ B)).hom.app V p =
      ((e.hom.app A).hom.app V a, (e.hom.app B).hom.app V b) := by
    apply Prod.ext
    · have h := (e.hom.naturality (fst A B)).symm
      have k := (Category.assoc μ _ _).symm.trans
        (congrArg (· ≫ e.hom.app A) (Functor.Monoidal.μ_fst g.L A B))
      exact congrArg (fun t => t.hom.app V (a,b)) ((congrArg (μ ≫ ·) h).trans k)
    · have h := (e.hom.naturality (snd A B)).symm
      have k := (Category.assoc μ _ _).symm.trans
        (congrArg (· ≫ e.hom.app B) (Functor.Monoidal.μ_snd g.L A B))
      exact congrArg (fun t => t.hom.app V (a,b)) ((congrArg (μ ≫ ·) h).trans k)
  exact (congrArg (fun t => t.hom.app V p) (e.hom.naturality m)).trans
    (congrArg (m.hom.app (F.op.obj V)) hpair)

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]

/-- Linearize a geometric restriction comparison over the inverse-image ring. -/
private theorem chartComparison_linear (φ : Sheaf.RingedToposMorphism R S)
    (F : D ⥤ C) [F.IsContinuous K J]
    (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (t : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R))
    (ht : ∀ (V : Dᵒᵖ) (r : (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)).obj.obj V),
      (e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).inv.app R
          |>.hom.app V <| r) = t.hom.app V ((Sheaf.modulePullbackRingMap φ).hom.app V r)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let P := ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)
    let W := SheafOfModules.toSheaf P ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    ∃ i : Sheaf.moduleInverseImage φ.geometric R ≅
        SheafOfModules.pushforward t ⋙ SheafOfModules.pushforward (Sheaf.modulePullbackRingMap φ),
      ∀ M, W.map (i.hom.app M) = e.hom.app (U.obj M) := by
  intro U P W
  let g := φ.geometric
  let I := Sheaf.moduleInverseImage g R
  let N := SheafOfModules.pushforward t ⋙ SheafOfModules.pushforward (Sheaf.modulePullbackRingMap φ)
  let A := (sheafCompose J (forget CommRingCat.{w})).obj R
  have hi : ∀ M, ∃ j : I.obj M ≅ N.obj M, W.map j.hom = e.hom.app (U.obj M) := by
    intro M
    let X := U.obj M
    let j := (sheafToPresheaf K (Type w)).mapIso (e.app X)
    let l (V : Dᵒᵖ) : (I.obj M).val.obj V ≃ₗ[P.obj.obj V] (N.obj M).val.obj V :=
      { toEquiv := (j.app V).toEquiv
        map_add' := by
          intro a b
          have ha := Sheaf.moduleInverseImageOperations_add_app g R M V a b
          exact (congrArg ((e.hom.app X).hom.app V) ha).trans
            ((chartComparison_binary g F e X X X
              (Sheaf.moduleSheafAdditiveObject R M).toAddMonObj.add V a b).trans
                (Sheaf.moduleSheafAdditiveObject_add_hom_app_pair R M (F.op.obj V) _ _))
        map_smul' := by
          intro c x
          let r := ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).inv.app R).hom.app V c
          have hs := Sheaf.moduleInverseImageOperations_scalar_app g R M V c x
          refine (congrArg ((e.hom.app X).hom.app V) hs).trans
            ((chartComparison_binary g F e A X X (Sheaf.moduleSheafScalarAction R M) V r x).trans ?_)
          rw [ht V c]
          exact Sheaf.moduleSheafScalarAction_hom_app_pair R M (F.op.obj V) _ _ }
    have nat : ∀ ⦃V V' : Dᵒᵖ⦄ (f : V ⟶ V'),
        (I.obj M).val.map f ≫ (ModuleCat.restrictScalars (P.obj.map f).hom).map
          (l V').toModuleIso.hom = (l V).toModuleIso.hom ≫ (N.obj M).val.map f := by
      intro V V' f
      ext x
      exact congrArg (fun k => k x) (j.hom.naturality f)
    exact ⟨(SheafOfModules.fullyFaithfulForget P).preimageIso
      (PresheafOfModules.isoMk (M₁ := (I.obj M).val) (M₂ := (N.obj M).val)
        (fun V => (l V).toModuleIso) nat), by ext V x; exact Eq.refl _⟩
  choose i hi using hi
  have hn : ∀ {M M'} (f : M ⟶ M'), I.map f ≫ (i M').hom = (i M).hom ≫ N.map f := by
    intro M M' f
    apply W.map_injective
    rw [W.map_comp, W.map_comp, hi, hi]
    exact e.hom.naturality (U.map f)
  exact ⟨NatIso.ofComponents i hn, hi⟩

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Transpose a linear isomorphism across extension of scalars.
The underlying mate is the geometric transpose of the given isomorphism. -/
private theorem chartComparison_transpose (φ : Sheaf.RingedToposMorphism R S)
    [IsIso φ.structureMap]
    (N : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    (i : Sheaf.moduleInverseImage φ.geometric R ≅
      N ⋙ SheafOfModules.pushforward (Sheaf.modulePullbackRingMap φ)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let P := ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)
    let W := SheafOfModules.toSheaf P ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    ∃ Φ : Sheaf.modulePullback R S φ ≅ N, ∀ M,
      U.map ((Sheaf.modulePullbackDirectImageAdjunction R S φ).homEquiv M (N.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (N.obj M) =
      φ.geometric.adj.homEquiv (U.obj M) _ (W.map (i.hom.app M)) := by
  intro U P W
  let I := Sheaf.moduleInverseImage φ.geometric R
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{w} (Sheaf.modulePullbackRingMap φ)
  have : (SheafOfModules.pushforward.{w} (Sheaf.modulePullbackRingMap φ)).IsEquivalence := by
    let a : P ⟶ ringCatSheaf S := Sheaf.modulePullbackRingMap φ
    have : IsIso a := by
      exact (inferInstanceAs (IsIso
        ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S))))
    exact Stacks.SheafOfModules.RestrictScalars.isEquivalence a
  let f (M) : (Sheaf.modulePullback R S φ).obj M ⟶ N.obj M :=
    (adj.homEquiv (I.obj M) (N.obj M)).symm (i.hom.app M)
  have hf (M) : IsIso (f M) := by
    dsimp only [f]
    rw [Adjunction.homEquiv_counit]
    have hc : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
    have hca : IsIso (adj.counit.app (N.obj M)) := NatIso.isIso_app_of_isIso _ _
    exact (isIso_comp_right_iff _ _).mpr (Functor.map_isIso _ _)
  have hn : ∀ {M M'} (k : M ⟶ M'),
      (Sheaf.modulePullback R S φ).map k ≫ f M' = f M ≫ N.map k := by
    intro M M' k
    exact (adj.homEquiv_naturality_left_symm (I.map k) (i.hom.app M')).symm.trans
      ((congrArg (adj.homEquiv (I.obj M) (N.obj M')).symm (i.hom.naturality k)).trans
        (adj.homEquiv_naturality_right_symm (i.hom.app M) (N.map k)))
  refine ⟨NatIso.ofComponents (fun M => asIso (f M)) hn, fun M => ?_⟩
  have h : adj.homEquiv (I.obj M) (N.obj M) (f M) = i.hom.app M :=
    (adj.homEquiv _ _).apply_symm_apply _
  exact (Sheaf.modulePullback_mate_underlying φ M (N.obj M) (f M)).trans
    (congrArg (fun b => φ.geometric.adj.homEquiv (U.obj M) _ (W.map b)) h)

private theorem chartComparison_lift (φ : Sheaf.RingedToposMorphism R S)
    [IsIso φ.structureMap] (F : D ⥤ C) [F.IsContinuous K J]
    (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (t : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R))
    (ht : ∀ (V : Dᵒᵖ) (r : (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)).obj.obj V),
      (e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V
        (((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).inv.app R).hom.app V r)
        = t.hom.app V ((Sheaf.modulePullbackRingMap φ).hom.app V r))
    (N : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    (hN : SheafOfModules.pushforward t = N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    ∃ Φ : Sheaf.modulePullback R S φ ≅ N,
      ∀ (adj : Sheaf.modulePullback R S φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction R S φ → ∀ M,
      HEq (U.map (adj.homEquiv M (N.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (N.obj M))
        (φ.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M))) := by
  subst N
  intro U
  obtain ⟨i, hi⟩ := chartComparison_linear φ F e t ht
  obtain ⟨Φ, hΦ⟩ := chartComparison_transpose φ (SheafOfModules.pushforward t) i
  refine ⟨Φ, ?_⟩
  intro adj hadj M
  subst adj
  exact heq_of_eq ((hΦ M).trans (congrArg (φ.geometric.adj.homEquiv _ _) (hi M)))

set_option backward.isDefEq.respectTransparency false in
/-- Lift a reindexing with prescribed action on rings to modules, with the same
adjoint on underlying sheaves of sets. -/
theorem markedReindexModuleIso (φ : Sheaf.RingedToposMorphism R S)
    [IsIso φ.structureMap] (F : D ⥤ C) [F.IsContinuous K J]
    (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (a : F.op ⋙ R.obj ≅ S.obj)
    (h : ∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V z)) :
    let t : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R) :=
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{w})⟩
    let N := SheafOfModules.pushforward.{w} t
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    ∃ Φ : Sheaf.modulePullback R S φ ≅ N,
      ∀ (adj : Sheaf.modulePullback R S φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction R S φ → ∀ M,
      HEq (U.map (adj.homEquiv M (N.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (N.obj M))
        (φ.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M))) := by
  intro t N
  refine chartComparison_lift φ F e t ?_ N rfl
  intro V r
  let i := Sheaf.RingedToposMorphism.underlyingInverseImageIdentification φ.geometric
  have hi : i.inv.app R = 𝟙 _ := by
    have h₁ := i.inv_hom_id_app R
    rw [show i.hom.app R = 𝟙 _ from
      Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id φ.geometric R,
      Category.comp_id] at h₁
    exact h₁
  change (e.hom.app _).hom.app V ((i.inv.app R).hom.app V r) =
    a.inv.app V (φ.structureMap.hom.app V r)
  rw [hi, h]
  exact (ConcreteCategory.congr_hom (a.hom_inv_id_app V) _).symm

/-- Let `r` be a morphism of ringed topoi from the slice at `U` and let `e` identify its inverse image on
sheaves of sets with restriction to `U`, compatibly with the structure sheaves. Then the module pullback
along `r` has an identification with the restriction of modules to `U` which is normalized for `e`. -/
theorem exists_isNormalizedSliceRestriction {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (h : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    ∃ ρ : Sheaf.modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U,
      isNormalizedSliceRestriction R U r e ρ := by
  let F := sheafCompose (J.over U) (forget CommRingCat.{w})
  let d := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification r.geometric).app R
  have : IsIso r.structureMap := by
    have h₁ : IsIso (d.hom ≫ F.map r.structureMap) := by
      rw [show d.hom ≫ F.map r.structureMap = _ from h]
      exact NatIso.isIso_app_of_isIso e.hom _
    have : IsIso (F.map r.structureMap) := IsIso.of_isIso_comp_left d.hom (F.map r.structureMap)
    exact isIso_of_reflects_iso r.structureMap F
  have hs : d.inv ≫ e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) =
      F.map r.structureMap := by
    rw [← h]
    exact d.inv_hom_id_assoc _
  obtain ⟨ρ, hρ⟩ := chartComparison_lift r (Over.forget U) e (𝟙 (ringCatSheaf (R.over U)))
    (fun V c => congrArg (fun k => k.hom.app V c) hs)
    (SheafOfModules.overFunctor (ringCatSheaf R) U) rfl
  exact ⟨ρ, (isNormalizedSliceRestriction_iff R U r e ρ).mpr fun M => eq_of_heq (hρ _ rfl M)⟩

end

/-- Pullback along the slice-chart ringed morphism agrees with transport of
module sheaves from the slice to the algebraic-space chart. -/
@[blueprint "sliceChartModulePullbackIso"]
theorem sliceChartModulePullbackIso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Nonempty
      (Sheaf.modulePullback.{u + 1}
          ((structureSheafCommRing X.toSchPseudofunctor).over Z)
          (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)
          (sliceChartRingedMorphism hX Z) ≅
        normalChartSliceModules hX Z) := by
  let J := (etaleTopology X.toSchPseudofunctor).over Z
  let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
  let R := (structureSheafCommRing X.toSchPseudofunctor).over Z
  let S := structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor
  let φ := sliceChartRingedMorphism hX Z
  let F := sliceChartFunctor hX Z
  letI := sliceChartDense hX Z
  let σ := normalChartSliceStructureIso hX Z
  let A := (sheafCompose J (forget CommRingCat.{u + 1})).obj R
  let V := sheafCompose K (forget CommRingCat.{u + 1})
  obtain ⟨e, hring⟩ := sliceChartRingedRestriction hX Z
  let d := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
    φ.geometric).app R
  have hring' : d.hom ≫ V.map φ.structureMap =
      e.hom.app A ≫ V.map σ.hom := hring
  have hscalar : d.inv ≫ e.hom.app A =
      V.map φ.structureMap ≫ V.map σ.inv := by
    apply (d.cancel_iso_hom_left _ _).mp
    refine (d.hom_inv_id_assoc (e.hom.app A)).trans ?_
    have hσ : V.map σ.hom ≫ V.map σ.inv = 𝟙 _ :=
      (V.map_comp σ.hom σ.inv).symm.trans
        ((congrArg (fun f => V.map f) σ.hom_inv_id).trans (V.map_id _))
    have step1 : e.hom.app A = (e.hom.app A ≫ V.map σ.hom) ≫ V.map σ.inv :=
      (Category.comp_id (e.hom.app A)).symm.trans
        ((congrArg (e.hom.app A ≫ ·) hσ.symm).trans (Category.assoc _ _ _).symm)
    refine step1.trans ?_
    exact congrArg (· ≫ V.map σ.inv) hring'.symm
  let t : ringCatSheaf S ⟶
      (F.sheafPushforwardContinuous RingCat.{u + 1} K J).obj (ringCatSheaf R) :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map σ.inv
  let N := normalChartSliceModules hX Z
  have hN : SheafOfModules.pushforward.{u + 1} t = N :=
    (normalChartSliceModules_eq_pushforward hX Z).symm
  letI : IsIso φ.structureMap := sliceChartRingedMorphism_structureMap_isIso hX Z
  obtain ⟨Φ, _⟩ := chartComparison_lift φ F e t
    (fun W c => congrArg (fun k => k.hom.app W c) hscalar) N hN
  exact ⟨Φ⟩

/-- The canonical slice comparison of module pullback along a representable étale chart,
normalized by the pullback adjunction: its mate sends a section to its restriction along
the chart arrow on every section pair. -/
@[blueprint "section_order_chart_slice_comparison_normalized"]
theorem sectionOrderChartSliceComparison_normalized
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U, v := p, isEtale := hp }
    ∃ Φ : Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)) ≅
      SheafOfModules.overFunctor
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z ⋙
        normalChartSliceModules hX Z,
      normalChartModulePullbackComparison hX Z Φ := by
  set_option backward.isDefEq.respectTransparency false in
    intro Z
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)
    let hd := sliceChartDense hX Z
    let F := (sliceChartFunctor hX Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    let H := sliceChartFunctor hX Z ⋙ Over.forget Z
    let : H.IsContinuous K J := Functor.isContinuous_comp _ _ K (J.over Z) J
    obtain ⟨r, er, hr, _⟩ := chartEtaleSliceProjection p hp
    obtain ⟨s, hs, hs', hsr, hsr'⟩ := chartEtaleSliceTransportRingInvIso hX p hp hd
    obtain ⟨e, hsec, he⟩ :=
      chartEtaleSliceTransportUnderlying hX p hp hd r er hr s hs hs' hsr hsr'
    let E : η.geometric.L ≅ H.sheafPushforwardContinuous (Type (u + 1)) K J :=
      e ≪≫ Functor.isoWhiskerRight er F
    let A := (sheafCompose J (forget CommRingCat.{u + 1})).obj R
    let V := sheafCompose K (forget CommRingCat.{u + 1})
    let σ := normalChartSliceStructureIso hX Z
    let d := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification η.geometric).app R
    have hring : d.hom ≫ V.map η.structureMap = E.hom.app A ≫ V.map σ.hom := by
      rw [hr, Functor.map_comp] at he
      refine he.trans ?_
      ext W y
      exact congrArg ((V.map σ.hom).hom.app W)
        (hs W ((E.hom.app A).hom.app W y))
    have : IsIso η.structureMap := by
      have : IsIso (V.map η.structureMap) := by
        apply (isIso_comp_left_iff d.hom _).mp
        rw [hring]
        infer_instance
      exact isIso_of_reflects_iso _ V
    let t : ringCatSheaf T ⟶ (H.sheafPushforwardContinuous RingCat.{u + 1} K J).obj
        (ringCatSheaf R) := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map σ.inv
    have hscalar : d.inv ≫ E.hom.app A = V.map η.structureMap ≫ V.map σ.inv := by
      apply (d.cancel_iso_hom_left _ _).mp
      rw [d.hom_inv_id_assoc, ← Category.assoc, hring, Category.assoc, ← V.map_comp, σ.hom_inv_id,
        V.map_id]
      exact (Category.comp_id (E.hom.app A)).symm
    let N := SheafOfModules.overFunctor (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    have hi : SheafOfModules.pushforward t = N := normalChartSliceModules_overFunctor hX Z
    obtain ⟨Φ, hΦ⟩ := chartComparison_lift η H E t
      (fun W c => congrArg (fun k => k.hom.app W c) hscalar) N hi
    refine ⟨Φ, ?_⟩
    refine normalChartModulePullbackComparison_of_mate hX Z E Φ ?_ ?_
    · exact hΦ
    · exact hsec

end HodgeAtoms.Stack.IntegralSubstack
