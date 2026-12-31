module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import StacksFrontier.CategoryTheory.Sites.Localization.RelocalizationTriangle

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import TauCeti.CategoryTheory.Sites.Continuous

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

section SliceRingedMorphisms

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
attribute [local irreducible] SheafOfModules.pullback

/-- Right whiskering of an invertible ringed-topos 2-morphism. -/
def ringedToposIsoWhiskerRight
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    {f f' : Sheaf.RingedToposMorphism R S} (t : Sheaf.RingedToposMorphism.Iso f f')
    (g : Sheaf.RingedToposMorphism S T) :
    Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp f g)
      (Sheaf.RingedToposMorphism.comp f' g) := by
  let gIso : GeometricMorphism.Iso
      (GeometricMorphism.comp f.geometric g.geometric)
      (GeometricMorphism.comp f'.geometric g.geometric) :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
      (Functor.isoWhiskerRight t.toGeometricIso.alpha g.geometric.L)
  refine ⟨gIso, ?_⟩
  dsimp [Sheaf.RingedToposMorphism.comp]
  rw [← Category.assoc,
    Sheaf.RingedToposMorphism.inverseImageCompositionComparison_whiskerRight t.toGeometricIso R,
    Category.assoc, ← (Sheaf.ringedInverseImage g.geometric).map_comp_assoc,
    t.structureMap_compat]

/-- Left whiskering of an invertible ringed-topos 2-morphism. -/
def ringedToposIsoWhiskerLeft
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S)
    {g g' : Sheaf.RingedToposMorphism S T} (b : Sheaf.RingedToposMorphism.Iso g g') :
    Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp f g)
      (Sheaf.RingedToposMorphism.comp f g') := by
  let gIso : GeometricMorphism.Iso
      (GeometricMorphism.comp f.geometric g.geometric)
      (GeometricMorphism.comp f.geometric g'.geometric) :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
      (Functor.isoWhiskerLeft f.geometric.L b.toGeometricIso.alpha)
  refine ⟨gIso, ?_⟩
  dsimp [Sheaf.RingedToposMorphism.comp]
  rw [← Category.assoc,
    Sheaf.RingedToposMorphism.inverseImageCompositionComparison_whiskerLeft b.toGeometricIso R,
    Category.assoc,
    ← (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
      b.toGeometricIso).hom.naturality_assoc f.structureMap,
    b.structureMap_compat]

/-- General constructor upgrading a continuous and cocontinuous site functor `F : D ⥤ C`
to a ringed-topos morphism `R → F_* R` with identity underlying structure map. -/
def continuousPushforwardRingedMorphism
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    Sheaf.RingedToposMorphism R ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R) := by
  let g : GeometricMorphism J K :=
    { L := F.sheafPushforwardContinuous (Type w) K J
      R := F.sheafPushforwardCocontinuous (Type w) K J
      adj := F.sheafAdjunctionCocontinuous (Type w) K J }
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  have hμ (X Z : Sheaf J (Type w)) :
      Functor.LaxMonoidal.μ g.L X Z = 𝟙 (g.L.obj X ⊗ g.L.obj Z) := by
    refine CartesianMonoidalCategory.hom_ext (X := g.L.obj X) (Y := g.L.obj Z)
      (Functor.LaxMonoidal.μ g.L X Z) (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst g.L X Z).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd g.L X Z).trans (Category.id_comp _).symm
  let A := (Sheaf.sheafCommRingEquivCommRingObj J).functor.obj R
  letI : CommRingObj A.X := A.commRingObj
  let B := (Sheaf.ringedInverseImage g).obj R
  let S := (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R
  let s : B ≅ S := ObjectProperty.isoMk _ (NatIso.ofComponents (fun V =>
    RingEquiv.toCommRingCatIso (R := B.obj.obj V) (S := S.obj.obj V)
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := by
          intro a b
          change (Functor.LaxMonoidal.μ g.L A.X A.X ≫
            g.L.map (MonObj.mul (X := A.X))).hom.app V (a, b) = _
          rw [hμ]
          rfl
        map_add' := by
          intro a b
          change (Functor.LaxMonoidal.μ g.L A.X A.X ≫
            g.L.map (AddMonObj.add (X := A.X))).hom.app V (a, b) = _
          rw [hμ]
          rfl })
    (by intro V W f; ext x; rfl))
  exact ⟨g, s.hom⟩

/-- The inverse image of `continuousPushforwardRingedMorphism` is `sheafPushforwardContinuous`. -/
theorem continuousPushforwardRingedMorphism_geometric_L
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    (continuousPushforwardRingedMorphism (K := K) F R).geometric.L =
      F.sheafPushforwardContinuous (Type w) K J := by
  unfold continuousPushforwardRingedMorphism
  rfl

/-- The underlying sheaf map of `continuousPushforwardRingedMorphism` matches the
inverse-image identification `continuousPushforwardRingedMorphism_geometric_L`. -/
theorem continuousPushforwardRingedMorphism_struct_underlying
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    (underlyingInverseImageIdentification
        (continuousPushforwardRingedMorphism (K := K) F R).geometric).hom.app R ≫
      (sheafCompose K (forget CommRingCat.{w})).map
        (continuousPushforwardRingedMorphism (K := K) F R).structureMap =
      (eqToIso (continuousPushforwardRingedMorphism_geometric_L (K := K) F R)).hom.app
        ((sheafCompose J (forget CommRingCat.{w})).obj R) := by
  ext V x
  rfl

/-- Equivalence of module categories induced by mutually inverse ring sheaf maps
`α : P ⟶ Q` and `β : Q ⟶ P` on `(D, K)`, whose inverse functor is definitionally
`SheafOfModules.pushforward (F := 𝟭 D) α`. -/
private def ringIsoPushforwardEquiv
    {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    {P Q : Sheaf K RingCat.{w}}
    (α : P ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj Q)
    (β : Q ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj P)
    (hαβ : α ≫ β = 𝟙 P) (hβα : β ≫ α = 𝟙 Q) :
    SheafOfModules.{w} P ≌ SheafOfModules.{w} Q :=
  let d : D ≌ D := CategoryTheory.Equivalence.refl
  haveI : d.functor.IsContinuous K K := by change (𝟭 D).IsContinuous K K; infer_instance
  haveI : d.inverse.IsContinuous K K := by change (𝟭 D).IsContinuous K K; infer_instance
  SheafOfModules.pushforwardPushforwardEquivalence (S := Q) (R := P) d β α
    (by
      apply NatTrans.ext
      funext V
      change P.obj.map (𝟙 V) = α.hom.app V ≫ β.hom.app V
      rw [P.obj.map_id V]
      exact (congrArg (fun f : P ⟶ P => f.hom.app V) hαβ).symm)
    (by
      apply NatTrans.ext
      funext V
      let a : P.obj.obj V ⟶ Q.obj.obj V := α.hom.app V
      let b : Q.obj.obj V ⟶ P.obj.obj V := β.hom.app V
      change b ≫ a ≫ Q.obj.map (𝟙 V) = 𝟙 (Q.obj.obj V)
      have h : b ≫ a = 𝟙 (Q.obj.obj V) :=
        congrArg (fun f : Q ⟶ Q => f.hom.app V) hβα
      rw [Q.obj.map_id V, Category.comp_id, h])

/-- The structure map of `continuousPushforwardRingedMorphism` is an isomorphism. -/
private theorem continuousPushforwardRingedMorphism_isIso_structureMap
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    IsIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap := by
  let φ := continuousPushforwardRingedMorphism (K := K) F R
  have h1 : IsIso ((underlyingInverseImageIdentification φ.geometric).hom.app R ≫
      (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap) := by
    rw [continuousPushforwardRingedMorphism_struct_underlying (K := K) F R]
    exact NatIso.isIso_app_of_isIso _ _
  have : IsIso ((sheafCompose K (forget CommRingCat.{w})).map φ.structureMap) :=
    IsIso.of_isIso_comp_left ((underlyingInverseImageIdentification φ.geometric).hom.app R) _
  exact isIso_of_reflects_iso φ.structureMap (sheafCompose K (forget CommRingCat.{w}))

/-- Inverse ring sheaf map for `continuousPushforwardRingedMorphism`. -/
private def continuousPushforwardRingedMorphism_ringMapInv
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R) ⟶
      ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj
        (ringCatSheaf ((Sheaf.ringedInverseImage
          (continuousPushforwardRingedMorphism (K := K) F R).geometric).obj R)) :=
  haveI : IsIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap :=
    continuousPushforwardRingedMorphism_isIso_structureMap (K := K) F R
  ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).mapIso
    (asIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap)).inv

private theorem continuousPushforwardRingedMorphism_ringMap_hom_inv
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    Sheaf.modulePullbackRingMap (continuousPushforwardRingedMorphism (K := K) F R) ≫
      continuousPushforwardRingedMorphism_ringMapInv (K := K) F R = 𝟙 _ := by
  have : IsIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap :=
    continuousPushforwardRingedMorphism_isIso_structureMap (K := K) F R
  change (((sheafCompose K (forget₂ CommRingCat RingCat.{w})).mapIso
      (asIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap)).hom ≫ 𝟙 _) ≫
    ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).mapIso
      (asIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap)).inv = 𝟙 _
  simp

private theorem continuousPushforwardRingedMorphism_ringMap_inv_hom
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    continuousPushforwardRingedMorphism_ringMapInv (K := K) F R ≫
      Sheaf.modulePullbackRingMap (continuousPushforwardRingedMorphism (K := K) F R) = 𝟙 _ := by
  have : IsIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap :=
    continuousPushforwardRingedMorphism_isIso_structureMap (K := K) F R
  change ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).mapIso
      (asIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap)).inv ≫
    (((sheafCompose K (forget₂ CommRingCat RingCat.{w})).mapIso
      (asIso (continuousPushforwardRingedMorphism (K := K) F R).structureMap)).hom ≫ 𝟙 _) = 𝟙 _
  simp

/-- Purely categorical isomorphism `F ⋙ P ≅ O` built from `c : F ≅ O ⋙ E.inverse`
and `adj : P ⊣ E.inverse`. -/
private def isoOfAdjEquivComparison
    {𝒜 ℬ 𝒞 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒞]
    {F : 𝒜 ⥤ ℬ} {O : 𝒜 ⥤ 𝒞} {P : ℬ ⥤ 𝒞}
    (E : ℬ ≌ 𝒞) (adj : P ⊣ E.inverse) (c : F ≅ O ⋙ E.inverse) :
    F ⋙ P ≅ O :=
  Functor.isoWhiskerRight c P ≪≫
    Functor.associator O E.inverse P ≪≫
    Functor.isoWhiskerLeft O
      (Functor.isoWhiskerLeft E.inverse (Adjunction.leftAdjointUniq adj E.toAdjunction) ≪≫
        E.counitIso) ≪≫
    Functor.rightUnitor O

/-- Purely categorical mate formula for `isoOfAdjEquivComparison`. -/
private theorem isoOfAdjEquivComparison_homEquiv
    {𝒜 ℬ 𝒞 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒞]
    {F : 𝒜 ⥤ ℬ} {O : 𝒜 ⥤ 𝒞} {P : ℬ ⥤ 𝒞}
    (E : ℬ ≌ 𝒞) (adj : P ⊣ E.inverse) (c : F ≅ O ⋙ E.inverse) (M : 𝒜) :
    adj.homEquiv (F.obj M) (O.obj M) ((isoOfAdjEquivComparison E adj c).hom.app M) =
      c.hom.app M := by
  dsimp only [isoOfAdjEquivComparison, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Functor.comp_obj, Functor.id_obj]
  simp only [Category.id_comp, Category.comp_id]
  rw [Adjunction.homEquiv_naturality_left]
  have h1 : (Adjunction.leftAdjointUniq adj E.toAdjunction).hom.app (E.inverse.obj (O.obj M)) ≫
      E.counitIso.hom.app (O.obj M) = adj.counit.app (O.obj M) :=
    Adjunction.leftAdjointUniq_hom_app_counit adj E.toAdjunction (O.obj M)
  rw [h1, adj.homEquiv_unit, adj.right_triangle_components, Category.comp_id]

attribute [local irreducible] isoOfAdjEquivComparison

/-- Comparison isomorphism identifying `Sheaf.moduleInverseImage φ.geometric R` with
`O ⋙ pushforward (modulePullbackRingMap φ)` for `continuousPushforwardRingedMorphism`. -/
private def continuousPushforwardRingedMorphism_comparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) :
    Sheaf.moduleInverseImage (continuousPushforwardRingedMorphism (K := K) F R).geometric R ≅
      SheafOfModules.pushforward.{w} (F := F)
        (𝟙 (ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R)) :
          ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R) ⟶
          (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R)) ⋙
        SheafOfModules.pushforward (F := 𝟭 D)
          (Sheaf.modulePullbackRingMap (continuousPushforwardRingedMorphism (K := K) F R)) := by
  let φ := continuousPushforwardRingedMorphism (K := K) F R
  let g := φ.geometric
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  have hμ (X Z : Sheaf J (Type w)) :
      Functor.LaxMonoidal.μ g.L X Z = 𝟙 (g.L.obj X ⊗ g.L.obj Z) := by
    refine CartesianMonoidalCategory.hom_ext (X := g.L.obj X) (Y := g.L.obj Z)
      (Functor.LaxMonoidal.μ g.L X Z) (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst g.L X Z).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd g.L X Z).trans (Category.id_comp _).symm
  let A := (Sheaf.sheafCommRingEquivCommRingObj J).functor.obj R
  letI : CommRingObj A.X := A.commRingObj
  let P := ringCatSheaf ((Sheaf.ringedInverseImage g).obj R)
  have hs : (underlyingInverseImageIdentification g).inv.app R = 𝟙 (g.L.obj A.X) := by
    ext V x
    rfl
  refine NatIso.ofComponents (fun M => ?_) ?_
  · let I := (Sheaf.moduleInverseImage g R).obj M
    let N := (SheafOfModules.pushforward.{w} (F := F)
        (𝟙 (ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R)) :
          ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R) ⟶
          (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R)) ⋙
        SheafOfModules.pushforward (F := 𝟭 D) (Sheaf.modulePullbackRingMap φ)).obj M
    let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    letI : AddGrpObj X := Sheaf.moduleSheafAdditiveObject R M
    refine (SheafOfModules.fullyFaithfulForget P).preimageIso
      (PresheafOfModules.isoMk (M₁ := I.val) (M₂ := N.val) (fun V => ?_) ?_)
    · exact (show I.val.obj V ≃ₗ[P.obj.obj V] N.val.obj V from
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := by
            intro a b
            change (Functor.LaxMonoidal.μ g.L X X ≫
              g.L.map (AddMonObj.add (X := X))).hom.app V (a, b) = _
            rw [hμ]
            rfl
          map_smul' := by
            intro c x
            change (((underlyingInverseImageIdentification g).inv.app R ▷ g.L.obj X) ≫
              Functor.LaxMonoidal.μ g.L A.X X ≫
              g.L.map (Sheaf.moduleSheafScalarAction R M)).hom.app V (c, x) = _
            rw [hs, hμ]
            rfl }).toModuleIso
    · intro V W f
      ext x
      rfl
  · intro M N f
    ext V x
    rfl

/-- Pointwise action of `continuousPushforwardRingedMorphism_comparison` on sections. -/
private theorem continuousPushforwardRingedMorphism_comparison_val_app
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (R : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf R))
    (X : Dᵒᵖ)
    (x : ((SheafOfModules.toSheaf
      (ringCatSheaf ((Sheaf.ringedInverseImage
        (continuousPushforwardRingedMorphism (K := K) F R).geometric).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj
      ((Sheaf.moduleInverseImage
        (continuousPushforwardRingedMorphism (K := K) F R).geometric R).obj M)).obj.obj X) :
    HEq (((SheafOfModules.toSheaf
      (ringCatSheaf ((Sheaf.ringedInverseImage
        (continuousPushforwardRingedMorphism (K := K) F R).geometric).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map
      ((continuousPushforwardRingedMorphism_comparison (K := K) F R).hom.app M)).hom.app X x) x :=
  HEq.rfl

/-- A morphism `f : A ⟶ B` of type-valued sheaves between equal objects that acts
heterogeneously as the identity on sections is `eqToHom h`. -/
private theorem sheaf_eq_eqToHom_of_heq_app
    {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    {A B : Sheaf K (Type w)} (h : A = B) (f : A ⟶ B)
    (hf : ∀ (X : Dᵒᵖ) (x : A.obj.obj X), HEq ((f.hom.app X) x) x) :
    f = eqToHom h := by
  subst h
  ext X x
  exact eq_of_heq (hf X x)

/-- Canonical module-pullback identification for `continuousPushforwardRingedMorphism`:
pulling back along `F` agrees with `SheafOfModules.pushforward (F := F) (𝟙 _)`. -/
def continuousPushforwardRingedMorphism_modulePullbackIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    Sheaf.modulePullback R ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R)
        (continuousPushforwardRingedMorphism (K := K) F R) ≅
      SheafOfModules.pushforward.{w} (F := F)
        (𝟙 (ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R)) :
          ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R) ⟶
          (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R)) :=
  isoOfAdjEquivComparison
    (ringIsoPushforwardEquiv
      (Sheaf.modulePullbackRingMap (continuousPushforwardRingedMorphism (K := K) F R))
      (continuousPushforwardRingedMorphism_ringMapInv (K := K) F R)
      (continuousPushforwardRingedMorphism_ringMap_hom_inv (K := K) F R)
      (continuousPushforwardRingedMorphism_ringMap_inv_hom (K := K) F R))
    (SheafOfModules.pullbackPushforwardAdjunction
      (Sheaf.modulePullbackRingMap (continuousPushforwardRingedMorphism (K := K) F R)))
    (continuousPushforwardRingedMorphism_comparison (K := K) F R)

/-- Composing with `(eqToIso h).hom.app X` preserves heterogeneous equality. -/
private theorem comp_eqToIso_hom_app_heq
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F₁ F₂ : 𝒞 ⥤ 𝒟} (h : F₁ = F₂) {A : 𝒟} {X : 𝒞} (f : A ⟶ F₁.obj X) :
    HEq f (f ≫ (eqToIso h).hom.app X) := by
  subst h
  simp

/-- Abstract helper reducing `continuousPushforwardRingedMorphism_modulePullbackIso_mate`
to the underlying sheaf equation for the `pullbackPushforwardAdjunction` mate, with `φ`
kept opaque so `sheafPushforwardCocontinuous` is never unfolded. -/
private theorem modulePullback_mate_of_underlying_eqToHom
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (N : SheafOfModules.{w} (ringCatSheaf S))
    (f : (Sheaf.modulePullback R S φ).obj M ⟶ N)
    (hX : φ.geometric.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M) =
      (SheafOfModules.toSheaf (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj
        ((Sheaf.moduleInverseImage φ.geometric R).obj M))
    (hL : (SheafOfModules.toSheaf (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj
        ((Sheaf.moduleInverseImage φ.geometric R).obj M) =
      (SheafOfModules.toSheaf (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj
        ((SheafOfModules.pushforward (F := 𝟭 D) (Sheaf.modulePullbackRingMap φ)).obj N))
    (htrans : (SheafOfModules.toSheaf (ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).map
        ((SheafOfModules.pullbackPushforwardAdjunction (Sheaf.modulePullbackRingMap φ)).homEquiv
          ((Sheaf.moduleInverseImage φ.geometric R).obj M) N f) = eqToHom hL) :
    HEq ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map
        ((Sheaf.modulePullbackDirectImageAdjunction R S φ).homEquiv M N f))
      (φ.geometric.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M)) := by
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  have h1 := comp_eqToIso_hom_app_heq (Sheaf.moduleDirectImage_comp_underlying φ)
    (U.map ((Sheaf.modulePullbackDirectImageAdjunction R S φ).homEquiv M N f))
  refine h1.trans ?_
  rw [Sheaf.modulePullback_mate_underlying φ M N f]
  have h2 : ∀ {X Y : Sheaf K (Type w)} (hX' : φ.geometric.L.obj (U.obj M) = X) (h' : X = Y)
      (k : φ.geometric.L.obj (U.obj M) ⟶ Y),
      HEq k (eqToHom h') →
      HEq (φ.geometric.adj.homEquiv (U.obj M) Y k) (φ.geometric.adj.unit.app (U.obj M)) := by
    intro X Y hX' h' k hk
    subst hX'; subst h'
    rw [eq_of_heq hk, eqToHom_refl, φ.geometric.adj.homEquiv_id]
  exact h2 hX hL _ (heq_of_eq htrans)

/-- The underlying sheaf map of the transpose of
`continuousPushforwardRingedMorphism_modulePullbackIso` across
`modulePullbackDirectImageAdjunction` is the geometric unit. -/
theorem continuousPushforwardRingedMorphism_modulePullbackIso_mate
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let φ := continuousPushforwardRingedMorphism (K := K) F R
    let b := continuousPushforwardRingedMorphism_modulePullbackIso (K := K) F R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    HEq (U.map ((Sheaf.modulePullbackDirectImageAdjunction R _ φ).homEquiv M _ (b.hom.app M)))
      (φ.geometric.adj.unit.app (U.obj M)) := by
  intro φ b U
  let S := (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R
  let P := ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)
  let V := SheafOfModules.toSheaf P ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let O : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S) :=
    SheafOfModules.pushforward.{w} (F := F)
      (𝟙 (ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R)) :
        ringCatSheaf ((F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R) ⟶
        (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R))
  have hX : φ.geometric.L.obj (U.obj M) =
      V.obj ((Sheaf.moduleInverseImage φ.geometric R).obj M) := by
    apply ObjectProperty.FullSubcategory.ext; rfl
  have hL : V.obj ((Sheaf.moduleInverseImage φ.geometric R).obj M) =
      V.obj ((SheafOfModules.pushforward (F := 𝟭 D) (Sheaf.modulePullbackRingMap φ)).obj (O.obj M)) := by
    apply ObjectProperty.FullSubcategory.ext; rfl
  have htrans : V.map ((SheafOfModules.pullbackPushforwardAdjunction
      (Sheaf.modulePullbackRingMap φ)).homEquiv
      ((Sheaf.moduleInverseImage φ.geometric R).obj M) (O.obj M) (b.hom.app M)) =
      eqToHom hL := by
    have hmate := isoOfAdjEquivComparison_homEquiv
      (ringIsoPushforwardEquiv
        (Sheaf.modulePullbackRingMap (continuousPushforwardRingedMorphism (K := K) F R))
        (continuousPushforwardRingedMorphism_ringMapInv (K := K) F R)
        (continuousPushforwardRingedMorphism_ringMap_hom_inv (K := K) F R)
        (continuousPushforwardRingedMorphism_ringMap_inv_hom (K := K) F R))
      (SheafOfModules.pullbackPushforwardAdjunction
        (Sheaf.modulePullbackRingMap (continuousPushforwardRingedMorphism (K := K) F R)))
      (continuousPushforwardRingedMorphism_comparison (K := K) F R) M
    exact (congrArg V.map hmate).trans
      (sheaf_eq_eqToHom_of_heq_app hL _ (fun X x =>
        continuousPushforwardRingedMorphism_comparison_val_app (K := K) F R M X x))
  exact modulePullback_mate_of_underlying_eqToHom φ M (O.obj M) (b.hom.app M) hX hL htrans

/-- The standard slice projection ringed-topos morphism `R → R.over U`. -/
def sliceProjectionStd
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (U : C) :
    Sheaf.RingedToposMorphism R (R.over U) :=
  continuousPushforwardRingedMorphism (K := J.over U) (Over.forget U) R

/-- The inverse image of `sliceProjectionStd R U` is `J.overPullback (Type w) U`. -/
theorem sliceProjectionStd_geometric_L
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (U : C) :
    (sliceProjectionStd R U).geometric.L = J.overPullback (Type w) U := by
  unfold sliceProjectionStd continuousPushforwardRingedMorphism
  rfl

/-- The standard slice transition ringed-topos morphism `R.over U → R.over U'`
for a morphism `a : U' ⟶ U`. -/
def sliceMapRingedMorphism
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U) :
    Sheaf.RingedToposMorphism (R.over U) (R.over U') :=
  continuousPushforwardRingedMorphism (K := J.over U') (Over.map a) (R.over U)

/-- The inverse image of `sliceMapRingedMorphism R a` is `sheafPushforwardContinuous` along `Over.map a`. -/
theorem sliceMapRingedMorphism_geometric_L
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U) :
    (sliceMapRingedMorphism R a).geometric.L =
      (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) := by
  unfold sliceMapRingedMorphism continuousPushforwardRingedMorphism
  rfl

/-- Canonical module-pullback identification for `sliceProjectionStd`. -/
def sliceProjectionStd_modulePullbackIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    Sheaf.modulePullback R (R.over U) (sliceProjectionStd R U) ≅
      SheafOfModules.overFunctor.{w} (ringCatSheaf R) U :=
  continuousPushforwardRingedMorphism_modulePullbackIso (K := J.over U) (Over.forget U) R

/-- Canonical module-pullback identification for `sliceMapRingedMorphism`. -/
def sliceMapRingedMorphism_modulePullbackIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}] :
    Sheaf.modulePullback (R.over U) (R.over U') (sliceMapRingedMorphism R a) ≅
      SheafOfModules.overMap.{w} (ringCatSheaf R) a :=
  continuousPushforwardRingedMorphism_modulePullbackIso (K := J.over U') (Over.map a) (R.over U)

/-- Any ringed-topos morphism `r : R → R.over U` whose inverse image is identified
with `J.overPullback (Type w) U` compatibly with the structure map is canonically
2-isomorphic to `sliceProjectionStd R U` with `alpha = e`. -/
def sliceProjIsoStd
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (U : C)
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hStruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    Sheaf.RingedToposMorphism.Iso r (sliceProjectionStd R U) := by
  let gIso : GeometricMorphism.Iso r.geometric (sliceProjectionStd R U).geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
      (e ≪≫ (eqToIso (sliceProjectionStd_geometric_L R U)).symm)
  refine ⟨gIso, ?_⟩
  apply (sheafCompose (J.over U) (forget CommRingCat.{w})).map_injective
  rw [CategoryTheory.Functor.map_comp]
  have hUid : ∀ (g : GeometricMorphism J (J.over U)) (A : Sheaf J CommRingCat.{w}),
      (underlyingInverseImageIdentification g).hom.app A =
        𝟙 (g.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj A)) :=
    fun g A => Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id g A
  have hTwo : (sheafCompose (J.over U) (forget CommRingCat.{w})).map
        ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison gIso).hom.app R) =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
        (eqToIso (sliceProjectionStd_geometric_L R U)).inv.app
          ((sheafCompose J (forget CommRingCat.{w})).obj R) := by
    rw [Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison_hom_app gIso R]
    rfl
  have hStd : (sheafCompose (J.over U) (forget CommRingCat.{w})).map
        (sliceProjectionStd R U).structureMap =
      (eqToIso (sliceProjectionStd_geometric_L R U)).hom.app
        ((sheafCompose J (forget CommRingCat.{w})).obj R) := by
    have h := continuousPushforwardRingedMorphism_struct_underlying (K := J.over U) (Over.forget U) R
    rw [hUid (continuousPushforwardRingedMorphism (K := J.over U) (Over.forget U) R).geometric R] at h
    ext V x
    exact congrArg (fun k => k.hom.app V x) h
  rw [hTwo, hStd, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [hUid r.geometric R] at hStruct
  ext V x
  exact (congrArg (fun k => k.hom.app V x) hStruct).symm

/-- Canonical module-pullback identification for any slice projection `r` equipped
with `e` and `hStruct`, obtained via `sliceProjIsoStd`. -/
def sliceProj_modulePullbackIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hStruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    Sheaf.modulePullback R (R.over U) r ≅
      SheafOfModules.overFunctor.{w} (ringCatSheaf R) U :=
  Sheaf.modulePullbackTwoIso.{w} (sliceProjIsoStd R U r e hStruct) ≪≫
    sliceProjectionStd_modulePullbackIso R U

/-- The standard relocalization triangle 2-isomorphism
`comp (sliceProjectionStd R U) (sliceMapRingedMorphism R a) ≅ sliceProjectionStd R U'`. -/
def sliceProjStdTwoIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U) :
    Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (sliceProjectionStd R U) (sliceMapRingedMorphism R a))
      (sliceProjectionStd R U') := by
  have heq : (Over.forget U').sheafPushforwardContinuous (Type w) (J.over U') J =
      (Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J ⋙
        (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) :=
    Stacks.inverseImage_eq J a (Type w)
  let gIso : GeometricMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (sliceProjectionStd R U)
        (sliceMapRingedMorphism R a)).geometric
      (sliceProjectionStd R U').geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage (eqToIso heq.symm)
  refine ⟨gIso, ?_⟩
  apply (sheafCompose (J.over U') (forget CommRingCat.{w})).map_injective
  ext V x
  rfl

/-- The relocalization triangle 2-isomorphism for arbitrary slice projections `rU, rU'`
equipped with `(eU, hStructU)` and `(eU', hStructU')`. -/
def sliceProjTwoIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    (rU : Sheaf.RingedToposMorphism R (R.over U))
    (rU' : Sheaf.RingedToposMorphism R (R.over U'))
    (eU : rU.geometric.L ≅ J.overPullback (Type w) U)
    (eU' : rU'.geometric.L ≅ J.overPullback (Type w) U')
    (hStructU : (underlyingInverseImageIdentification rU.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map rU.structureMap =
      eU.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hStructU' : (underlyingInverseImageIdentification rU'.geometric).hom.app R ≫
        (sheafCompose (J.over U') (forget CommRingCat.{w})).map rU'.structureMap =
      eU'.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rU (sliceMapRingedMorphism R a)) rU' :=
  (ringedToposIsoWhiskerRight (sliceProjIsoStd R U rU eU hStructU)
      (sliceMapRingedMorphism R a)).trans
    ((sliceProjStdTwoIso R a).trans
      (ringedToposIsoSymm (sliceProjIsoStd R U' rU' eU' hStructU')))

/-- Explicit formula for the inverse-image isomorphism of `sliceProjTwoIso`. -/
theorem sliceProjTwoIso_alpha
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    (rU : Sheaf.RingedToposMorphism R (R.over U))
    (rU' : Sheaf.RingedToposMorphism R (R.over U'))
    (eU : rU.geometric.L ≅ J.overPullback (Type w) U)
    (eU' : rU'.geometric.L ≅ J.overPullback (Type w) U')
    (hStructU : (underlyingInverseImageIdentification rU.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map rU.structureMap =
      eU.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hStructU' : (underlyingInverseImageIdentification rU'.geometric).hom.app R ≫
        (sheafCompose (J.over U') (forget CommRingCat.{w})).map rU'.structureMap =
      eU'.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    (sliceProjTwoIso R a rU rU' eU eU' hStructU hStructU').toGeometricIso.alpha =
      Functor.isoWhiskerRight eU (sliceMapRingedMorphism R a).geometric.L ≪≫
        eqToIso (by
          rw [sliceMapRingedMorphism_geometric_L]
          exact (Stacks.inverseImage_eq J a (Type w)).symm) ≪≫ eU'.symm := by
  simp only [sliceProjTwoIso, Sheaf.RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha]
  apply Iso.ext; apply NatTrans.ext; funext F
  dsimp only [ringedToposIsoWhiskerRight, sliceProjIsoStd, sliceProjStdTwoIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  simp only [Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  ext V x
  rfl

/-- Inverse-image isomorphism of `ringedToposIsoWhiskerRight`. -/
theorem ringedToposIsoWhiskerRight_alpha
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    {f f' : Sheaf.RingedToposMorphism R S} (t : Sheaf.RingedToposMorphism.Iso f f')
    (g : Sheaf.RingedToposMorphism S T) :
    (ringedToposIsoWhiskerRight t g).toGeometricIso.alpha =
      Functor.isoWhiskerRight t.toGeometricIso.alpha g.geometric.L := by
  unfold ringedToposIsoWhiskerRight
  exact (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
    (f := GeometricMorphism.comp f.geometric g.geometric)
    (g := GeometricMorphism.comp f'.geometric g.geometric)
    (Functor.isoWhiskerRight t.toGeometricIso.alpha g.geometric.L)).1

/-- Definition equation for `sliceProjTwoIso`. -/
theorem sliceProjTwoIso_def
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    (rU : Sheaf.RingedToposMorphism R (R.over U))
    (rU' : Sheaf.RingedToposMorphism R (R.over U'))
    (eU : rU.geometric.L ≅ J.overPullback (Type w) U)
    (eU' : rU'.geometric.L ≅ J.overPullback (Type w) U')
    (hStructU : (underlyingInverseImageIdentification rU.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map rU.structureMap =
      eU.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hStructU' : (underlyingInverseImageIdentification rU'.geometric).hom.app R ≫
        (sheafCompose (J.over U') (forget CommRingCat.{w})).map rU'.structureMap =
      eU'.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    sliceProjTwoIso R a rU rU' eU eU' hStructU hStructU' =
      (ringedToposIsoWhiskerRight (sliceProjIsoStd R U rU eU hStructU)
          (sliceMapRingedMorphism R a)).trans
        ((sliceProjStdTwoIso R a).trans
          (ringedToposIsoSymm (sliceProjIsoStd R U' rU' eU' hStructU'))) := by
  unfold sliceProjTwoIso
  rfl

/-- Definition equation for `sliceProj_modulePullbackIso`. -/
theorem sliceProj_modulePullbackIso_def
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hStruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    sliceProj_modulePullbackIso R U r e hStruct =
      Sheaf.modulePullbackTwoIso.{w} (sliceProjIsoStd R U r e hStruct) ≪≫
        sliceProjectionStd_modulePullbackIso R U := by
  unfold sliceProj_modulePullbackIso
  rfl

/-- Inverse-image isomorphism of `sliceProjStdTwoIso` is an `eqToIso`. -/
theorem sliceProjStdTwoIso_alpha
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U) :
    ∃ hL : (Sheaf.RingedToposMorphism.comp (sliceProjectionStd R U)
        (sliceMapRingedMorphism R a)).geometric.L = (sliceProjectionStd R U').geometric.L,
      (sliceProjStdTwoIso R a).toGeometricIso.alpha = eqToIso hL := by
  have heq : (Over.forget U').sheafPushforwardContinuous (Type w) (J.over U') J =
      (Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J ⋙
        (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) :=
    Stacks.inverseImage_eq J a (Type w)
  refine ⟨heq.symm, ?_⟩
  unfold sliceProjStdTwoIso
  exact (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections (eqToIso heq.symm)).1

/-- Transport a mate `HEq` across heterogeneous equalities of the target ring sheaf,
morphism, module, and pullback map, taking `h` first so `S, φ, N, f` are inferred directly
from `h` without ever unifying `moduleDirectImage` terms. -/
private theorem mate_cast_heq
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}}
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    {S S' : Sheaf K CommRingCat.{w}}
    {φ : Sheaf.RingedToposMorphism R S} {φ' : Sheaf.RingedToposMorphism R S'}
    {N : SheafOfModules.{w} (ringCatSheaf S)} {N' : SheafOfModules.{w} (ringCatSheaf S')}
    {f : (Sheaf.modulePullback R S φ).obj M ⟶ N}
    {f' : (Sheaf.modulePullback R S' φ').obj M ⟶ N'}
    (h : HEq ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
      ((Sheaf.modulePullbackDirectImageAdjunction R S φ).homEquiv M N f))
      (φ.geometric.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M)))
    (hS : S = S') (hφ : HEq φ φ') (hN : HEq N N') (hf : HEq f f') :
    HEq ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
      ((Sheaf.modulePullbackDirectImageAdjunction R S' φ').homEquiv M N' f'))
      (φ'.geometric.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M)) := by
  subst hS
  cases hφ; cases hN; cases hf
  exact h

/-- Mate formula for `sliceProjectionStd_modulePullbackIso`. -/
theorem sliceProjectionStd_modulePullbackIso_mate
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let bU := sliceProjectionStd_modulePullbackIso R U
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let N : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
    HEq (UR.map ((Sheaf.modulePullbackDirectImageAdjunction R (R.over U) rU).homEquiv M N
          (bU.hom.app M)))
      (rU.geometric.adj.unit.app (UR.obj M)) := by
  intro rU bU UR N
  exact mate_cast_heq
    (continuousPushforwardRingedMorphism_modulePullbackIso_mate
      (K := J.over U) (Over.forget U) R M)
    rfl (by unfold rU sliceProjectionStd; exact HEq.rfl) HEq.rfl
    (by unfold bU sliceProjectionStd_modulePullbackIso; exact HEq.rfl)

/-- Mate formula for `sliceMapRingedMorphism_modulePullbackIso`. -/
theorem sliceMapRingedMorphism_modulePullbackIso_mate
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf (R.over U))) :
    let gA := sliceMapRingedMorphism R a
    let bA := sliceMapRingedMorphism_modulePullbackIso R a
    let WU := SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    let N : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M
    HEq (WU.map ((Sheaf.modulePullbackDirectImageAdjunction (R.over U) (R.over U') gA).homEquiv
          M N (bA.hom.app M)))
      (gA.geometric.adj.unit.app (WU.obj M)) := by
  intro gA bA WU N
  exact mate_cast_heq
    (continuousPushforwardRingedMorphism_modulePullbackIso_mate
      (K := J.over U') (Over.map a) (R.over U) M)
    rfl (by unfold gA sliceMapRingedMorphism; exact HEq.rfl) HEq.rfl
    (by unfold bA sliceMapRingedMorphism_modulePullbackIso; exact HEq.rfl)

end SliceRingedMorphisms

end HodgeAtoms.Stack
