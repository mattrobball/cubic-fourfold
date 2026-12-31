module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_right_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace CategoryTheory.Sheaf

universe w

set_option backward.isDefEq.respectTransparency false

local instance
    {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}]
    [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    (m : RingedToposMorphism R₁ R₂) :
    (modulePullback R₁ R₂ m).Additive :=
  (modulePullback_preserves_kflat_and_quasi_iso R₁ R₂ m).choose

local instance
    {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}]
    [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    (m : RingedToposMorphism R₁ R₂) :
    Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₂ m).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (modulePullback_preserves_kflat_and_quasi_iso R₁ R₂ m).choose_spec.2

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- Left half of the hexagon coherence identity. -/
theorem ringedToposTotalPullback_hexagon_left
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃]
    [Category.{w} D₁] [Category.{w} D₂] [Category.{w} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₂ AddCommGrpCat.{w}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₃ AddCommGrpCat.{w}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {S₁ : Sheaf K₁ CommRingCat.{w}} {S₂ : Sheaf K₂ CommRingCat.{w}} {S₃ : Sheaf K₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₃))]
    (bZ : RingedToposMorphism R₁ R₂) (aZ : RingedToposMorphism R₂ R₃)
    (abZ : RingedToposMorphism R₁ R₃)
    (bE : RingedToposMorphism S₁ S₂) (aE : RingedToposMorphism S₂ S₃)
    (abE : RingedToposMorphism S₁ S₃)
    (εZ : RingedToposMorphism R₁ S₁) (εY : RingedToposMorphism R₂ S₂)
    (εX : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso abZ (RingedToposMorphism.comp bZ aZ))
    (etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE))
    (sq_a : RingedToposMorphism.Iso (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE))
    (sq_b : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE))
    (sq_ab : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp εZ abE))
    (ez : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp (RingedToposMorphism.comp bZ aZ) εX))
    (hez : ez.toGeometricIso.alpha =
      Functor.isoWhiskerRight z.toGeometricIso.alpha εX.geometric.L)
    (ea : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ (RingedToposMorphism.comp aZ εX))
      (RingedToposMorphism.comp bZ (RingedToposMorphism.comp εY aE)))
    (hea : ea.toGeometricIso.alpha =
      Functor.isoWhiskerLeft bZ.geometric.L sq_a.toGeometricIso.alpha)
    (eb : RingedToposMorphism.Iso (RingedToposMorphism.comp (RingedToposMorphism.comp bZ εY) aE)
      (RingedToposMorphism.comp (RingedToposMorphism.comp εZ bE) aE))
    (heb : eb.toGeometricIso.alpha =
      Functor.isoWhiskerRight sq_b.toGeometricIso.alpha aE.geometric.L)
    (eE : RingedToposMorphism.Iso (RingedToposMorphism.comp εZ abE)
      (RingedToposMorphism.comp εZ (RingedToposMorphism.comp bE aE)))
    (heE : eE.toGeometricIso.alpha =
      Functor.isoWhiskerLeft εZ.geometric.L etIso.toGeometricIso.alpha)
    (hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))))  :
    let cmp_ab := (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
      totalPullbackCompositionComparison.{w} εZ abE
    let Mid : _ ≅ _ :=
      totalPullbackTwoMorphismComparison.{w} ez ≪≫
        totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ aZ εX) ≪≫
        totalPullbackTwoMorphismComparison.{w} ea ≪≫
        (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
        totalPullbackTwoMorphismComparison.{w} eb ≪≫
        totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator εZ bE aE) ≪≫
        totalPullbackCompositionComparison.{w} εZ
          (RingedToposMorphism.comp bE aE) ≪≫
        Functor.isoWhiskerLeft L(εZ)
          (totalPullbackCompositionComparison.{w} bE aE)
    cmp_ab ≪≫
      Functor.isoWhiskerLeft L(εZ)
        (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
          totalPullbackCompositionComparison.{w} bE aE) =
      (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫ Mid := by
  intro cmp_ab Mid
  have hLz := totalPullbackCompositionComparison_left_naturality.{w} εX z ez hez
  have hRE := totalPullbackCompositionComparison_right_naturality.{w} εZ etIso eE heE
  have hSymmA2 :
      totalPullbackTwoMorphismComparison.{w}
          (ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)) =
        (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ εY aE)).symm := by
    apply Iso.ext
    exact HodgeAtoms.Stack.totalPullbackTwoMorphismComparison_symm
      (RingedToposMorphism.associator bZ εY aE)
  have hL :
      totalPullbackCompositionComparison.{w} abZ εX ≪≫
        (cmp_ab ≪≫
          Functor.isoWhiskerLeft L(εZ)
            (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
              totalPullbackCompositionComparison.{w} bE aE)) = Mid := by
    calc
      totalPullbackCompositionComparison.{w} abZ εX ≪≫
          (cmp_ab ≪≫
            Functor.isoWhiskerLeft L(εZ)
              (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
                totalPullbackCompositionComparison.{w} bE aE))
        = (totalPullbackCompositionComparison.{w} abZ εX ≪≫
              (totalPullbackCompositionComparison.{w} abZ εX).symm) ≪≫
            ((totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
                totalPullbackCompositionComparison.{w} εZ abE) ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
                  totalPullbackCompositionComparison.{w} bE aE)) := by
          dsimp only [cmp_ab]
          simp only [Iso.trans_assoc]
      _ = (totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
              totalPullbackCompositionComparison.{w} εZ abE) ≪≫
            Functor.isoWhiskerLeft L(εZ)
              (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
                totalPullbackCompositionComparison.{w} bE aE) := by
          rw [Iso.self_symm_id, Iso.refl_trans]
      _ = (totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
              totalPullbackCompositionComparison.{w} εZ abE) ≪≫
            (Functor.isoWhiskerLeft L(εZ)
                (totalPullbackTwoMorphismComparison.{w} etIso) ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackCompositionComparison.{w} bE aE)) := by
          rw [Functor.isoWhiskerLeft_trans]
      _ = totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
            ((totalPullbackCompositionComparison.{w} εZ abE ≪≫
                Functor.isoWhiskerLeft L(εZ)
                  (totalPullbackTwoMorphismComparison.{w} etIso)) ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackCompositionComparison.{w} bE aE)) := by
          simp only [Iso.trans_assoc]
      _ = totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
            ((totalPullbackTwoMorphismComparison.{w} eE ≪≫
                totalPullbackCompositionComparison.{w} εZ
                  (RingedToposMorphism.comp bE aE)) ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackCompositionComparison.{w} bE aE)) := by
          erw [← hRE]
      _ = (totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
              totalPullbackTwoMorphismComparison.{w} eE) ≪≫
            (totalPullbackCompositionComparison.{w} εZ
                (RingedToposMorphism.comp bE aE) ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackCompositionComparison.{w} bE aE)) := by
          simp only [Iso.trans_assoc]
      _ = totalPullbackTwoMorphismComparison.{w} (sq_ab.trans eE) ≪≫
            (totalPullbackCompositionComparison.{w} εZ
                (RingedToposMorphism.comp bE aE) ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackCompositionComparison.{w} bE aE)) := by
          rw [← totalPullbackTwoMorphismComparison_trans sq_ab eE]
      _ = totalPullbackTwoMorphismComparison.{w}
              (ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
                (ea.trans ((ringedToposIsoSymm
                    (RingedToposMorphism.associator bZ εY aE)).trans
                  (eb.trans (RingedToposMorphism.associator εZ bE aE)))))) ≪≫
            (totalPullbackCompositionComparison.{w} εZ
                (RingedToposMorphism.comp bE aE) ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackCompositionComparison.{w} bE aE)) := by
          rw [hhex]
      _ = Mid := by
          simp only [totalPullbackTwoMorphismComparison_trans, hSymmA2]
          dsimp only [Mid]
          simp only [Iso.trans_assoc]
  have hFL :
      cmp_ab ≪≫
        Functor.isoWhiskerLeft L(εZ)
          (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
            totalPullbackCompositionComparison.{w} bE aE) =
      (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫ Mid := by
    calc
      cmp_ab ≪≫
        Functor.isoWhiskerLeft L(εZ)
          (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
            totalPullbackCompositionComparison.{w} bE aE)
        = ((totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫
              totalPullbackCompositionComparison.{w} abZ εX) ≪≫
            (cmp_ab ≪≫
              Functor.isoWhiskerLeft L(εZ)
                (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
                  totalPullbackCompositionComparison.{w} bE aE)) := by
          rw [Iso.symm_self_id, Iso.refl_trans]
      _ = (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫
            (totalPullbackCompositionComparison.{w} abZ εX ≪≫
              (cmp_ab ≪≫
                Functor.isoWhiskerLeft L(εZ)
                  (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
                    totalPullbackCompositionComparison.{w} bE aE))) := by
          simp only [Iso.trans_assoc]
      _ = (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫ Mid := by
          rw [hL]
  exact hFL

/-- The associator-2 rearrangement used in the right half of the hexagon coherence. -/
theorem ringedToposTotalPullback_hexagon_assoc2
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃]
    [Category.{w} D₁] [Category.{w} D₂] [Category.{w} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₂ AddCommGrpCat.{w}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₃ AddCommGrpCat.{w}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {S₁ : Sheaf K₁ CommRingCat.{w}} {S₂ : Sheaf K₂ CommRingCat.{w}} {S₃ : Sheaf K₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₃))]
    (bZ : RingedToposMorphism R₁ R₂) (aZ : RingedToposMorphism R₂ R₃)
    (abZ : RingedToposMorphism R₁ R₃)
    (bE : RingedToposMorphism S₁ S₂) (aE : RingedToposMorphism S₂ S₃)
    (abE : RingedToposMorphism S₁ S₃)
    (εZ : RingedToposMorphism R₁ S₁) (εY : RingedToposMorphism R₂ S₂)
    (εX : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso abZ (RingedToposMorphism.comp bZ aZ))
    (etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE))
    (sq_a : RingedToposMorphism.Iso (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE))
    (sq_b : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE))
    (sq_ab : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp εZ abE))
    (ez : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp (RingedToposMorphism.comp bZ aZ) εX))
    (hez : ez.toGeometricIso.alpha =
      Functor.isoWhiskerRight z.toGeometricIso.alpha εX.geometric.L)
    (ea : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ (RingedToposMorphism.comp aZ εX))
      (RingedToposMorphism.comp bZ (RingedToposMorphism.comp εY aE)))
    (hea : ea.toGeometricIso.alpha =
      Functor.isoWhiskerLeft bZ.geometric.L sq_a.toGeometricIso.alpha)
    (eb : RingedToposMorphism.Iso (RingedToposMorphism.comp (RingedToposMorphism.comp bZ εY) aE)
      (RingedToposMorphism.comp (RingedToposMorphism.comp εZ bE) aE))
    (heb : eb.toGeometricIso.alpha =
      Functor.isoWhiskerRight sq_b.toGeometricIso.alpha aE.geometric.L)
    (eE : RingedToposMorphism.Iso (RingedToposMorphism.comp εZ abE)
      (RingedToposMorphism.comp εZ (RingedToposMorphism.comp bE aE)))
    (heE : eE.toGeometricIso.alpha =
      Functor.isoWhiskerLeft εZ.geometric.L etIso.toGeometricIso.alpha)
    (hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))))  :
      (totalPullbackCompositionComparison.{w} bZ
          (RingedToposMorphism.comp εY aE) ≪≫
        Functor.isoWhiskerLeft L(bZ)
          (totalPullbackCompositionComparison.{w} εY aE)) ≪≫
        (Functor.associator L(bZ) L(εY) L(aE)).symm =
      (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
        (totalPullbackCompositionComparison.{w}
            (RingedToposMorphism.comp bZ εY) aE ≪≫
          Functor.isoWhiskerRight
            (totalPullbackCompositionComparison.{w} bZ εY) L(aE)) := by
  have hAssoc2 :
      totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator bZ εY aE) ≪≫
        totalPullbackCompositionComparison.{w} bZ (RingedToposMorphism.comp εY aE) ≪≫
        Functor.isoWhiskerLeft L(bZ) (totalPullbackCompositionComparison.{w} εY aE) =
      totalPullbackCompositionComparison.{w} (RingedToposMorphism.comp bZ εY) aE ≪≫
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} bZ εY) L(aE) ≪≫
        Functor.associator L(bZ) L(εY) L(aE) := by
    rw [totalPullbackTwoMorphismComparison_eq_coherence (RingedToposMorphism.associator bZ εY aE)]
    exact (ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec.choose_spec.choose_spec.2.2.2.1
      bZ εY aE
  calc
    (totalPullbackCompositionComparison.{w} bZ
        (RingedToposMorphism.comp εY aE) ≪≫
      Functor.isoWhiskerLeft L(bZ)
        (totalPullbackCompositionComparison.{w} εY aE)) ≪≫
      (Functor.associator L(bZ) L(εY) L(aE)).symm
      = ((totalPullbackTwoMorphismComparison.{w}
            (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
          totalPullbackTwoMorphismComparison.{w}
            (RingedToposMorphism.associator bZ εY aE)) ≪≫
        ((totalPullbackCompositionComparison.{w} bZ
            (RingedToposMorphism.comp εY aE) ≪≫
          Functor.isoWhiskerLeft L(bZ)
            (totalPullbackCompositionComparison.{w} εY aE)) ≪≫
          (Functor.associator L(bZ) L(εY) L(aE)).symm) := by
        rw [Iso.symm_self_id, Iso.refl_trans]
    _ = (totalPullbackTwoMorphismComparison.{w}
            (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
        ((totalPullbackTwoMorphismComparison.{w}
            (RingedToposMorphism.associator bZ εY aE) ≪≫
          (totalPullbackCompositionComparison.{w} bZ
              (RingedToposMorphism.comp εY aE) ≪≫
            Functor.isoWhiskerLeft L(bZ)
              (totalPullbackCompositionComparison.{w} εY aE))) ≪≫
          (Functor.associator L(bZ) L(εY) L(aE)).symm) := by
        simp only [Iso.trans_assoc]
    _ = (totalPullbackTwoMorphismComparison.{w}
            (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
        ((totalPullbackCompositionComparison.{w}
            (RingedToposMorphism.comp bZ εY) aE ≪≫
          Functor.isoWhiskerRight
            (totalPullbackCompositionComparison.{w} bZ εY) L(aE) ≪≫
          Functor.associator L(bZ) L(εY) L(aE)) ≪≫
          (Functor.associator L(bZ) L(εY) L(aE)).symm) := by
        rw [hAssoc2]
    _ = (totalPullbackTwoMorphismComparison.{w}
            (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
        (totalPullbackCompositionComparison.{w}
            (RingedToposMorphism.comp bZ εY) aE ≪≫
          Functor.isoWhiskerRight
            (totalPullbackCompositionComparison.{w} bZ εY) L(aE)) := by
        simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- First half of the right-hand side reduction in the hexagon coherence. -/
theorem ringedToposTotalPullback_hexagon_right_start
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃]
    [Category.{w} D₁] [Category.{w} D₂] [Category.{w} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₂ AddCommGrpCat.{w}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₃ AddCommGrpCat.{w}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {S₁ : Sheaf K₁ CommRingCat.{w}} {S₂ : Sheaf K₂ CommRingCat.{w}} {S₃ : Sheaf K₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₃))]
    (bZ : RingedToposMorphism R₁ R₂) (aZ : RingedToposMorphism R₂ R₃)
    (abZ : RingedToposMorphism R₁ R₃)
    (bE : RingedToposMorphism S₁ S₂) (aE : RingedToposMorphism S₂ S₃)
    (abE : RingedToposMorphism S₁ S₃)
    (εZ : RingedToposMorphism R₁ S₁) (εY : RingedToposMorphism R₂ S₂)
    (εX : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso abZ (RingedToposMorphism.comp bZ aZ))
    (etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE))
    (sq_a : RingedToposMorphism.Iso (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE))
    (sq_b : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE))
    (sq_ab : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp εZ abE))
    (ez : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp (RingedToposMorphism.comp bZ aZ) εX))
    (hez : ez.toGeometricIso.alpha =
      Functor.isoWhiskerRight z.toGeometricIso.alpha εX.geometric.L)
    (ea : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ (RingedToposMorphism.comp aZ εX))
      (RingedToposMorphism.comp bZ (RingedToposMorphism.comp εY aE)))
    (hea : ea.toGeometricIso.alpha =
      Functor.isoWhiskerLeft bZ.geometric.L sq_a.toGeometricIso.alpha)
    (eb : RingedToposMorphism.Iso (RingedToposMorphism.comp (RingedToposMorphism.comp bZ εY) aE)
      (RingedToposMorphism.comp (RingedToposMorphism.comp εZ bE) aE))
    (heb : eb.toGeometricIso.alpha =
      Functor.isoWhiskerRight sq_b.toGeometricIso.alpha aE.geometric.L)
    (eE : RingedToposMorphism.Iso (RingedToposMorphism.comp εZ abE)
      (RingedToposMorphism.comp εZ (RingedToposMorphism.comp bE aE)))
    (heE : eE.toGeometricIso.alpha =
      Functor.isoWhiskerLeft εZ.geometric.L etIso.toGeometricIso.alpha)
    (hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))))   :
    let cmp_a := (totalPullbackCompositionComparison.{w} aZ εX).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_a ≪≫
      totalPullbackCompositionComparison.{w} εY aE
    let cmp_b := (totalPullbackCompositionComparison.{w} bZ εY).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_b ≪≫
      totalPullbackCompositionComparison.{w} εZ bE
    totalPullbackCompositionComparison.{w} abZ εX ≪≫
      (Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{w} z ≪≫
            totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
        Functor.associator L(bZ) L(aZ) L(εX) ≪≫
        Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
        (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
        Functor.isoWhiskerRight cmp_b L(aE) ≪≫
        Functor.associator L(εZ) L(bE) L(aE)) =
      totalPullbackTwoMorphismComparison.{w} ez ≪≫
            (totalPullbackTwoMorphismComparison.{w}
                (RingedToposMorphism.associator bZ aZ εX) ≪≫
              ((totalPullbackTwoMorphismComparison.{w} ea ≪≫
                  totalPullbackCompositionComparison.{w} bZ
                    (RingedToposMorphism.comp εY aE)) ≪≫
                (Functor.isoWhiskerLeft L(bZ)
                    (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                  (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackCompositionComparison.{w} bZ εY).symm
                      L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                      (Functor.isoWhiskerRight
                          (totalPullbackCompositionComparison.{w} εZ bE)
                          L(aE) ≪≫
                        Functor.associator L(εZ) L(bE) L(aE))))))) := by
  intro cmp_a cmp_b
  have hLz := totalPullbackCompositionComparison_left_naturality.{w} εX z ez hez
  have hRa := totalPullbackCompositionComparison_right_naturality.{w} bZ sq_a ea hea
  have hAssoc1 :
      totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator bZ aZ εX) ≪≫
        totalPullbackCompositionComparison.{w} bZ (RingedToposMorphism.comp aZ εX) ≪≫
        Functor.isoWhiskerLeft L(bZ) (totalPullbackCompositionComparison.{w} aZ εX) =
      totalPullbackCompositionComparison.{w} (RingedToposMorphism.comp bZ aZ) εX ≪≫
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
        Functor.associator L(bZ) L(aZ) L(εX) := by
    rw [totalPullbackTwoMorphismComparison_eq_coherence (RingedToposMorphism.associator bZ aZ εX)]
    exact (ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec.choose_spec.choose_spec.2.2.2.1
      bZ aZ εX
  calc
    totalPullbackCompositionComparison.{w} abZ εX ≪≫
      (Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{w} z ≪≫
            totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
        Functor.associator L(bZ) L(aZ) L(εX) ≪≫
        Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
        (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
        Functor.isoWhiskerRight cmp_b L(aE) ≪≫
        Functor.associator L(εZ) L(bE) L(aE))
      = (totalPullbackCompositionComparison.{w} abZ εX ≪≫
            Functor.isoWhiskerRight
              (totalPullbackTwoMorphismComparison.{w} z) L(εX)) ≪≫
          (Functor.isoWhiskerRight
              (totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
            Functor.associator L(bZ) L(aZ) L(εX) ≪≫
            Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
            (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
            Functor.isoWhiskerRight cmp_b L(aE) ≪≫
            Functor.associator L(εZ) L(bE) L(aE)) := by
        rw [Functor.isoWhiskerRight_trans]
        simp only [Iso.trans_assoc]
    _ = (totalPullbackTwoMorphismComparison.{w} ez ≪≫
            totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.comp bZ aZ) εX) ≪≫
          (Functor.isoWhiskerRight
              (totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
            Functor.associator L(bZ) L(aZ) L(εX) ≪≫
            Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
            (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
            Functor.isoWhiskerRight cmp_b L(aE) ≪≫
            Functor.associator L(εZ) L(bE) L(aE)) := by
        erw [← hLz]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          ((totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.comp bZ aZ) εX ≪≫
            (Functor.isoWhiskerRight
                (totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
              Functor.associator L(bZ) L(aZ) L(εX))) ≪≫
            ((Functor.isoWhiskerLeft L(bZ)
                ((totalPullbackCompositionComparison.{w} aZ εX).symm) ≪≫
              Functor.isoWhiskerLeft L(bZ)
                (totalPullbackTwoMorphismComparison.{w} sq_a)) ≪≫
              (Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        simp only [cmp_a, cmp_b, Functor.isoWhiskerLeft_trans,
          Functor.isoWhiskerRight_trans, Iso.trans_assoc]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          ((totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackCompositionComparison.{w} bZ
                (RingedToposMorphism.comp aZ εX) ≪≫
              Functor.isoWhiskerLeft L(bZ)
                (totalPullbackCompositionComparison.{w} aZ εX))) ≪≫
            ((Functor.isoWhiskerLeft L(bZ)
                ((totalPullbackCompositionComparison.{w} aZ εX).symm) ≪≫
              Functor.isoWhiskerLeft L(bZ)
                (totalPullbackTwoMorphismComparison.{w} sq_a)) ≪≫
              (Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        rw [← hAssoc1]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackCompositionComparison.{w} bZ
                (RingedToposMorphism.comp aZ εX) ≪≫
              (Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackTwoMorphismComparison.{w} sq_a) ≪≫
                (Functor.isoWhiskerLeft L(bZ)
                    (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                  (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackCompositionComparison.{w} bZ εY).symm
                      L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                      (Functor.isoWhiskerRight
                          (totalPullbackCompositionComparison.{w} εZ bE)
                          L(aE) ≪≫
                        Functor.associator L(εZ) L(bE) L(aE)))))))) := by
        simp only [Iso.trans_assoc]
        rw [← Functor.isoWhiskerLeft_symm L(bZ)
          (totalPullbackCompositionComparison.{w} aZ εX)]
        simp only [Iso.self_symm_id_assoc]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            ((totalPullbackCompositionComparison.{w} bZ
                (RingedToposMorphism.comp aZ εX) ≪≫
              Functor.isoWhiskerLeft L(bZ)
                (totalPullbackTwoMorphismComparison.{w} sq_a)) ≪≫
              (Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        simp only [Iso.trans_assoc]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            ((totalPullbackTwoMorphismComparison.{w} ea ≪≫
                totalPullbackCompositionComparison.{w} bZ
                  (RingedToposMorphism.comp εY aE)) ≪≫
              (Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        erw [← hRa]


/-- First part of the second half of the right-hand side reduction. -/
theorem ringedToposTotalPullback_hexagon_right_finish_a
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃]
    [Category.{w} D₁] [Category.{w} D₂] [Category.{w} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₂ AddCommGrpCat.{w}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₃ AddCommGrpCat.{w}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {S₁ : Sheaf K₁ CommRingCat.{w}} {S₂ : Sheaf K₂ CommRingCat.{w}} {S₃ : Sheaf K₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₃))]
    (bZ : RingedToposMorphism R₁ R₂) (aZ : RingedToposMorphism R₂ R₃)
    (abZ : RingedToposMorphism R₁ R₃)
    (bE : RingedToposMorphism S₁ S₂) (aE : RingedToposMorphism S₂ S₃)
    (abE : RingedToposMorphism S₁ S₃)
    (εZ : RingedToposMorphism R₁ S₁) (εY : RingedToposMorphism R₂ S₂)
    (εX : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso abZ (RingedToposMorphism.comp bZ aZ))
    (etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE))
    (sq_a : RingedToposMorphism.Iso (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE))
    (sq_b : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE))
    (sq_ab : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp εZ abE))
    (ez : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp (RingedToposMorphism.comp bZ aZ) εX))
    (hez : ez.toGeometricIso.alpha =
      Functor.isoWhiskerRight z.toGeometricIso.alpha εX.geometric.L)
    (ea : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ (RingedToposMorphism.comp aZ εX))
      (RingedToposMorphism.comp bZ (RingedToposMorphism.comp εY aE)))
    (hea : ea.toGeometricIso.alpha =
      Functor.isoWhiskerLeft bZ.geometric.L sq_a.toGeometricIso.alpha)
    (eb : RingedToposMorphism.Iso (RingedToposMorphism.comp (RingedToposMorphism.comp bZ εY) aE)
      (RingedToposMorphism.comp (RingedToposMorphism.comp εZ bE) aE))
    (heb : eb.toGeometricIso.alpha =
      Functor.isoWhiskerRight sq_b.toGeometricIso.alpha aE.geometric.L)
    (eE : RingedToposMorphism.Iso (RingedToposMorphism.comp εZ abE)
      (RingedToposMorphism.comp εZ (RingedToposMorphism.comp bE aE)))
    (heE : eE.toGeometricIso.alpha =
      Functor.isoWhiskerLeft εZ.geometric.L etIso.toGeometricIso.alpha)
    (hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))))   :
    totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            ((totalPullbackTwoMorphismComparison.{w} ea ≪≫
                totalPullbackCompositionComparison.{w} bZ
                  (RingedToposMorphism.comp εY aE)) ≪≫
              (Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) =
      totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              ((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                ((totalPullbackCompositionComparison.{w}
                    (RingedToposMorphism.comp bZ εY) aE ≪≫
                  Functor.isoWhiskerRight
                    (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE)) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackCompositionComparison.{w} εZ bE)
                      L(aE) ≪≫
                    Functor.associator L(εZ) L(bE) L(aE)))))) := by
  have hA2c := ringedToposTotalPullback_hexagon_assoc2
    bZ aZ abZ bE aE abE εZ εY εX z etIso sq_a sq_b sq_ab ez hez ea hea eb heb eE heE hhex
  calc
    totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            ((totalPullbackTwoMorphismComparison.{w} ea ≪≫
                totalPullbackCompositionComparison.{w} bZ
                  (RingedToposMorphism.comp εY aE)) ≪≫
              (Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackCompositionComparison.{w} εY aE) ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE)))))))
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              (((totalPullbackCompositionComparison.{w} bZ
                  (RingedToposMorphism.comp εY aE) ≪≫
                Functor.isoWhiskerLeft L(bZ)
                  (totalPullbackCompositionComparison.{w} εY aE)) ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm) ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        simp only [Iso.trans_assoc]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              (((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                (totalPullbackCompositionComparison.{w}
                    (RingedToposMorphism.comp bZ εY) aE ≪≫
                  Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY) L(aE))) ≪≫
                (Functor.isoWhiskerRight
                    (totalPullbackCompositionComparison.{w} bZ εY).symm
                    L(aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        rw [hA2c]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              ((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                (totalPullbackCompositionComparison.{w}
                    (RingedToposMorphism.comp bZ εY) aE ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        simp only [Iso.trans_assoc]
        rw [← Functor.isoWhiskerRight_symm
          (totalPullbackCompositionComparison.{w} bZ εY) L(aE)]
        simp only [Iso.self_symm_id_assoc]
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              ((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                ((totalPullbackCompositionComparison.{w}
                    (RingedToposMorphism.comp bZ εY) aE ≪≫
                  Functor.isoWhiskerRight
                    (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE)) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackCompositionComparison.{w} εZ bE)
                      L(aE) ≪≫
                    Functor.associator L(εZ) L(bE) L(aE)))))) := by
        simp only [Iso.trans_assoc]


/-- Second part of the second half of the right-hand side reduction. -/
theorem ringedToposTotalPullback_hexagon_right_finish_b
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃]
    [Category.{w} D₁] [Category.{w} D₂] [Category.{w} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₂ AddCommGrpCat.{w}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₃ AddCommGrpCat.{w}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {S₁ : Sheaf K₁ CommRingCat.{w}} {S₂ : Sheaf K₂ CommRingCat.{w}} {S₃ : Sheaf K₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₃))]
    (bZ : RingedToposMorphism R₁ R₂) (aZ : RingedToposMorphism R₂ R₃)
    (abZ : RingedToposMorphism R₁ R₃)
    (bE : RingedToposMorphism S₁ S₂) (aE : RingedToposMorphism S₂ S₃)
    (abE : RingedToposMorphism S₁ S₃)
    (εZ : RingedToposMorphism R₁ S₁) (εY : RingedToposMorphism R₂ S₂)
    (εX : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso abZ (RingedToposMorphism.comp bZ aZ))
    (etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE))
    (sq_a : RingedToposMorphism.Iso (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE))
    (sq_b : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE))
    (sq_ab : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp εZ abE))
    (ez : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp (RingedToposMorphism.comp bZ aZ) εX))
    (hez : ez.toGeometricIso.alpha =
      Functor.isoWhiskerRight z.toGeometricIso.alpha εX.geometric.L)
    (ea : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ (RingedToposMorphism.comp aZ εX))
      (RingedToposMorphism.comp bZ (RingedToposMorphism.comp εY aE)))
    (hea : ea.toGeometricIso.alpha =
      Functor.isoWhiskerLeft bZ.geometric.L sq_a.toGeometricIso.alpha)
    (eb : RingedToposMorphism.Iso (RingedToposMorphism.comp (RingedToposMorphism.comp bZ εY) aE)
      (RingedToposMorphism.comp (RingedToposMorphism.comp εZ bE) aE))
    (heb : eb.toGeometricIso.alpha =
      Functor.isoWhiskerRight sq_b.toGeometricIso.alpha aE.geometric.L)
    (eE : RingedToposMorphism.Iso (RingedToposMorphism.comp εZ abE)
      (RingedToposMorphism.comp εZ (RingedToposMorphism.comp bE aE)))
    (heE : eE.toGeometricIso.alpha =
      Functor.isoWhiskerLeft εZ.geometric.L etIso.toGeometricIso.alpha)
    (hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))))   :
    let Mid : _ ≅ _ :=
      totalPullbackTwoMorphismComparison.{w} ez ≪≫
        totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ aZ εX) ≪≫
        totalPullbackTwoMorphismComparison.{w} ea ≪≫
        (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
        totalPullbackTwoMorphismComparison.{w} eb ≪≫
        totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator εZ bE aE) ≪≫
        totalPullbackCompositionComparison.{w} εZ
          (RingedToposMorphism.comp bE aE) ≪≫
        Functor.isoWhiskerLeft L(εZ)
          (totalPullbackCompositionComparison.{w} bE aE)
    totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              ((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                ((totalPullbackCompositionComparison.{w}
                    (RingedToposMorphism.comp bZ εY) aE ≪≫
                  Functor.isoWhiskerRight
                    (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE)) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackCompositionComparison.{w} εZ bE)
                      L(aE) ≪≫
                    Functor.associator L(εZ) L(bE) L(aE)))))) = Mid := by
  intro Mid
  have hLb := totalPullbackCompositionComparison_left_naturality.{w} aE sq_b eb heb
  have hLb' :
      totalPullbackCompositionComparison.{w} (RingedToposMorphism.comp bZ εY) aE ≪≫
        Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE) =
      totalPullbackTwoMorphismComparison.{w} eb ≪≫
        totalPullbackCompositionComparison.{w}
          (RingedToposMorphism.comp εZ bE) aE :=
    hLb.symm
  have hAssoc3 :
      totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator εZ bE aE) ≪≫
        totalPullbackCompositionComparison.{w} εZ (RingedToposMorphism.comp bE aE) ≪≫
        Functor.isoWhiskerLeft L(εZ) (totalPullbackCompositionComparison.{w} bE aE) =
      totalPullbackCompositionComparison.{w} (RingedToposMorphism.comp εZ bE) aE ≪≫
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} εZ bE) L(aE) ≪≫
        Functor.associator L(εZ) L(bE) L(aE) := by
    rw [totalPullbackTwoMorphismComparison_eq_coherence (RingedToposMorphism.associator εZ bE aE)]
    exact (ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec.choose_spec.choose_spec.2.2.2.1
      εZ bE aE
  calc
    totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              ((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                ((totalPullbackCompositionComparison.{w}
                    (RingedToposMorphism.comp bZ εY) aE ≪≫
                  Functor.isoWhiskerRight
                    (totalPullbackTwoMorphismComparison.{w} sq_b) L(aE)) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackCompositionComparison.{w} εZ bE)
                      L(aE) ≪≫
                    Functor.associator L(εZ) L(bE) L(aE))))))
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              ((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                ((totalPullbackTwoMorphismComparison.{w} eb ≪≫
                    totalPullbackCompositionComparison.{w}
                      (RingedToposMorphism.comp εZ bE) aE) ≪≫
                  (Functor.isoWhiskerRight
                      (totalPullbackCompositionComparison.{w} εZ bE)
                      L(aE) ≪≫
                    Functor.associator L(εZ) L(bE) L(aE)))))) := by
        rw [hLb']
    _ = totalPullbackTwoMorphismComparison.{w} ez ≪≫
          (totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.associator bZ aZ εX) ≪≫
            (totalPullbackTwoMorphismComparison.{w} ea ≪≫
              ((totalPullbackTwoMorphismComparison.{w}
                  (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
                (totalPullbackTwoMorphismComparison.{w} eb ≪≫
                  (totalPullbackCompositionComparison.{w}
                      (RingedToposMorphism.comp εZ bE) aE ≪≫
                    (Functor.isoWhiskerRight
                        (totalPullbackCompositionComparison.{w} εZ bE)
                        L(aE) ≪≫
                      Functor.associator L(εZ) L(bE) L(aE))))))) := by
        simp only [Iso.trans_assoc]
    _ = Mid := by
        rw [← hAssoc3]


/-- Right half of the hexagon coherence identity. -/
theorem ringedToposTotalPullback_hexagon_right
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃]
    [Category.{w} D₁] [Category.{w} D₂] [Category.{w} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₂ AddCommGrpCat.{w}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₃ AddCommGrpCat.{w}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {S₁ : Sheaf K₁ CommRingCat.{w}} {S₂ : Sheaf K₂ CommRingCat.{w}} {S₃ : Sheaf K₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₃))]
    (bZ : RingedToposMorphism R₁ R₂) (aZ : RingedToposMorphism R₂ R₃)
    (abZ : RingedToposMorphism R₁ R₃)
    (bE : RingedToposMorphism S₁ S₂) (aE : RingedToposMorphism S₂ S₃)
    (abE : RingedToposMorphism S₁ S₃)
    (εZ : RingedToposMorphism R₁ S₁) (εY : RingedToposMorphism R₂ S₂)
    (εX : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso abZ (RingedToposMorphism.comp bZ aZ))
    (etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE))
    (sq_a : RingedToposMorphism.Iso (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE))
    (sq_b : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE))
    (sq_ab : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp εZ abE))
    (ez : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp (RingedToposMorphism.comp bZ aZ) εX))
    (hez : ez.toGeometricIso.alpha =
      Functor.isoWhiskerRight z.toGeometricIso.alpha εX.geometric.L)
    (ea : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ (RingedToposMorphism.comp aZ εX))
      (RingedToposMorphism.comp bZ (RingedToposMorphism.comp εY aE)))
    (hea : ea.toGeometricIso.alpha =
      Functor.isoWhiskerLeft bZ.geometric.L sq_a.toGeometricIso.alpha)
    (eb : RingedToposMorphism.Iso (RingedToposMorphism.comp (RingedToposMorphism.comp bZ εY) aE)
      (RingedToposMorphism.comp (RingedToposMorphism.comp εZ bE) aE))
    (heb : eb.toGeometricIso.alpha =
      Functor.isoWhiskerRight sq_b.toGeometricIso.alpha aE.geometric.L)
    (eE : RingedToposMorphism.Iso (RingedToposMorphism.comp εZ abE)
      (RingedToposMorphism.comp εZ (RingedToposMorphism.comp bE aE)))
    (heE : eE.toGeometricIso.alpha =
      Functor.isoWhiskerLeft εZ.geometric.L etIso.toGeometricIso.alpha)
    (hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))))  :
    let cmp_a := (totalPullbackCompositionComparison.{w} aZ εX).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_a ≪≫
      totalPullbackCompositionComparison.{w} εY aE
    let cmp_b := (totalPullbackCompositionComparison.{w} bZ εY).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_b ≪≫
      totalPullbackCompositionComparison.{w} εZ bE
    let Mid : _ ≅ _ :=
      totalPullbackTwoMorphismComparison.{w} ez ≪≫
        totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ aZ εX) ≪≫
        totalPullbackTwoMorphismComparison.{w} ea ≪≫
        (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator bZ εY aE)).symm ≪≫
        totalPullbackTwoMorphismComparison.{w} eb ≪≫
        totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator εZ bE aE) ≪≫
        totalPullbackCompositionComparison.{w} εZ
          (RingedToposMorphism.comp bE aE) ≪≫
        Functor.isoWhiskerLeft L(εZ)
          (totalPullbackCompositionComparison.{w} bE aE)
    (Functor.isoWhiskerRight
        (totalPullbackTwoMorphismComparison.{w} z ≪≫
          totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
      Functor.associator L(bZ) L(aZ) L(εX) ≪≫
      Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
      (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
      Functor.isoWhiskerRight cmp_b L(aE) ≪≫
      Functor.associator L(εZ) L(bE) L(aE)) =
      (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫ Mid := by
  intro cmp_a cmp_b Mid
  have h1 := ringedToposTotalPullback_hexagon_right_start
    bZ aZ abZ bE aE abE εZ εY εX z etIso sq_a sq_b sq_ab ez hez ea hea eb heb eE heE hhex
  have h2 := ringedToposTotalPullback_hexagon_right_finish_a
    bZ aZ abZ bE aE abE εZ εY εX z etIso sq_a sq_b sq_ab ez hez ea hea eb heb eE heE hhex
  have h3 := ringedToposTotalPullback_hexagon_right_finish_b
    bZ aZ abZ bE aE abE εZ εY εX z etIso sq_a sq_b sq_ab ez hez ea hea eb heb eE heE hhex
  have hR := h1.trans (h2.trans h3)
  have hFR :
      Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{w} z ≪≫
            totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
        Functor.associator L(bZ) L(aZ) L(εX) ≪≫
        Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
        (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
        Functor.isoWhiskerRight cmp_b L(aE) ≪≫
        Functor.associator L(εZ) L(bE) L(aE) =
      (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫ Mid := by
    calc
      Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{w} z ≪≫
            totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
        Functor.associator L(bZ) L(aZ) L(εX) ≪≫
        Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
        (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
        Functor.isoWhiskerRight cmp_b L(aE) ≪≫
        Functor.associator L(εZ) L(bE) L(aE)
        = ((totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫
              totalPullbackCompositionComparison.{w} abZ εX) ≪≫
            (Functor.isoWhiskerRight
                (totalPullbackTwoMorphismComparison.{w} z ≪≫
                  totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
              Functor.associator L(bZ) L(aZ) L(εX) ≪≫
              Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
              (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
              Functor.isoWhiskerRight cmp_b L(aE) ≪≫
              Functor.associator L(εZ) L(bE) L(aE)) := by
          rw [Iso.symm_self_id, Iso.refl_trans]
      _ = (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫
            (totalPullbackCompositionComparison.{w} abZ εX ≪≫
              (Functor.isoWhiskerRight
                  (totalPullbackTwoMorphismComparison.{w} z ≪≫
                    totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
                Functor.associator L(bZ) L(aZ) L(εX) ≪≫
                Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
                (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
                Functor.isoWhiskerRight cmp_b L(aE) ≪≫
                Functor.associator L(εZ) L(bE) L(aE))) := by
          simp only [Iso.trans_assoc]
      _ = (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫ Mid := by
          rw [hR]
  exact hFR

/-- Hexagon coherence for total left derived pullback comparisons across two composable
squares of ringed topoi: given two triangles `z : abZ ≅ bZ.comp aZ` and
`etIso : abE ≅ bE.comp aE`, three commuting squares `sq_a`, `sq_b`, `sq_ab`, and
whiskered 2-cells `ez`, `ea`, `eb`, `eE` satisfying the ringed-topos hexagon identity,
the induced derived pullback comparison isomorphisms satisfy the corresponding
composition coherence identity. -/
theorem ringedToposTotalPullback_hexagon
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃]
    [Category.{w} D₁] [Category.{w} D₂] [Category.{w} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₂ AddCommGrpCat.{w}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K₃ AddCommGrpCat.{w}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {S₁ : Sheaf K₁ CommRingCat.{w}} {S₂ : Sheaf K₂ CommRingCat.{w}} {S₃ : Sheaf K₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₃))]
    (bZ : RingedToposMorphism R₁ R₂) (aZ : RingedToposMorphism R₂ R₃)
    (abZ : RingedToposMorphism R₁ R₃)
    (bE : RingedToposMorphism S₁ S₂) (aE : RingedToposMorphism S₂ S₃)
    (abE : RingedToposMorphism S₁ S₃)
    (εZ : RingedToposMorphism R₁ S₁) (εY : RingedToposMorphism R₂ S₂)
    (εX : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso abZ (RingedToposMorphism.comp bZ aZ))
    (etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE))
    (sq_a : RingedToposMorphism.Iso (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE))
    (sq_b : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE))
    (sq_ab : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp εZ abE))
    (ez : RingedToposMorphism.Iso (RingedToposMorphism.comp abZ εX)
      (RingedToposMorphism.comp (RingedToposMorphism.comp bZ aZ) εX))
    (hez : ez.toGeometricIso.alpha =
      Functor.isoWhiskerRight z.toGeometricIso.alpha εX.geometric.L)
    (ea : RingedToposMorphism.Iso (RingedToposMorphism.comp bZ (RingedToposMorphism.comp aZ εX))
      (RingedToposMorphism.comp bZ (RingedToposMorphism.comp εY aE)))
    (hea : ea.toGeometricIso.alpha =
      Functor.isoWhiskerLeft bZ.geometric.L sq_a.toGeometricIso.alpha)
    (eb : RingedToposMorphism.Iso (RingedToposMorphism.comp (RingedToposMorphism.comp bZ εY) aE)
      (RingedToposMorphism.comp (RingedToposMorphism.comp εZ bE) aE))
    (heb : eb.toGeometricIso.alpha =
      Functor.isoWhiskerRight sq_b.toGeometricIso.alpha aE.geometric.L)
    (eE : RingedToposMorphism.Iso (RingedToposMorphism.comp εZ abE)
      (RingedToposMorphism.comp εZ (RingedToposMorphism.comp bE aE)))
    (heE : eE.toGeometricIso.alpha =
      Functor.isoWhiskerLeft εZ.geometric.L etIso.toGeometricIso.alpha)
    (hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))))  :
    let cmp_ab := (totalPullbackCompositionComparison.{w} abZ εX).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_ab ≪≫
      totalPullbackCompositionComparison.{w} εZ abE
    let cmp_a := (totalPullbackCompositionComparison.{w} aZ εX).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_a ≪≫
      totalPullbackCompositionComparison.{w} εY aE
    let cmp_b := (totalPullbackCompositionComparison.{w} bZ εY).symm ≪≫
      totalPullbackTwoMorphismComparison.{w} sq_b ≪≫
      totalPullbackCompositionComparison.{w} εZ bE
    (cmp_ab ≪≫
        Functor.isoWhiskerLeft L(εZ)
          (totalPullbackTwoMorphismComparison.{w} etIso ≪≫
            totalPullbackCompositionComparison.{w} bE aE) :
        L(abZ) ⋙ L(εX) ≅ L(εZ) ⋙ L(bE) ⋙ L(aE)) =
      (Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{w} z ≪≫
            totalPullbackCompositionComparison.{w} bZ aZ) L(εX) ≪≫
        Functor.associator L(bZ) L(aZ) L(εX) ≪≫
        Functor.isoWhiskerLeft L(bZ) cmp_a ≪≫
        (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
        Functor.isoWhiskerRight cmp_b L(aE) ≪≫
        Functor.associator L(εZ) L(bE) L(aE) :
        L(abZ) ⋙ L(εX) ≅ L(εZ) ⋙ L(bE) ⋙ L(aE)) := by
  intro cmp_ab cmp_a cmp_b
  have h1 := ringedToposTotalPullback_hexagon_left
    bZ aZ abZ bE aE abE εZ εY εX z etIso sq_a sq_b sq_ab ez hez ea hea eb heb eE heE hhex
  have h3 := ringedToposTotalPullback_hexagon_right
    bZ aZ abZ bE aE abE εZ εY εX z etIso sq_a sq_b sq_ab ez hez ea hea eb heb eE heE hhex
  exact h1.trans h3.symm


end CategoryTheory.Sheaf











