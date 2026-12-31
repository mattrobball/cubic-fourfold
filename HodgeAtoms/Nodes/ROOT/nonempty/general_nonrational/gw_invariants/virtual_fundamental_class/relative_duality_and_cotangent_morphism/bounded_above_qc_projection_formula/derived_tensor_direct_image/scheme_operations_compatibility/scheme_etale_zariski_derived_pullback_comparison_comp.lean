module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_topos_total_pullback_hexagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_iso_subsingleton_thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local instance
    {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₁ AddCommGrpCat.{u + 1}]
    [J₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    (m : RingedToposMorphism R₁ R₂) :
    (modulePullback R₁ R₂ m).Additive :=
  (modulePullback_preserves_kflat_and_quasi_iso R₁ R₂ m).choose

local instance
    {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₁ AddCommGrpCat.{u + 1}]
    [J₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    (m : RingedToposMorphism R₁ R₂) :
    Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₂ m).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (modulePullback_preserves_kflat_and_quasi_iso R₁ R₂ m).choose_spec.2

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- Composition coherence for the Zariski-to-étale derived pullback comparison:
for composable scheme morphisms `a : X ⟶ Y` and `b : Y ⟶ Z` and any invertible
ring-compatible 2-cell `z` identifying the lifted Zariski ringed-topos morphism of
`a ≫ b` with the composite of the lifts, the Zariski-to-étale comparison for `a ≫ b`
followed by the étale triangle comparison equals the composite of the lifted Zariski
2-cell and composition comparisons with the Zariski-to-étale comparisons for `a` and `b`. -/
theorem schemeEtaleZariskiDerivedPullbackComparison_comp {X Y Z : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ Z)
    (z : RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))
      (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a))) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY : IsDeligneMumford (schemeStack Y) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let hZ : IsDeligneMumford (schemeStack Z) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)
    let bZ := zariskiLiftedRingedToposMorphism.{u, u + 1} b
    let aZ := zariskiLiftedRingedToposMorphism.{u, u + 1} a
    let abZ := zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b)
    let bE := inducedEtaleRingedToposMorphism (schemeStackMap b) hZ hY
    let aE := inducedEtaleRingedToposMorphism (schemeStackMap a) hY hX
    let εX := etaleZariskiRingedToposMorphism X
    let εY := etaleZariskiRingedToposMorphism Y
    let εZ := etaleZariskiRingedToposMorphism Z
    letI : (modulePullback _ _ bZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose
    letI : (modulePullback _ _ aZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose
    letI : (modulePullback _ _ abZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose
    letI : (modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ bZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ aZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ abZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose_spec.2
    let cell_ab : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
        ((schemeStackMap a).vcomp (schemeStackMap b)) (schemeStackMap (a ≫ b)) :=
      eqToIso (schemeStackMap_comp_eq a b).symm
    (schemeEtaleZariskiDerivedPullbackComparison (a ≫ b) ≪≫
        Functor.isoWhiskerLeft L(εZ)
          (dmEtaleDerivedTriangleComparison (schemeStackMap b) (schemeStackMap a)
            (schemeStackMap (a ≫ b)) cell_ab hY hZ hX).symm :
        L(abZ) ⋙ L(εX) ≅ L(εZ) ⋙ L(bE) ⋙ L(aE)) =
      (Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{u + 1} z ≪≫
            totalPullbackCompositionComparison.{u + 1} bZ aZ) L(εX) ≪≫
        Functor.associator L(bZ) L(aZ) L(εX) ≪≫
        Functor.isoWhiskerLeft L(bZ) (schemeEtaleZariskiDerivedPullbackComparison a) ≪≫
        (Functor.associator L(bZ) L(εY) L(aE)).symm ≪≫
        Functor.isoWhiskerRight (schemeEtaleZariskiDerivedPullbackComparison b) L(aE) ≪≫
        Functor.associator L(εZ) L(bE) L(aE) :
        L(abZ) ⋙ L(εX) ≅ L(εZ) ⋙ L(bE) ⋙ L(aE)) := by
  intro hX hY hZ bZ aZ abZ bE aE εX εY εZ
  let abE := inducedEtaleRingedToposMorphism (schemeStackMap (a ≫ b)) hZ hX
  let abCompE := inducedEtaleRingedToposMorphism
    ((schemeStackMap a).vcomp (schemeStackMap b)) hZ hX
  intro cell_ab
  let sq_a := (schemeEtaleZariskiRingedSquare a).choose
  let sq_b := (schemeEtaleZariskiRingedSquare b).choose
  let sq_ab := (schemeEtaleZariskiRingedSquare (a ≫ b)).choose
  let etTwo : RingedToposMorphism.Iso abE abCompE :=
    etaleRingedToposTwoCellIso hZ hX cell_ab.symm
  let etComp : RingedToposMorphism.Iso abCompE (RingedToposMorphism.comp bE aE) :=
    etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap a) hZ hY hX
  let etIso : RingedToposMorphism.Iso abE (RingedToposMorphism.comp bE aE) :=
    etTwo.trans etComp
  -- Identify `(dmEtaleDerivedTriangleComparison ... cell_ab ...).symm` via `etIso`.
  have hTriSymm :
      (dmEtaleDerivedTriangleComparison (schemeStackMap b) (schemeStackMap a)
          (schemeStackMap (a ≫ b)) cell_ab hY hZ hX).symm =
        totalPullbackTwoMorphismComparison.{u + 1} etIso ≪≫
          totalPullbackCompositionComparison.{u + 1} bE aE := by
    obtain ⟨-, -, hVert, -, -, -, -, hCompEq⟩ :=
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    have hTRefl : dmEtaleDerivedTwoMorphism hZ hX
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
          ((schemeStackMap a).vcomp (schemeStackMap b))) = Iso.refl _ := by
      let e0 := dmEtaleDerivedTwoMorphism hZ hX
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
          ((schemeStackMap a).vcomp (schemeStackMap b)))
      have hh := hVert hZ hX
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
          ((schemeStackMap a).vcomp (schemeStackMap b)))
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
          ((schemeStackMap a).vcomp (schemeStackMap b)))
      simp only [Iso.trans_refl] at hh
      calc e0 = Iso.refl _ ≪≫ e0 := (Iso.refl_trans e0).symm
        _ = (e0.symm ≪≫ e0) ≪≫ e0 := by rw [e0.symm_self_id]
        _ = e0.symm ≪≫ (e0 ≪≫ e0) := by rw [Iso.trans_assoc]
        _ = e0.symm ≪≫ e0 := (congrArg (fun x => e0.symm ≪≫ x) hh).symm
        _ = Iso.refl _ := e0.symm_self_id
    have hSymm : (dmEtaleDerivedTwoMorphism hZ hX cell_ab).symm =
        dmEtaleDerivedTwoMorphism hZ hX cell_ab.symm := by
      have h := hVert hZ hX cell_ab cell_ab.symm
      rw [Iso.self_symm_id, hTRefl] at h
      apply Iso.ext
      have hhom : (dmEtaleDerivedTwoMorphism hZ hX cell_ab).hom ≫
          (dmEtaleDerivedTwoMorphism hZ hX cell_ab.symm).hom = 𝟙 _ := by
        simpa using congrArg Iso.hom h.symm
      exact (((Iso.eq_inv_comp _).mpr hhom).trans (Category.comp_id _)).symm
    rw [dmEtaleDerivedTriangleComparison_eq, Iso.trans_symm, Iso.symm_symm_eq, hSymm,
      hCompEq hZ hY hX (schemeStackMap b) (schemeStackMap a),
      dmEtaleDerivedTwoMorphism_eq, dmDerivedPullbackCompIso_eq,
      totalPullbackTwoMorphismComparison_trans.{u + 1} etTwo etComp, Iso.trans_assoc]
  -- Construct the four whiskered ringed-topos 2-cells.
  obtain ⟨ez, hez, _⟩ :=
    (Sheaf.modulePullback_coherence.2.2.2.2 abZ (RingedToposMorphism.comp bZ aZ) εX εX).1 z
  obtain ⟨ea, hea, _⟩ :=
    (Sheaf.modulePullback_coherence.2.2.2.2 bZ bZ (RingedToposMorphism.comp aZ εX)
      (RingedToposMorphism.comp εY aE)).2 sq_a
  obtain ⟨eb, heb, _⟩ :=
    (Sheaf.modulePullback_coherence.2.2.2.2 (RingedToposMorphism.comp bZ εY)
      (RingedToposMorphism.comp εZ bE) aE aE).1 sq_b
  obtain ⟨eE, heE, _⟩ :=
    (Sheaf.modulePullback_coherence.2.2.2.2 εZ εZ abE (RingedToposMorphism.comp bE aE)).2 etIso
  -- Ringed-topos hexagon: automatic by thinness of the Zariski open site of `Z`.
  have hhex :
      sq_ab.trans eE =
        ez.trans ((RingedToposMorphism.associator bZ aZ εX).trans
          (ea.trans ((ringedToposIsoSymm (RingedToposMorphism.associator bZ εY aE)).trans
            (eb.trans (RingedToposMorphism.associator εZ bE aE))))) := by
    have : Quiver.IsThin (AsSmall.{u + 1} Z.Opens) := fun U V =>
      ⟨fun x y => ULift.ext (Subsingleton.elim _ _)⟩
    exact RingedToposMorphism.Iso.ext
      ((GeometricMorphism.iso_subsingleton_of_isThin _ _).elim _ _)
  rw [hTriSymm]
  exact ringedToposTotalPullback_hexagon.{u + 1}
    bZ aZ abZ bE aE abE εZ εY εX z etIso sq_a sq_b sq_ab ez hez ea hea eb heb eE heE hhex

end HodgeAtoms.SchemeEtaleZariski
