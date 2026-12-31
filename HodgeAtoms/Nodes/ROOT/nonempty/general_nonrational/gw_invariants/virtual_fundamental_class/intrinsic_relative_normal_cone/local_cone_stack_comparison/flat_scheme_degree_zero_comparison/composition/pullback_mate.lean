module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Degree-zero homology of the total derived pullback along an exact module pullback. -/
noncomputable def leftPullbackHomologyIso
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R₁ : Sheaf J1 CommRingCat.{u + 1}) (R₂ : Sheaf J2 CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R₁ R₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    [PreservesFiniteLimits (Sheaf.modulePullback R₁ R₂ φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R₁ R₂ φ)]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₁))) :
    (H₀).obj ((Sheaf.ringedToposTotalLeftPullback R₁ R₂ φ).obj K) ≅
      (Sheaf.modulePullback R₁ R₂ φ).obj ((H₀).obj K) :=
  ((H₀).mapIso ((Sheaf.ringedToposTotalLeftPullback R₁ R₂ φ).mapIso
      ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf R₁))).objObjPreimageIso K))).symm ≪≫
    ((Sheaf.ringedToposTotalLeftPullback_structures R₁ R₂ φ).2.2.choose_spec
      ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf R₁))).objPreimage K) 0).choose ≪≫
    (Sheaf.modulePullback R₁ R₂ φ).mapIso (((DerivedCategory.homologyFunctorFactors
      (SheafOfModules.{u + 1} (ringCatSheaf R₁)) 0).app
        ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf R₁))).objPreimage K)).symm ≪≫
      (H₀).mapIso ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf R₁))).objObjPreimageIso K))

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The degree-zero mate of a map out of the total derived pullback. -/
noncomputable def leftPullbackMate
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R₁ : Sheaf J1 CommRingCat.{u + 1}) (R₂ : Sheaf J2 CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R₁ R₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    [PreservesFiniteLimits (Sheaf.modulePullback R₁ R₂ φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R₁ R₂ φ)]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₁)))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₂)))
    (μ : (Sheaf.ringedToposTotalLeftPullback R₁ R₂ φ).obj K ⟶ L) :
    (H₀).obj K ⟶ (Sheaf.moduleDirectImage φ).obj ((H₀).obj L) :=
  (Sheaf.modulePullbackDirectImageAdjunction _ _ φ).homEquiv _ _
    ((leftPullbackHomologyIso R₁ R₂ φ K).inv ≫ (H₀).map μ)

/-- The composite of two maps into direct images, as a map into the direct image along a morphism
of ringed topoi isomorphic to the composite. -/
noncomputable def mateComposite
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R1 : Sheaf J1 CommRingCat.{u + 1}}
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R2 : Sheaf J2 CommRingCat.{u + 1}}
    {C3 : Type (u + 1)} [Category.{u + 1} C3] {J3 : GrothendieckTopology C3}
    [J3.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J3 AddCommGrpCat.{u + 1}] [J3.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R3 : Sheaf J3 CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R1 R2) (ψ : Sheaf.RingedToposMorphism R2 R3)
    (χ : Sheaf.RingedToposMorphism R1 R3)
    (t : Sheaf.RingedToposMorphism.Iso χ (Sheaf.RingedToposMorphism.comp φ ψ))
    {P : SheafOfModules.{u + 1} (ringCatSheaf R1)}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf R2)}
    {N : SheafOfModules.{u + 1} (ringCatSheaf R3)}
    (mf : P ⟶ (Sheaf.moduleDirectImage φ).obj Q) (mg : Q ⟶ (Sheaf.moduleDirectImage ψ).obj N) :
    P ⟶ (Sheaf.moduleDirectImage χ).obj N :=
  mf ≫ (Sheaf.moduleDirectImage φ).map mg ≫ (Sheaf.moduleDirectImageCompIso φ ψ).hom.app N ≫
    (Sheaf.moduleDirectImageTwoIso t).hom.app N

/-- The defining equation of `mateComposite`. -/
theorem mateComposite_def
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R1 : Sheaf J1 CommRingCat.{u + 1}}
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R2 : Sheaf J2 CommRingCat.{u + 1}}
    {C3 : Type (u + 1)} [Category.{u + 1} C3] {J3 : GrothendieckTopology C3}
    [J3.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J3 AddCommGrpCat.{u + 1}] [J3.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R3 : Sheaf J3 CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R1 R2) (ψ : Sheaf.RingedToposMorphism R2 R3)
    (χ : Sheaf.RingedToposMorphism R1 R3)
    (t : Sheaf.RingedToposMorphism.Iso χ (Sheaf.RingedToposMorphism.comp φ ψ))
    {P : SheafOfModules.{u + 1} (ringCatSheaf R1)}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf R2)}
    {N : SheafOfModules.{u + 1} (ringCatSheaf R3)}
    (mf : P ⟶ (Sheaf.moduleDirectImage φ).obj Q) (mg : Q ⟶ (Sheaf.moduleDirectImage ψ).obj N) :
    mateComposite φ ψ χ t mf mg =
    mf ≫ (Sheaf.moduleDirectImage φ).map mg ≫ (Sheaf.moduleDirectImageCompIso φ ψ).hom.app N ≫
    (Sheaf.moduleDirectImageTwoIso t).hom.app N := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The mate of a map assembled from two maps of module pullbacks is the composite of the
two mates. -/
private theorem mateComposite_homEquiv
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R1 : Sheaf J1 CommRingCat.{u + 1}}
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R2 : Sheaf J2 CommRingCat.{u + 1}}
    {C3 : Type (u + 1)} [Category.{u + 1} C3] {J3 : GrothendieckTopology C3}
    [J3.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J3 AddCommGrpCat.{u + 1}] [J3.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R3 : Sheaf J3 CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R1 R2) (ψ : Sheaf.RingedToposMorphism R2 R3)
    (χ : Sheaf.RingedToposMorphism R1 R3)
    (t : Sheaf.RingedToposMorphism.Iso χ (Sheaf.RingedToposMorphism.comp φ ψ))
    {M : SheafOfModules.{u + 1} (ringCatSheaf R1)}
    {N : SheafOfModules.{u + 1} (ringCatSheaf R2)}
    {P : SheafOfModules.{u + 1} (ringCatSheaf R3)}
    (a : (Sheaf.modulePullback R1 R2 φ).obj M ⟶ N) (b : (Sheaf.modulePullback R2 R3 ψ).obj N ⟶ P)
    (c : (Sheaf.modulePullback R1 R3 χ).obj M ⟶ P)
    (hc : c = (Sheaf.modulePullbackTwoIso t).hom.app M ≫ (Sheaf.modulePullbackCompIso φ ψ).hom.app M ≫
      (Sheaf.modulePullback R2 R3 ψ).map a ≫ b) :
    (Sheaf.modulePullbackDirectImageAdjunction R1 R3 χ).homEquiv M P c =
      mateComposite φ ψ χ t ((Sheaf.modulePullbackDirectImageAdjunction R1 R2 φ).homEquiv M N a)
        ((Sheaf.modulePullbackDirectImageAdjunction R2 R3 ψ).homEquiv N P b) := by
  unfold mateComposite
  exact modulePullback_homEquiv_comp φ ψ χ t a b c hc

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The degree-zero mate of a composite of derived pullback maps is the composite of the two
degree-zero mates. -/
theorem leftPullbackMate_comp
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {C3 : Type (u + 1)} [Category.{u + 1} C3] {J3 : GrothendieckTopology C3}
    [J3.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J3 AddCommGrpCat.{u + 1}] [J3.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R₁ : Sheaf J1 CommRingCat.{u + 1}) (R₂ : Sheaf J2 CommRingCat.{u + 1})
    (R₃ : Sheaf J3 CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R₁ R₂) (ψ : Sheaf.RingedToposMorphism R₂ R₃)
    (χ χ' : Sheaf.RingedToposMorphism R₁ R₃)
    (t₁ : Sheaf.RingedToposMorphism.Iso χ χ')
    (t₂ : Sheaf.RingedToposMorphism.Iso χ' (Sheaf.RingedToposMorphism.comp φ ψ))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₃))]
    [(Sheaf.modulePullback R₁ R₂ φ).Additive]
    [(Sheaf.modulePullback R₂ R₃ ψ).Additive]
    [(Sheaf.modulePullback R₁ R₃ χ).Additive]
    [(Sheaf.modulePullback R₁ R₃ χ').Additive]
    [(Sheaf.modulePullback R₁ R₃ (Sheaf.RingedToposMorphism.comp φ ψ)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R₁ R₂ φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R₂ R₃ ψ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R₁ R₃ χ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R₁ R₃ χ').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R₁ R₃ (Sheaf.RingedToposMorphism.comp φ ψ)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [PreservesFiniteLimits (Sheaf.modulePullback R₁ R₂ φ)] [PreservesFiniteColimits (Sheaf.modulePullback R₁ R₂ φ)]
    [PreservesFiniteLimits (Sheaf.modulePullback R₂ R₃ ψ)] [PreservesFiniteColimits (Sheaf.modulePullback R₂ R₃ ψ)]
    [PreservesFiniteLimits (Sheaf.modulePullback R₁ R₃ χ)] [PreservesFiniteColimits (Sheaf.modulePullback R₁ R₃ χ)]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₁)))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₂)))
    (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₃)))
    (μ : (Sheaf.ringedToposTotalLeftPullback R₁ R₂ φ).obj K ⟶ L)
    (ν : (Sheaf.ringedToposTotalLeftPullback R₂ R₃ ψ).obj L ⟶ M)
    (μc : (Sheaf.ringedToposTotalLeftPullback R₁ R₃ χ).obj K ⟶ M)
    (hμc : μc = (Sheaf.totalPullbackTwoMorphismComparison t₁).hom.app K ≫
      (Sheaf.totalPullbackTwoMorphismComparison t₂).hom.app K ≫
      (Sheaf.totalPullbackCompositionComparison φ ψ).hom.app K ≫
      (Sheaf.ringedToposTotalLeftPullback R₂ R₃ ψ).map μ ≫ ν) :
    leftPullbackMate R₁ R₃ χ K M μc =
      mateComposite φ ψ χ (t₁.trans t₂)
        (leftPullbackMate R₁ R₂ φ K L μ) (leftPullbackMate R₂ R₃ ψ L M ν) := by
  obtain ⟨κφ, hκφ⟩ := homology_mapDerivedCategory (Sheaf.modulePullback R₁ R₂ φ) (0 : ℤ)
  obtain ⟨κψ, hκψ⟩ := homology_mapDerivedCategory (Sheaf.modulePullback R₂ R₃ ψ) (0 : ℤ)
  obtain ⟨κχ, hκχ⟩ := homology_mapDerivedCategory (Sheaf.modulePullback R₁ R₃ χ) (0 : ℤ)
  obtain ⟨ℓφ, hℓφ, hθφ⟩ := derivedPullback_homologyIso_inv R₁ R₂ φ κφ hκφ
  obtain ⟨ℓψ, hℓψ, hθψ⟩ := derivedPullback_homologyIso_inv R₂ R₃ ψ κψ hκψ
  obtain ⟨ℓχ, hℓχ, hθχ⟩ := derivedPullback_homologyIso_inv R₁ R₃ χ κχ hκχ
  have e₁ : (leftPullbackHomologyIso R₁ R₂ φ K).inv = κφ.inv.app K ≫ (H₀).map (ℓφ.hom.app K) := by
    unfold leftPullbackHomologyIso
    exact hθφ K
  have e₂ : (leftPullbackHomologyIso R₂ R₃ ψ L).inv = κψ.inv.app L ≫ (H₀).map (ℓψ.hom.app L) := by
    unfold leftPullbackHomologyIso
    exact hθψ L
  have e₃ : (leftPullbackHomologyIso R₁ R₃ χ K).inv = κχ.inv.app K ≫ (H₀).map (ℓχ.hom.app K) := by
    unfold leftPullbackHomologyIso
    exact hθχ K
  subst hμc
  unfold leftPullbackMate
  with_reducible refine mateComposite_homEquiv φ ψ χ (t₁.trans t₂) _ _ _ ?_
  rw [e₁, e₂, e₃]
  have hdz := derivedPullback_degreeZero_comp R₁ R₂ R₃ φ ψ χ χ' t₁ t₂ K L M μ ν κφ hκφ κψ hκψ κχ hκχ
      ℓφ hℓφ ℓψ hℓψ ℓχ hℓχ
  rw [Iso.trans_hom, NatTrans.comp_app] at hdz
  with_reducible exact hdz.trans (Category.assoc _ _ _)

end HodgeAtoms.Stack
