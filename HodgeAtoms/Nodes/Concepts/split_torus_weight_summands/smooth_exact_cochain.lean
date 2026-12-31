module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import StacksFrontier.CategoryTheory.Localization.AbsoluteLeftDerivedAdjunction

public section

open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
universe w

/-- For an exact module pullback the canonical cochain comparison is invertible. -/
theorem exactPullbackCochainComparison_isIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (RX : Sheaf J CommRingCat.{w}) (RP : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism RX RP)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf RX))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf RP))]
    [PreservesFiniteLimits (Sheaf.modulePullback RX RP φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback RX RP φ)] :
    IsIso (Sheaf.ringedToposPullbackCochainComparison RX RP φ) := by
    let L := Sheaf.modulePullback RX RP φ
    let : L.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP φ).choose
    let d := Sheaf.ringedToposPullbackCochainComparison RX RP φ
    let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf RX)) (ComplexShape.up ℤ)
    let G := L.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
    letI : G.HasLeftDerivedFunctor W :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP φ).choose_spec.2
    have hinv : W.IsInvertedBy G :=
      Stacks.CategoryTheory.Functor.isInvertedBy_mapHomotopyCategory_comp_Qh_of_exact L
    have hc : IsIso (G.totalLeftDerivedCounit DerivedCategory.Qh W) :=
      Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _ hinv
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ d ?_
    intro K
    dsimp only [d]
    rw [Sheaf.ringedToposPullbackCochainComparison_app]
    refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ inferInstance)
    exact (NatTrans.isIso_iff_isIso_app _).mp hc _

end HodgeAtoms.Stack
