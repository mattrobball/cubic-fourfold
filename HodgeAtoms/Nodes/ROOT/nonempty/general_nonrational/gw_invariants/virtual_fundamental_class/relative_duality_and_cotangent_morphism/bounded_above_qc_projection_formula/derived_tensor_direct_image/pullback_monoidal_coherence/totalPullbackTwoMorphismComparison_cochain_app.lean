module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- Cochain-level compatibility of `totalPullbackTwoMorphismComparison` with
`ringedToposPullbackCochainComparison`. -/
theorem totalPullbackTwoMorphismComparison_cochain_app
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {f f' : Sheaf.RingedToposMorphism R S}
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (a : Sheaf.RingedToposMorphism.Iso f f')
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (Sheaf.totalPullbackTwoMorphismComparison a).hom.app (DerivedCategory.Q.obj X) ≫
        (Sheaf.ringedToposPullbackCochainComparison R S f').app X =
      (Sheaf.ringedToposPullbackCochainComparison R S f).app X ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (Sheaf.modulePullbackTwoIso a)
            (ComplexShape.up ℤ)).hom.app X) := by
  letI : (Sheaf.modulePullback R S f).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (Sheaf.modulePullback R S f').Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f').choose
  letI : ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f').choose_spec.2
  rw [Sheaf.ringedToposPullbackCochainComparison_app R S f' X,
    Sheaf.ringedToposPullbackCochainComparison_app R S f X]
  unfold CategoryTheory.Sheaf.ringedToposTotalLeftPullback
  simp only [Functor.comp_obj, Category.assoc]
  have hnat1 := (Sheaf.totalPullbackTwoMorphismComparison a).hom.naturality
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app X)
  rw [← Category.assoc ((Sheaf.totalPullbackTwoMorphismComparison a).hom.app _),
    ← hnat1, Category.assoc]
  congr 1
  have hc := Sheaf.totalPullbackTwoMorphismComparison_hom_app_counit a X
  simp only [Functor.comp_obj]
  rw [← Category.assoc ((Sheaf.totalPullbackTwoMorphismComparison a).hom.app _),
    hc, Category.assoc]
  congr 1
  have hnat_q := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.naturality
    ((NatIso.mapHomologicalComplex (Sheaf.modulePullbackTwoIso a) (ComplexShape.up ℤ)).hom.app X)
  dsimp only [Functor.comp_map] at hnat_q
  rw [← hnat_q, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← DerivedCategory.Qh.map_comp, ← DerivedCategory.Qh.map_comp]
  congr 1

end HodgeAtoms.Stack
