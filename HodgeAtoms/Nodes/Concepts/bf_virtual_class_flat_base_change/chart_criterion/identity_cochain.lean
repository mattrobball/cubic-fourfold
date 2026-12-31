module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

local notation "cochain" => ComplexShape.up ℤ

set_option backward.isDefEq.respectTransparency false in
/-- The derived identification for an endomorphism isomorphic to the identity
agrees on complexes with the ordinary identification after the cochain comparison. -/
theorem ringedToposPullbackCochainComparison_two_identity
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (f : RingedToposMorphism R R) (e : RingedToposMorphism.Iso f (RingedToposMorphism.id R))
    [(modulePullback R R f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R R (RingedToposMorphism.id R)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    (M : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (totalPullbackTwoMorphismComparison.{w} e).hom.app (DerivedCategory.Q.obj M) ≫
        (totalPullbackIdentityComparison R).hom.app (DerivedCategory.Q.obj M) =
      (ringedToposPullbackCochainComparison R R f).app M ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} e) cochain).hom.app M) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (modulePullbackIdIso R) cochain).hom.app M ≫
          (Functor.mapHomologicalComplexIdIso _ cochain).hom.app M) := by
  have hTwo :
      (totalPullbackTwoMorphismComparison.{w} e).hom.app (DerivedCategory.Q.obj M) ≫
          (ringedToposPullbackCochainComparison R R (RingedToposMorphism.id R)).app M =
        (ringedToposPullbackCochainComparison R R f).app M ≫
          DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} e) cochain).hom.app M) := by
    rw [ringedToposPullbackCochainComparison_app R R (RingedToposMorphism.id R) M,
      ringedToposPullbackCochainComparison_app R R f M]
    unfold CategoryTheory.Sheaf.ringedToposTotalLeftPullback
    simp only [Functor.comp_obj, Category.assoc]
    have hnat1 := (totalPullbackTwoMorphismComparison.{w} e).hom.naturality
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app M)
    rw [← Category.assoc ((totalPullbackTwoMorphismComparison.{w} e).hom.app _),
      ← hnat1, Category.assoc]
    congr 1
    have hc := totalPullbackTwoMorphismComparison_hom_app_counit.{w} e M
    simp only [Functor.comp_obj]
    rw [← Category.assoc ((totalPullbackTwoMorphismComparison.{w} e).hom.app _),
      hc, Category.assoc]
    congr 1
    have hnat_q := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} (ringCatSheaf R))).hom.naturality
      ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} e) cochain).hom.app M)
    dsimp only [Functor.comp_map] at hnat_q
    rw [← hnat_q, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← DerivedCategory.Qh.map_comp, ← DerivedCategory.Qh.map_comp]
    congr 1
  let a := (NatIso.mapHomologicalComplex (modulePullbackIdIso R) cochain).hom.app M ≫
    (Functor.mapHomologicalComplexIdIso _ cochain).hom.app M
  have hId : (totalPullbackIdentityComparison R).hom.app (DerivedCategory.Q.obj M) =
      (ringedToposPullbackCochainComparison R R (RingedToposMorphism.id R)).app M ≫
        DerivedCategory.Q.map a := by
    let q := DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))
    have hn := (totalPullbackIdentityComparison R).hom.naturality (q.inv.app M)
    dsimp only [Functor.id_map] at hn
    rw [ringedToposPullbackCochainComparison_app R R (RingedToposMorphism.id R) M]
    simp only [Functor.mapHomotopyCategoryFactors_hom_app, Functor.comp_obj,
      Functor.mapHomotopyCategory_obj_quotient_obj, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc]
    erw [← DerivedCategory.quotientCompQhIso_hom_naturality a,
      ← Category.assoc _ (DerivedCategory.Qh.map _), totalPullbackIdentityComparison_counit R M,
      ← Category.assoc, hn, Category.assoc]
    erw [q.inv_hom_id_app M, Category.comp_id]
  rw [hId, ← Category.assoc, hTwo, Category.assoc]

end HodgeAtoms.Stack
