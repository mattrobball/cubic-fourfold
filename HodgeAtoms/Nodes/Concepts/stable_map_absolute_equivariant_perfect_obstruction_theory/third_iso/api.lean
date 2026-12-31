module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_eval
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_cokernel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_standard
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_independence
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency true

/-- On a small site the third comparison becomes invertible in the derived category by base changing the polynomial tower and comparing sectionwise resolutions. -/
@[blueprint "HodgeAtoms.Stack.towerThirdSheaf_isIso"]
theorem towerThirdSheaf_isIso {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} [HasDerivedCategory (SheafOfModules.{u} (ringCatSheaf R))]
    (a : A ⟶ P) (b : P ⟶ R)
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b)
    (hr : IsCotangentTowerComparison a b r) : IsIso (DerivedCategory.Q.map r) := by
  let Y := towerStages a.hom b.hom
  let Z := presheafCotangentAugmentedStages b.hom
  obtain ⟨ψ,w,hn,he,hc,hw,hrw⟩ := hr
  obtain ⟨B,ι,f,hi,hiε,hpo,hf⟩ := towerThirdPushout a.hom b.hom Z ψ hn he hc
  obtain ⟨π,e,hπ,heπ⟩ := towerThirdCokernel a b B ι hi hiε hpo
  let v := Functor.whiskerRight f (augmentedDifferentials b.hom)
  have hv : π ≫ v = w := by
    apply NatTrans.ext
    funext n
    apply augmentedModule_hom_ext ((towerRightAug a.hom b.hom).obj (Y.obj n))
    intro W x
    change (augmentedModuleMap (f.app n)).app W ((π.app n).app W (generator _ W x)) =
      (w.app n).app W (generator _ W x)
    rw [hπ, augmentedModuleMap_generator, hw]
    have hx := congrArg (fun m : (Y.obj n).left.right.right ⟶ (Z.obj n).left.right =>
      m.app W x) (hf n)
    exact congrArg (generator (Z.obj n) W) hx
  have hiB := towerThirdResolution a.hom b.hom B ι hi hiε hpo
  have hq := towerCochainFunctor_quasiIso_of_eval R v
    (presheafResolutionComparison b.hom hiB (standardSectionwiseResolution b.hom) f)
  have heq : r = e.hom ≫ (towerCochainFunctor R).map v := by
    have : Epi (cotangentTowerRow a b).g := inferInstanceAs
      (Epi (cokernel.π ((towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom))))
    apply (cancel_epi (cotangentTowerRow a b).g).mp
    refine hrw.trans ?_
    change (towerCochainFunctor R).map w =
      (cotangentTowerRow a b).g ≫ e.hom ≫ (towerCochainFunctor R).map v
    exact (congrArg (fun k => (towerCochainFunctor R).map k) hv.symm).trans
      (((towerCochainFunctor R).map_comp π v).trans
        ((congrArg (fun k => k ≫ (towerCochainFunctor R).map v) heπ.symm).trans
          (Category.assoc _ _ _)))
  rw [heq]
  change IsIso (DerivedCategory.Q.map (e.hom ≫ (towerCochainFunctor R).map v))
  erw [Functor.map_comp]
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  infer_instance

end HodgeAtoms.Stack
