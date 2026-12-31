module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_post.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_eta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_eta_point_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta_comp
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack.CotangentLocal
universe w
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

/-- The unit change of base induces the identity of the cotangent complex. -/
theorem cotangentIdentityChange_self (s : A ⟶ B) :
    cotangentIdentityChange s s (𝟙 A) (Category.id_comp s) = 𝟙 _ := by
  let e := cotangentTowerBaseChangeIso s s (Iso.refl A) (Category.id_comp s)
  have he : e.hom = cotangentIdentityChange s s (𝟙 A) (Category.id_comp s) :=
    towerBaseChangeIso_hom s s (Iso.refl A) (Category.id_comp s)
  apply (cancel_mono e.hom).mp
  rw [Category.id_comp, he]
  exact cotangentIdentityChange_comp s s s _ _ _ _ _ _ (Category.id_comp _)

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [-instance] ReflQuiver.toQuiver
/-- Base change along an endomorphism identified with the identity is the derived
identity comparison when the base ring map is induced by the identification. -/
theorem ringedToposCotangentBaseChange_identityIso
    (F : RingedToposMorphism T B) {π : RingedToposMorphism B B} {κ : RingedToposMorphism T T}
    (d : RingedToposMorphism.Iso (F.comp π) (κ.comp F))
    (e : RingedToposMorphism.Iso π (RingedToposMorphism.id B))
    (h : (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app
        ((ringedInverseImage F.geometric).obj T) ≫
      (inverseImageIdentityComparison J).hom.app _ = (squareBaseRingMap F F κ π d).1) :
    let i := RingedToposMorphism.id B
    let hπ := modulePullback_preserves_kflat_and_quasi_iso B B π
    let hi := modulePullback_preserves_kflat_and_quasi_iso B B i
    let := hπ.choose
    let := hπ.choose_spec.2
    let := hi.choose
    let := hi.choose_spec.2
    ringedToposCotangentBaseChange F F κ π d =
      (totalPullbackTwoMorphismComparison.{w} e ≪≫ totalPullbackIdentityComparison.{w} B).hom.app
        (ringedToposCotangentComplex F) := by
  intro i hπ hi
  let := hπ.choose
  let := hπ.choose_spec.2
  let := hi.choose
  let := hi.choose_spec.2
  let Q := (ringedInverseImage F.geometric).obj T
  let a : (ringedInverseImage i.geometric).obj Q ⟶ Q := (inverseImageIdentityComparison J).hom.app Q ≫ 𝟙 Q
  have ha : (ringedInverseImage i.geometric).map F.structureMap ≫ i.structureMap = a ≫ F.structureMap := by
    exact ((inverseImageIdentityComparison J).hom.naturality F.structureMap).trans
      (congrArg (· ≫ F.structureMap) (Category.comp_id ((inverseImageIdentityComparison J).hom.app Q)).symm)
  let ep : RingedToposMorphism.Iso (⟨π.geometric, (squareBaseRingMap F F κ π d).1⟩ : RingedToposMorphism Q Q)
      (⟨i.geometric, a⟩ : RingedToposMorphism Q Q) :=
    ⟨e.toGeometricIso, (congrArg ((inverseImageTwoMorphismComparison e.toGeometricIso).hom.app Q ≫ ·)
      (Category.comp_id ((inverseImageIdentityComparison J).hom.app Q))).trans h⟩
  with_reducible_and_instances
    have hs := ringedToposCotangentBaseChange_eq_mapOfEta_comp
      (F := F) (Fm := F) (κ := κ) (π := π) (σ := i) e.toGeometricIso.alpha.hom (ringedEtaCompat_iso_hom e) d a ha
      (fun p => cotangentPulledBackRingSections_conjugate_eq e.toGeometricIso.alpha.hom (squareBaseRingMap F F κ π d).1 a (ringedEtaCompat_iso_hom ep) p)
      (fun p => cotangentPulledBackRingSections_conjugate_eq e.toGeometricIso.alpha.hom π.structureMap i.structureMap (ringedEtaCompat_iso_hom e) p)
  have hc := towerIdentityChange_realization F.structureMap F.structureMap (𝟙 Q)
    (Category.id_comp _) ha
  rw [cotangentIdentityChange_self] at hc
  have hcomp : ringedToposCotangentMap F.structureMap F.structureMap i a ha =
      (totalPullbackIdentityComparison.{w} B).hom.app (ringedToposCotangentComplex F) := by
    apply (cancel_epi ((totalPullbackIdentityComparison.{w} B).inv.app (ringedToposCotangentComplex F))).mp
    erw [Iso.inv_hom_id_app]
    exact hc.symm
  rw [hs, hcomp]
  exact congrArg (fun f => f.app (ringedToposCotangentComplex F) ≫ (totalPullbackIdentityComparison.{w} B).hom.app _) (totalPullbackTwoMorphismComparison_hom_eq_mapOfEta e).symm
end HodgeAtoms.Stack.CotangentLocal
