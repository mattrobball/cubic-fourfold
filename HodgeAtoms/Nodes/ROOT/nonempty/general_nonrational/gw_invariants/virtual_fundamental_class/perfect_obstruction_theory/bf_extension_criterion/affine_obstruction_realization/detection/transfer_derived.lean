module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.identity_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u
local notation "cc" => ComplexShape.up ℤ

set_option backward.isDefEq.respectTransparency false in
/-- For a topos morphism isomorphic to the identity the derived comparison
can be chosen independently of the target of the cotangent square. -/
theorem affineObstruction_transfer_derived_fixed
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (G : RingedToposMorphism B B) (e : RingedToposMorphism.Iso G (RingedToposMorphism.id B)) :
    let _ : (modulePullback B B G).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B B G).choose
    let _ : (modulePullback B B (RingedToposMorphism.id B)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose
    let K := cotangentCochainComplexOfSheafMap f
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf B))
    let i := (NatIso.mapHomologicalComplex (modulePullbackTwoIso e) cc).app K ≪≫
      (NatIso.mapHomologicalComplex (modulePullbackIdIso B) cc).app K ≪≫
      (Functor.mapHomologicalComplexIdIso _ cc).app K
    let _ : Functor.HasLeftDerivedFunctor
        ((modulePullback B B G).mapHomotopyCategory cc ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cc) :=
      (modulePullback_preserves_kflat_and_quasi_iso B B G).choose_spec.2
    let _ : Functor.HasLeftDerivedFunctor
        ((modulePullback B B (RingedToposMorphism.id B)).mapHomotopyCategory cc ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cc) :=
      (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose_spec.2
    let c := (totalPullbackTwoMorphismComparison e).app (Q.obj K) ≪≫
      (totalPullbackIdentityComparison B).app (Q.obj K)
    ∀ {D : Sheaf J CommRingCat.{u}} (r : D ⟶ B)
        (p : (ringedInverseImage G.geometric).obj A ⟶ D)
        (hp : (ringedInverseImage G.geometric).map f ≫ G.structureMap = p ≫ r),
        ringedToposCotangentMap f r G p hp =
          c.hom ≫ Q.map (i.inv ≫ cotangentTransferComplexMap f r G p hp) := by
  intro addG addId K Q i
  let _ : Functor.HasLeftDerivedFunctor
      ((modulePullback B B G).mapHomotopyCategory cc ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cc) :=
    (modulePullback_preserves_kflat_and_quasi_iso B B G).choose_spec.2
  let _ : Functor.HasLeftDerivedFunctor
      ((modulePullback B B (RingedToposMorphism.id B)).mapHomotopyCategory cc ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cc) :=
    (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose_spec.2
  let c := (totalPullbackTwoMorphismComparison e).app (Q.obj K) ≪≫
    (totalPullbackIdentityComparison B).app (Q.obj K)
  have hc : c.hom = (ringedToposPullbackCochainComparison B B G).app K ≫ Q.map i.hom := by
    dsimp only [i, Iso.trans_hom]
    rw [Q.map_comp]
    exact ringedToposPullbackCochainComparison_two_identity B G e K
  intro _ _ _ D r p hp
  rw [ringedToposCotangentMap_eq_transferMap, hc, Category.assoc, ← Q.map_comp,
    Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- For a topos morphism isomorphic to the identity the derived comparison
can be chosen independently of the target of the cotangent square. -/
theorem affineObstruction_transfer_derived
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (G : RingedToposMorphism B B) (e : RingedToposMorphism.Iso G (RingedToposMorphism.id B)) :
    let _ : (modulePullback B B G).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B B G).choose
    let _ : (modulePullback B B (RingedToposMorphism.id B)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose
    let K := cotangentCochainComplexOfSheafMap f
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf B))
    let i := (NatIso.mapHomologicalComplex (modulePullbackTwoIso e) cc).app K ≪≫
      (NatIso.mapHomologicalComplex (modulePullbackIdIso B) cc).app K ≪≫
      (Functor.mapHomologicalComplexIdIso _ cc).app K
    ∃ c : (ringedToposTotalLeftPullback B B G).obj (Q.obj K) ≅ Q.obj K,
      ∀ {D : Sheaf J CommRingCat.{u}} (r : D ⟶ B)
        (p : (ringedInverseImage G.geometric).obj A ⟶ D)
        (hp : (ringedInverseImage G.geometric).map f ≫ G.structureMap = p ≫ r),
        ringedToposCotangentMap f r G p hp =
          c.hom ≫ Q.map (i.inv ≫ cotangentTransferComplexMap f r G p hp) := by
  intro addG addId K Q i
  let _ : Functor.HasLeftDerivedFunctor
      ((modulePullback B B G).mapHomotopyCategory cc ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cc) :=
    (modulePullback_preserves_kflat_and_quasi_iso B B G).choose_spec.2
  let _ : Functor.HasLeftDerivedFunctor
      ((modulePullback B B (RingedToposMorphism.id B)).mapHomotopyCategory cc ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cc) :=
    (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose_spec.2
  let c := (totalPullbackTwoMorphismComparison e).app (Q.obj K) ≪≫
    (totalPullbackIdentityComparison B).app (Q.obj K)
  exact ⟨c, affineObstruction_transfer_derived_fixed f G e⟩

end HodgeAtoms.Stack
