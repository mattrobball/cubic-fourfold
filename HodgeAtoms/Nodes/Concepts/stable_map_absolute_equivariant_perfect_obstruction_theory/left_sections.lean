module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
set_option backward.isDefEq.respectTransparency false
open PresheafCotangent PresheafPolynomial
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

/-- The identity inverse image comparison acts on sections at the identity chart by the identity. -/
@[blueprint "HodgeAtoms.Stack.towerIdentitySections"]
theorem towerIdentitySections (P : Sheaf K CommRingCat.{w}) (U : D) :
    let pt := ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
    cotangentPulledBackRingSections (GeometricMorphism.id K)
      ((RingedToposMorphism.inverseImageIdentityComparison K).hom.app P) pt =
        RingHom.id (P.obj.obj (op U)) := by
  intro pt
  ext x
  rw [← pulledBackRingSections_eval]
  let H := (sheafCompose K (forget CommRingCat.{w})).obj P
  let adj := sheafificationAdjunction K (Type w)
  let y : yoneda.obj U ⟶ H.obj := yonedaEquiv.symm x
  have he := (adj.homEquiv (yoneda.obj U) H).apply_symm_apply y
  rw [Adjunction.homEquiv_unit] at he
  have hv := (congrArg (fun k : yoneda.obj U ⟶ H.obj => k.app (op U) (𝟙 U)) he).trans
    ((yonedaEquiv (X := U) (F := H.obj)).apply_symm_apply x)
  rw [RingedToposMorphism.inverseImageIdentityComparison_hom_app]
  exact hv

/-- Postcomposing the simplicial cotangent transfer with the identity-site transfer implements composition of the base maps. -/
@[blueprint "HodgeAtoms.Stack.towerIdentitySimplicial"]
theorem towerIdentitySimplicial (t : A ⟶ B) (g : RingedToposMorphism B R)
    {P A' : Sheaf K CommRingCat.{w}} (r : P ⟶ R) (s : A' ⟶ R)
    (a : (ringedInverseImage g.geometric).obj A ⟶ P) (k : P ⟶ A')
    (h : (ringedInverseImage g.geometric).map t ≫ g.structureMap = a ≫ r)
    (hc : (ringedInverseImage g.geometric).map t ≫ g.structureMap = (a ≫ k) ≫ s) :
    let e := RingedToposMorphism.id R
    let d := (RingedToposMorphism.inverseImageIdentityComparison K).hom.app P ≫ k
    ∀ hd : (ringedInverseImage e.geometric).map r ≫ e.structureMap = d ≫ s,
    let j := (ringedToposCotangentSimplicialMap_exists r s e d hd).choose ≫
      Functor.whiskerLeft (cotangentSimplicialModuleOfSheafMap s) (moduleDirectImageIdIso R).hom
    (ringedToposCotangentSimplicialMap_exists t s g (a ≫ k) hc).choose =
      (ringedToposCotangentSimplicialMap_exists t r g a h).choose ≫
        Functor.whiskerRight j (moduleDirectImage g) := by
  intro e d hd j
  let H := ringedToposCotangentSimplicialMap_exists t r g a h
  let I := ringedToposCotangentSimplicialMap_exists r s e d hd
  let O := ringedToposCotangentSimplicialMap_exists t s g (a ≫ k) hc
  symm
  apply O.choose_spec.2
  intro n V U p x G α β
  let i := op (SimplexCategory.mk n)
  let α₀ := cotangentPulledBackRingSections g.geometric a p
  let pt := ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
  let y := (stageEquiv r.hom (op U) (n+1)).symm
    (TauCeti.PolynomialResolution.map
      (B := @CommAlgCat.of _ _ _ _ (t.hom.app (op V)).hom.toAlgebra)
      (C := @CommAlgCat.of _ _ _ _ (r.hom.app (op U)).hom.toAlgebra)
      α₀ β (n+1) (stageEquiv t.hom (op V) (n+1) x))
  refine (moduleDirectImage_evaluate_map g (j.app i) p
    ((H.choose.app i).val.app (op V) (cotangentSheafGenerator t n V x))).trans ?_
  refine (congrArg (fun z => (j.app i).val.app (op U) z) (H.choose_spec.1 n V U p x)).trans ?_
  let M := (cotangentSimplicialModuleOfSheafMap s).obj i
  let z := (I.choose.app i).val.app (op U) (cotangentSheafGenerator r n U y)
  have hev : evaluateDirectImageSection (F := G.obj M) e.geometric pt z = z := by
    let adj := sheafificationAdjunction K (Type w)
    let v : yoneda.obj U ⟶ (G.obj M).obj := yonedaEquiv.symm z
    have hv := (adj.homEquiv (yoneda.obj U) (G.obj M)).apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at hv
    exact (congrArg (fun u : yoneda.obj U ⟶ (G.obj M).obj => u.app (op U) (𝟙 U)) hv).trans
      ((yonedaEquiv (X := U) (F := (G.obj M).obj)).apply_symm_apply z)
  refine (moduleDirectImageIdIso_hom_app_apply R M (op U) z).trans ?_
  refine hev.symm.trans ((I.choose_spec.1 n U U pt y).trans ?_)
  have hd' : cotangentPulledBackRingSections e.geometric d pt = (k.hom.app (op U)).hom := by
    ext z
    refine (cotangentPulledBackRingSections_comp (GeometricMorphism.id K)
      ((RingedToposMorphism.inverseImageIdentityComparison K).hom.app P) k U U pt z).trans ?_
    rw [towerIdentitySections P U]
    rfl
  have hb : cotangentPulledBackRingSections e.geometric e.structureMap pt =
      RingHom.id (R.obj.obj (op U)) := towerIdentitySections R U
  have ha : α = (k.hom.app (op U)).hom.comp α₀ := by
    ext z
    exact cotangentPulledBackRingSections_comp g.geometric a k V U p z
  have hm := TauCeti.PolynomialResolution.map_comp
    (B := @CommAlgCat.of _ _ _ _ (t.hom.app (op V)).hom.toAlgebra)
    (C := @CommAlgCat.of _ _ _ _ (r.hom.app (op U)).hom.toAlgebra)
    (D := @CommAlgCat.of _ _ _ _ (s.hom.app (op U)).hom.toAlgebra)
    α₀ β (k.hom.app (op U)).hom (RingHom.id _) (n+1)
  rw [RingHom.id_comp, ← ha] at hm
  dsimp only
  rw [hd', hb]
  unfold y
  rw [RingEquiv.apply_symm_apply, hm]
  rfl

end HodgeAtoms.Stack
