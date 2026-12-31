module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroGenerators
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_sections
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.relative_poly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent PresheafPolynomial
universe u
set_option backward.isDefEq.respectTransparency false

/-- At the identity of the site, the direct image comparison on simplicial
differentials is the sheafification of the ordinary polynomial lift. -/
theorem towerRelativeIdentitySimplicial {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    (a : A ⟶ P) (b : P ⟶ R)
    :
    let e := RingedToposMorphism.id R
    let d := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ a
    ∀ hd : (ringedInverseImage e.geometric).map (a ≫ b) ≫ e.structureMap = d ≫ b,
    let j := (ringedToposCotangentSimplicialMap_exists (a ≫ b) b e d hd).choose ≫
      Functor.whiskerLeft (cotangentSimplicialModuleOfSheafMap b) (moduleDirectImageIdIso R).hom
    ∃ (u₀ : presheafCotangentAugmentedStages (a.hom ≫ b.hom) ⟶
      presheafCotangentAugmentedStages b.hom ⋙ Over.post (Under.map a.hom))
      (v : presheafCotangentSimplicialModule (a.hom ≫ b.hom) ⟶
        presheafCotangentSimplicialModule b.hom),
      (∀ n U x, (v.app n).app U
        (generator ((presheafCotangentAugmentedStages (a.hom ≫ b.hom)).obj n) U x) =
        generator ((presheafCotangentAugmentedStages b.hom).obj n) U
          ((u₀.app n).left.right.app U x)) ∧
      j = Functor.whiskerRight v (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)) := by
  intro e d hd j
  obtain ⟨f, hf⟩ := towerRelativePolynomialLift a.hom b.hom
  let X := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
  let Z := presheafCotangentAugmentedStages b.hom
  obtain ⟨v, hv⟩ := augmentedDifferentials_changeBase a.hom b.hom X Z
    (fun n => (f.app n).left.right)
    (fun θ => congrArg (fun k => k.left.right) (f.naturality θ))
    (fun n => congrArg (fun k => k.right) (Over.w (f.app n)))
    (fun n => Under.w (f.app n).left)
  refine ⟨f, v, hv, ?_⟩
  ext1 m
  obtain ⟨⟨n⟩⟩ := m
  let i := op (SimplexCategory.mk n)
  let r := a ≫ b
  let I := ringedToposCotangentSimplicialMap_exists r b e d hd
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv _ _).injective
  apply augmentedModule_hom_ext (X.obj i)
  intro V x
  let U := V.unop
  let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u})
  let pt := ((sheafificationAdjunction J (Type u)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
  let M := (cotangentSimplicialModuleOfSheafMap b).obj i
  let z := (I.choose.app i).val.app (op U) (cotangentSheafGenerator r n U x)
  have hev : evaluateDirectImageSection (F := G.obj M) e.geometric pt z = z := by
    let adj := sheafificationAdjunction J (Type u)
    let y : yoneda.obj U ⟶ (G.obj M).obj := yonedaEquiv.symm z
    have h := (adj.homEquiv (yoneda.obj U) (G.obj M)).apply_symm_apply y
    rw [Adjunction.homEquiv_unit] at h
    exact (congrArg (fun u : yoneda.obj U ⟶ (G.obj M).obj => u.app (op U) (𝟙 U)) h).trans
      ((yonedaEquiv (X := U) (F := (G.obj M).obj)).apply_symm_apply z)
  have hd' : cotangentPulledBackRingSections e.geometric d pt = (a.hom.app (op U)).hom := by
    ext t
    refine (cotangentPulledBackRingSections_comp (GeometricMorphism.id J)
      ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app A) a U U pt t).trans ?_
    rw [towerIdentitySections A U]
    rfl
  have hb : cotangentPulledBackRingSections e.geometric e.structureMap pt =
      RingHom.id (R.obj.obj (op U)) := towerIdentitySections R U
  have hw := I.choose_spec.1 n U U pt x
  dsimp only at hw
  rw [hd', hb] at hw
  have hy := (stageEquiv b.hom (op U) (n+1)).symm_apply_eq.mpr (hf n (op U) x).symm
  have hw' := hw.trans (congrArg (cotangentSheafGenerator b n U) hy)
  have hj := (moduleDirectImageIdIso_hom_app_apply R M (op U) z).trans (hev.symm.trans hw')
  have e₁ : cotangentSheafGenerator r n U x =
      (η.app (augmentedModule (X.obj i))).app V (generator (X.obj i) V x) :=
    cotangentSheafGenerator_eq r n U x
  have e₂ : cotangentSheafGenerator b n U ((f.app i).left.right.app V x) =
      (η.app (augmentedModule (Z.obj i))).app V
        (generator (Z.obj i) V ((f.app i).left.right.app V x)) :=
    cotangentSheafGenerator_eq b n U _
  have hgen : (j.app i).val.app V (cotangentSheafGenerator r n U x) =
      cotangentSheafGenerator b n U ((f.app i).left.right.app V x) := hj
  rw [e₁, e₂] at hgen
  have hn := η.naturality (v.app i)
  have eq := congrArg (fun k => k.app V (generator (X.obj i) V x)) hn
  change (η.app (augmentedModule (Z.obj i))).app V
      ((v.app i).app V (generator (X.obj i) V x)) = _ at eq
  rw [hv] at eq
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact hgen.trans eq

end HodgeAtoms.Stack
