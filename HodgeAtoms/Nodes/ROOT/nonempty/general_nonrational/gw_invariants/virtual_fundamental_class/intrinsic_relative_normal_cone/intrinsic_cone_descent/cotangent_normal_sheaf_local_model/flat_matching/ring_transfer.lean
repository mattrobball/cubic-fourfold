module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringmap_sections
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_sections
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}
open PresheafPolynomial

set_option backward.isDefEq.respectTransparency false in
/-- The ringed transfer on a fixed site acts on polynomial differential
generators by the canonical resolution map on the variables. -/
theorem ringMap_transfer_generator (a : A ⟶ B) (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    let g := ringedToposMorphismOfRingMap b
    let d := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A
    let f : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom) := Under.homMk b.hom rfl
    ∀ (comm : (ringedInverseImage g.geometric).map a ≫ g.structureMap = d ≫ (a ≫ b)),
    let k := (ringedToposCotangentSimplicialMap_exists a (a ≫ b) g d comm).choose
    ∀ (n : ℕ) (U : D)
      (x : ((presheafCotangentAugmentedStages a.hom).obj
        (op (SimplexCategory.mk n))).left.right.obj (op U)),
      let i := op (SimplexCategory.mk n)
      (k.app i).val.app (op U) (cotangentSheafGenerator a n U x) =
        cotangentSheafGenerator (a ≫ b) n U
          (((((resolution A.obj).map f).left.app i).right.app (op U)) x) := by
  intro g d f comm k n U x i
  let F := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let M := (cotangentSimplicialModuleOfSheafMap (a ≫ b)).obj i
  let pt := ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
  let z := (k.app i).val.app (op U) (cotangentSheafGenerator a n U x)
  have hev : evaluateDirectImageSection (F := F.obj M) g.geometric pt z = z := by
    let adj := sheafificationAdjunction J (Type w)
    let v : yoneda.obj U ⟶ (F.obj M).obj := yonedaEquiv.symm z
    have hv := (adj.homEquiv (yoneda.obj U) (F.obj M)).apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at hv
    exact (congrArg (fun u : yoneda.obj U ⟶ (F.obj M).obj => u.app (op U) (𝟙 U)) hv).trans
      ((yonedaEquiv (X := U) (F := (F.obj M).obj)).apply_symm_apply z)
  have ha : cotangentPulledBackRingSections g.geometric d pt =
      RingHom.id (A.obj.obj (op U)) := towerIdentitySections A U
  have hb : cotangentPulledBackRingSections g.geometric g.structureMap pt =
      (b.hom.app (op U)).hom := by
    ext y
    refine (cotangentPulledBackRingSections_comp (GeometricMorphism.id J)
      ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app B) b U U pt y).trans ?_
    rw [towerIdentitySections B U]
    rfl
  refine hev.symm.trans (((ringedToposCotangentSimplicialMap_exists a (a ≫ b) g d comm).choose_spec.1
    n U U pt x).trans ?_)
  dsimp only
  rw [ha, hb]
  exact congrArg (cotangentSheafGenerator (a ≫ b) n U)
    ((RingEquiv.symm_apply_eq _).mpr (towerStageEquiv_naturality a.hom b.hom U n x).symm)
end HodgeAtoms.Stack
