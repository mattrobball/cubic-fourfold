module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_section
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_witness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation

public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicTopology Opposite HomologicalComplex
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

/-- For a tower pullback comparison `κ`, a projection on the first tower
complex whose value on every polynomial generator is given by a map `l` on
ordinary differentials evaluates, at a generalized point, as `l` on the
differential of the pulled-back section. -/
theorem towerProjection_point (t : A ⟶ B) (g : RingedToposMorphism B R)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf
      ((ringedInverseImage g.geometric).obj B)))]
    (κ : CotangentTowerPullbackMap t g) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    let Y := towerStages a.hom b.hom
    let M := Y ⋙ towerLeftAug a.hom b.hom ⋙ PresheafCotangent.augmentedDifferentials (a.hom ≫ b.hom)
    let X := (cotangentTowerRow a b).X₁
    let L := SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)
    let n := op (SimplexCategory.mk 0)
    IsCotangentTowerPullbackComparison t g κ →
    ∀ (G : SheafOfModules.{w} (ringCatSheaf R)) (p : X.X 0 ⟶ G)
      (l : (sheafDifferentialPair a).1 ⟶ L.obj G),
      (∀ (V : D),
        let gen := PresheafCotangent.generator ((towerLeftAug a.hom b.hom).obj (Y.obj n)) (op V)
        let aug := (Y.obj n).hom.left.right.app (op V)
        ∀ y : (Y.obj n).left.left.right.obj (op V),
          (p.val.app (op V)).hom ((towerCochainSection R M 0).app (op V) (gen y)) =
          (l.val.app (op V)).hom ((sheafDifferentialPair a).2.d (aug y))) →
      let e₀ := ((alternatingFaceMapComplex _).obj (towerFirstSimplicial t g)).extendXIso
        ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
      ∀ (V : C) (U : D)
        (q : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : B.obj.obj (op V)),
        evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj G) g.geometric q
            (((κ.app n ≫ (moduleDirectImage g).map (e₀.inv ≫ p)).val.app (op V)).hom
              (cotangentSheafGenerator t 0 V (MvPolynomial.X x))) =
          (l.val.app (op U)).hom ((sheafDifferentialPair a).2.d
            (cotangentPulledBackRingSections g.geometric (𝟙 _) q x)) := by
  intro a b Y M X L n hκ G p l hl e₀ V U q x
  obtain ⟨ℓ, _, _, hℓaug, hlast⟩ := (IsCotangentTowerPullbackComparison_iff t g κ).mp hκ
  have hk := hlast 0 V U q (MvPolynomial.X x)
  dsimp only at hk
  have hX : (PresheafPolynomial.stageEquiv t.hom (op V) (0 + 1)) (MvPolynomial.X x) =
      MvPolynomial.X x :=
    PresheafPolynomial.stageEquiv_one_X t.hom (op V) x
  have hsymm : (PresheafPolynomial.stageEquiv a.hom (op U) (0 + 1)).symm
        (MvPolynomial.X (cotangentPulledBackRingSections g.geometric
          (𝟙 ((ringedInverseImage g.geometric).obj B)) q x)) =
      MvPolynomial.X (cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) q x) :=
    (PresheafPolynomial.stageEquiv a.hom (op U) 1).symm_apply_eq.mpr
      (PresheafPolynomial.stageEquiv_one_X a.hom (op U)
        (cotangentPulledBackRingSections g.geometric
          (𝟙 ((ringedInverseImage g.geometric).obj B)) q x)).symm
  have step : (PresheafPolynomial.stageEquiv a.hom (op U) (0 + 1)).symm
        ((TauCeti.PolynomialResolution.map
          (cotangentPulledBackRingSections g.geometric
            (𝟙 ((ringedInverseImage g.geometric).obj A)) q)
          (cotangentPulledBackRingSections g.geometric
            (𝟙 ((ringedInverseImage g.geometric).obj B)) q) (0 + 1))
        ((PresheafPolynomial.stageEquiv t.hom (op V) (0 + 1)) (MvPolynomial.X x))) =
      MvPolynomial.X (cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) q x) := by
    rw [hX, TauCeti.PolynomialResolution.map_stage_succ,
      TauCeti.PolynomialResolution.map_stage_zero]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X, MvPolynomial.map_X]
    exact hsymm
  have hk' := hk.trans (congrArg (fun y =>
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      (PresheafCotangent.augmentedModule ((towerLeftAug a.hom b.hom).obj (Y.obj n)))).app
        (op U)
        (PresheafCotangent.generator ((towerLeftAug a.hom b.hom).obj (Y.obj n)) (op U)
          ((ℓ n).app (op U) y))) step)
  have haug : (Y.obj n).hom.left.right.app (op U)
        ((ℓ n).app (op U) (MvPolynomial.X
          (cotangentPulledBackRingSections g.geometric
            (𝟙 ((ringedInverseImage g.geometric).obj B)) q x))) =
      cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) q x := by
    have h := congrArg (fun f => f.app (op U) (MvPolynomial.X
      (cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) q x))) (hℓaug n)
    refine h.trans ?_
    exact presheafCotangentAugmentedStages_zero_hom_X a.hom (op U)
      (cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) q x)
  have hlU := hl U ((ℓ n).app (op U) (MvPolynomial.X
    (cotangentPulledBackRingSections g.geometric
      (𝟙 ((ringedInverseImage g.geometric).obj B)) q x)))
  dsimp only at hlU
  rw [haug] at hlU
  refine (moduleDirectImage_evaluate_map g (e₀.inv ≫ p) q
    ((κ.app n).val.app (op V) (cotangentSheafGenerator t 0 V (MvPolynomial.X x)))).trans ?_
  refine (congrArg ((e₀.inv ≫ p).val.app (op U)) hk').trans ?_
  refine Eq.trans ?_ hlU
  rw [towerCochainSection_eq]
  rfl

end HodgeAtoms.Stack
