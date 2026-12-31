module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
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
open AlgebraicTopology

set_option backward.isDefEq.respectTransparency false in
/-- The normalized simplicial transfer over the identity fixes variable differentials. -/
theorem coneSpecialization_identitySimplicialVariable (a : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] :
    let g := RingedToposMorphism.id B
    let d := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ a
    ∀ (comm : (ringedInverseImage g.geometric).map a ≫ g.structureMap = d ≫ 𝟙 B),
    let k := (ringedToposCotangentSimplicialMap_exists a (𝟙 B) g d comm).choose
    let j := k ≫ Functor.whiskerLeft (cotangentSimplicialModuleOfSheafMap (𝟙 B))
      (moduleDirectImageIdIso B).hom
    ∀ (U : D) (s : B.obj.obj (op U)),
      (j.app (op (SimplexCategory.mk 0))).val.app (op U)
        (cotangentSheafGenerator a 0 U (MvPolynomial.X s)) =
        cotangentSheafGenerator (𝟙 B) 0 U (MvPolynomial.X s) := by
  intro g d comm k j U s
  let i := op (SimplexCategory.mk 0)
  let F := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let M := (cotangentSimplicialModuleOfSheafMap (𝟙 B)).obj i
  let pt := ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
  let z := (k.app i).val.app (op U) (cotangentSheafGenerator a 0 U (MvPolynomial.X s))
  have hev : evaluateDirectImageSection (F := F.obj M) g.geometric pt z = z := by
    let adj := sheafificationAdjunction J (Type w)
    let v : yoneda.obj U ⟶ (F.obj M).obj := yonedaEquiv.symm z
    have hv := (adj.homEquiv (yoneda.obj U) (F.obj M)).apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at hv
    exact (congrArg (fun u : yoneda.obj U ⟶ (F.obj M).obj => u.app (op U) (𝟙 U)) hv).trans
      ((yonedaEquiv (X := U) (F := (F.obj M).obj)).apply_symm_apply z)
  have ha : cotangentPulledBackRingSections g.geometric d pt =
      (a.hom.app (op U)).hom := by
    ext y
    refine (cotangentPulledBackRingSections_comp (GeometricMorphism.id J)
      ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app A) a U U pt y).trans ?_
    rw [towerIdentitySections A U]
    rfl
  have hb : cotangentPulledBackRingSections g.geometric g.structureMap pt =
      RingHom.id (B.obj.obj (op U)) := towerIdentitySections B U
  refine (moduleDirectImageIdIso_hom_app_apply B M (op U) z).trans ?_
  refine hev.symm.trans (((ringedToposCotangentSimplicialMap_exists a (𝟙 B) g d comm).choose_spec.1
    0 U U pt (MvPolynomial.X s)).trans ?_)
  dsimp only
  rw [ha, hb]
  apply congrArg (cotangentSheafGenerator (𝟙 B) 0 U)
  apply (RingEquiv.symm_apply_eq _).mpr
  rw [stageEquiv_one_X, stageEquiv_one_X, TauCeti.PolynomialResolution.map_stage_succ,
    RingHom.comp_apply]
  let τ := TauCeti.PolynomialResolution.map
    (B := @CommAlgCat.of _ _ _ _ (a.hom.app (op U)).hom.toAlgebra)
    (C := @CommAlgCat.of _ _ _ _ ((𝟙 B : B ⟶ B).hom.app (op U)).hom.toAlgebra)
    (a.hom.app (op U)).hom (RingHom.id _)
  change MvPolynomial.map (a.hom.app (op U)).hom (MvPolynomial.rename (τ 0) (MvPolynomial.X s)) = _
  rw [MvPolynomial.rename_X, MvPolynomial.map_X]
  unfold τ
  rw [TauCeti.PolynomialResolution.map_stage_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The normalized cochain transfer over the identity preserves every degree-zero variable. -/
theorem coneSpecialization_identityVariables (a : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] :
    let g := RingedToposMorphism.id B
    let d := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ a
    ∀ (comm : (ringedInverseImage g.geometric).map a ≫ g.structureMap = d ≫ 𝟙 B),
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B g).choose
    let E := (NatIso.mapHomologicalComplex (modulePullbackIdIso B) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let x := E.inv.app (cotangentCochainComplexOfSheafMap a) ≫
      cotangentTransferComplexMap a (𝟙 B) g d comm
    let gen := fun {P : Sheaf J CommRingCat.{w}} (c : P ⟶ B) (V : D) (s : B.obj.obj (op V)) =>
      let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap c)
      let e := K.extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
      e.inv.val.app (op V) (cotangentSheafGenerator c 0 V (MvPolynomial.X s))
    ∀ V s, (x.f 0).val.app (op V) (gen a V s) = gen (𝟙 B) V s := by
  intro g d comm
  let := (modulePullback_preserves_kflat_and_quasi_iso B B g).choose
  intro E x gen V s
  let j := (ringedToposCotangentSimplicialMap_exists a (𝟙 B) g d comm).choose ≫
    Functor.whiskerLeft (cotangentSimplicialModuleOfSheafMap (𝟙 B)) (moduleDirectImageIdIso B).hom
  let m := (ComplexShape.embeddingDownNat.extendFunctor _).map
    ((alternatingFaceMapComplex _).map j)
  have ht : cotangentTransferComplexMap a (𝟙 B) g d comm =
      E.hom.app (cotangentCochainComplexOfSheafMap a) ≫ m :=
    towerIdentityCochain a (𝟙 B) d comm
  have hx : x = m := by unfold x; rw [ht, Iso.inv_hom_id_app_assoc]
  let e := fun {P : Sheaf J CommRingCat.{w}} (c : P ⟶ B) =>
    ((alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap c)).extendXIso
      ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
  have hm : m.f 0 = (e a).hom ≫ j.app (op (SimplexCategory.mk 0)) ≫ (e (𝟙 B)).inv :=
    HomologicalComplex.extendMap_f ((alternatingFaceMapComplex _).map j)
      ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
  have he : (e a).inv ≫ x.f 0 = j.app (op (SimplexCategory.mk 0)) ≫ (e (𝟙 B)).inv := by
    rw [hx, hm, Iso.inv_hom_id_assoc]
  exact (congrArg (fun f => f.val.app (op V) (cotangentSheafGenerator a 0 V (MvPolynomial.X s)))
    he).trans (congrArg ((e (𝟙 B)).inv.val.app (op V))
      (coneSpecialization_identitySimplicialVariable a comm V s))
end HodgeAtoms.Stack
