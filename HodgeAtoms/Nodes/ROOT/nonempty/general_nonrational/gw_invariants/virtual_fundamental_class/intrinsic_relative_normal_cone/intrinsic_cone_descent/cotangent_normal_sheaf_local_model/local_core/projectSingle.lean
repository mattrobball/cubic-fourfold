module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.strictExtended.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option backward.isDefEq.respectTransparency false in
/-- A comparison of derived projections to single objects gives a strict
comparison with prescribed component in degree zero. -/
theorem cochainProjection_of_derived {D D' : Type w} [SmallCategory D] [SmallCategory D']
    {J : GrothendieckTopology D} {K : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}} {C' : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C'))]
    (α : A ⟶ B) (i : RingedToposMorphism B C) (g : RingedToposMorphism C C') :
    let F := modulePullback B C i
    let W := modulePullback C C' g
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    letI : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
    let L₀ := cotangentCochainComplexOfSheafMap α
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L₀
    let P := W.mapHomologicalComplex (ComplexShape.up ℤ)
    let L := ringedToposTotalLeftPullback C C' g
    let τ := ringedToposPullbackCochainComparison C C' g
    let S := CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf C)) 0
    let S' := CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf C')) 0
    ∀ {G : SheafOfModules.{w} (ringCatSheaf C)}
      {G' : SheafOfModules.{w} (ringCatSheaf C')}
      {X' : CochainComplex (SheafOfModules.{w} (ringCatSheaf C')) ℤ}
      (p : X ⟶ S.obj G) (p' : X' ⟶ S'.obj G') (x : P.obj X ⟶ X') (k : W.obj G ⟶ G'),
    L.map (DerivedCategory.Q.map p) ≫ ringedToposSinglePullbackComparison g 0 G ≫
      (DerivedCategory.singleFunctor _ 0).map k =
      τ.app X ≫ DerivedCategory.Q.map x ≫ DerivedCategory.Q.map p' →
    ∃ z : P.obj (S.obj G) ⟶ S'.obj G', P.map p ≫ z = x ≫ p' ∧
      W.map (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫ z.f 0 =
        k ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G').inv := by
  intro F W
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
  let : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
  intro L₀ X P L τ S S' G G' X' p p' x k he
  let z := (singleMapHomologicalComplex W (ComplexShape.up ℤ) 0).hom.app G ≫ S'.map k
  refine ⟨z, ?_, ?_⟩
  · refine extendedCotangentProjection_strict α i g p p' x z ?_
    rw [ringedToposSinglePullbackComparison_eq_comp, Category.assoc] at he
    unfold z
    rw [Functor.map_comp]
    exact he
  · dsimp only [z, S', CochainComplex.singleFunctor]
    rw [HomologicalComplex.comp_f, singleMapHomologicalComplex_hom_app_self, single_map_f_self,
      Category.assoc, Iso.inv_hom_id_assoc, ← W.map_comp_assoc, Iso.inv_hom_id, W.map_id,
      Category.id_comp]
end HodgeAtoms.Stack.CotangentLocal
