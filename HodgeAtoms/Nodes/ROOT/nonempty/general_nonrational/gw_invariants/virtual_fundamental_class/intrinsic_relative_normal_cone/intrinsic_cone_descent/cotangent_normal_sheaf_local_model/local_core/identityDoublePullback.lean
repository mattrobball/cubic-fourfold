module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
universe u
set_option backward.isDefEq.respectTransparency false

theorem identityDoubleMap {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    {F G : C ⥤ C} [F.Additive] [G.Additive] (e : F ≅ G) (r : G ≅ 𝟭 C)
    (a : Arrow C) (n : ℤ) :
    let L := (cochainDoubleFunctor C n).obj a
    let m := e ≪≫ r
    let k : F.mapArrow.obj a ⟶ a :=
      Arrow.homMk (m.hom.app a.left) (m.hom.app a.right) (m.hom.naturality a.hom).symm
    (cochainDoubleFunctorMapComplexIso F n).inv.app a ≫ (cochainDoubleFunctor C n).map k =
      (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.app L ≫
        (NatIso.mapHomologicalComplex r (ComplexShape.up ℤ)).hom.app L ≫
        (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app L := by
  intro L m k
  rw [← cancel_epi ((cochainDoubleFunctorMapComplexIso F n).hom.app a),
    Iso.hom_inv_id_app_assoc]
  let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  have hid (j : ℤ) :
      ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.app L).f j ≫
        ((NatIso.mapHomologicalComplex r (ComplexShape.up ℤ)).hom.app L).f j ≫
        ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app L).f j =
        m.hom.app (L.X j) := by
    change e.hom.app (L.X j) ≫ r.hom.app (L.X j) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  apply HomologicalComplex.from_double_hom_ext (hi₀₁ := h)
  · simp only [HomologicalComplex.comp_f, (cochainDoubleFunctorMapComplexIso_spec F n a).1,
      cochainDoubleFunctor_map_f0, Category.assoc, hid]
    exact congrArg (fun t => (HomologicalComplex.doubleXIso₀ (F.map a.hom) h).hom ≫ t)
      (m.hom.naturality (HomologicalComplex.doubleXIso₀ a.hom h).inv).symm
  · simp only [HomologicalComplex.comp_f, (cochainDoubleFunctorMapComplexIso_spec F n a).2,
      cochainDoubleFunctor_map_f1, Category.assoc, hid]
    exact congrArg (fun t => (HomologicalComplex.doubleXIso₁ (F.map a.hom) h (by omega)).hom ≫ t)
      (m.hom.naturality (HomologicalComplex.doubleXIso₁ a.hom h (by omega)).inv).symm

theorem identityDoublePullback (U : StackInGroupoids.{u}) (hU : IsDeligneMumford U)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))]
    {K M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))}
    (d : K ⟶ M) :
    let R := structureSheafCommRing U.toSchPseudofunctor
    let w := inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU
    let W := modulePullback R R w
    letI : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso R R w).choose
    let m := modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso U hU) ≪≫ modulePullbackIdIso R
    let k : W.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d :=
      Arrow.homMk (m.hom.app K) (m.hom.app M) (m.hom.naturality d).symm
    let L := (cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)
    (ringedToposPullbackCochainComparison R R w).app L ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W (-1)).inv.app
        (Arrow.mk d) ≫ (cochainDoubleFunctor _ (-1)).map k) =
      (dmDerivedPullbackIdentityIso U hU).hom.app (DerivedCategory.Q.obj L) := by
  intro R w W m k L
  let h₁ := modulePullback_preserves_kflat_and_quasi_iso R R w
  let h₂ := modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)
  let := h₁.choose
  let := h₂.choose
  let := h₁.choose_spec.2
  let := h₂.choose_spec.2
  have he := congrArg (fun i => i.hom.app (DerivedCategory.Q.obj L))
    (dmDerivedPullbackIdentityIso_eq hU)
  refine Eq.trans ?_ (he.trans (ringedToposPullbackCochainComparison_two_identity R w
    (etaleRingedToposIdentityIso U hU) L)).symm
  rw [← DerivedCategory.Q.map_comp]
  exact congrArg (fun t => (ringedToposPullbackCochainComparison R R w).app L ≫
    DerivedCategory.Q.map t) (identityDoubleMap (modulePullbackTwoIso.{u+1}
      (etaleRingedToposIdentityIso U hU)) (modulePullbackIdIso R) (Arrow.mk d) (-1))
end HodgeAtoms.Stack.CotangentLocal
