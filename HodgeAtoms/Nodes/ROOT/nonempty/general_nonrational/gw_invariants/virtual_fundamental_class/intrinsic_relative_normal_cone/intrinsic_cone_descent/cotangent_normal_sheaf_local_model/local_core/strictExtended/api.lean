module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.strictProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
import StacksFrontier.Cotangent.PolynomialAlgebraSiteDifferentialsShriek
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option backward.isDefEq.respectTransparency false in
/-- A derived comparison of projections from a scalar extension of the
cotangent complex to degree zero already holds at the level of cochains. -/
theorem extendedCotangentProjection_strict {D D' : Type w} [SmallCategory D] [SmallCategory D']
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
    ∀ {G : CochainComplex (SheafOfModules.{w} (ringCatSheaf C)) ℤ}
      {X' G' : CochainComplex (SheafOfModules.{w} (ringCatSheaf C')) ℤ} [G'.IsStrictlyGE 0]
      (p : X ⟶ G) (p' : X' ⟶ G') (x : P.obj X ⟶ X') (z : P.obj G ⟶ G'),
    L.map (DerivedCategory.Q.map p) ≫ τ.app G ≫ DerivedCategory.Q.map z =
      τ.app X ≫ DerivedCategory.Q.map x ≫ DerivedCategory.Q.map p' →
    P.map p ≫ z = x ≫ p' := by
  intro F W
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
  let : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
  intro L₀ X P L τ G X' G' hG p p' x z he
  have hl : L₀.IsStrictlyLE 0 := by
    unfold L₀ cotangentCochainComplexOfSheafMap
    infer_instance
  have hx : CochainComplex.IsStrictlyLE (P.obj X) 0 := Stacks.isStrictlyLE_mapHomologicalComplex W X 0
    (Stacks.isStrictlyLE_mapHomologicalComplex F L₀ 0 hl)
  obtain ⟨h, hk⟩ := cotangentCochainComplexOfSheafMap_flat α
  have hK := ((modulePullback_preserves_kflat_and_quasi_iso B C i).choose_spec.1 L₀ L₀ h h hk hk).1
  have ht : IsIso (τ.app X) := by
    apply isIso_pullbackCochainComparison_of_flat C C' g X _ hK
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map i.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf C)
    let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    let : (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    exact fun n => (modulePullback_preserves_flat B C i).1 _ (h n)
  exact smoothProjection_siteChange P L τ p p' x z he
end HodgeAtoms.Stack.CotangentLocal
