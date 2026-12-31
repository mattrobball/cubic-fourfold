module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.id
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_kflat_quasi_iso

/-!
# The cotangent complex is adapted to module pullback

The terms of the polynomial cotangent complex are flat and the complex is K-flat, for every map of
sheaves of rings. So the comparison of the derived with the ordinary module pullback is an
isomorphism on it.
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

/-- Every sheaf of modules over a sheaf of rings in which `1 = 0` is zero. -/
private theorem isZero_of_one_eq_zero {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (h : ∀ U, (1 : R.obj.obj U) = 0) (M : SheafOfModules.{w} R)
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h₁ : ∀ y : M.val.obj U, y = 0 := fun y => by
    rw [← one_smul (R.obj.obj U) y, h U, zero_smul]
  exact (h₁ _).trans (h₁ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent complex of a map of sheaves of rings has flat terms and is K-flat. -/
theorem cotangentCochainComplexOfSheafMap_flat {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) :
    (∀ i : ℤ, Flat B ((cotangentCochainComplexOfSheafMap.{w} φ).X i)) ∧
      CochainComplex.IsKFlat (cotangentCochainComplexOfSheafMap.{w} φ) := by
  let Z : Sheaf J CommRingCat.{w} :=
    ⟨(Functor.const _).obj (CommRingCat.of PUnit.{w + 1}),
      Presheaf.isSheaf_of_isTerminal J CommRingCat.punitIsTerminal⟩
  let toZ : ∀ X : Sheaf J CommRingCat.{w}, X ⟶ Z := fun X =>
    ⟨{ app := fun U => CommRingCat.punitIsTerminal.from _
       naturality := fun _ _ _ => CommRingCat.punitIsTerminal.hom_ext _ _ }⟩
  have hZ : ∀ (X : Sheaf J CommRingCat.{w}) (p q : X ⟶ Z), p = q := fun X p q => by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact CommRingCat.punitIsTerminal.hom_ext _ _
  let g : RingedToposMorphism B Z := ⟨GeometricMorphism.id J, toZ _⟩
  let a : (ringedInverseImage g.geometric).obj A ⟶ Z := toZ _
  have comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ 𝟙 Z := hZ _ _ _
  let : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B)) :=
    Stacks.SheafOfModules.hasDerivedCategory _
  let : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Z)) :=
    Stacks.SheafOfModules.hasDerivedCategory _
  have h0 : ∀ M : SheafOfModules.{w} (ringCatSheaf Z), IsZero M := fun M =>
    isZero_of_one_eq_zero (fun U => Subsingleton.elim (α := PUnit.{w + 1}) _ _) M
  have hiso : ∀ {X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf Z)) ℤ} (f : X ⟶ Y),
      QuasiIso f := fun {X Y} f => by
    have : IsIso f := by
      have : ∀ i, IsIso (f.f i) := fun i =>
        ⟨0, (h0 _).eq_of_src _ _, (h0 _).eq_of_src _ _⟩
      exact HomologicalComplex.Hom.isIso_of_components f
    infer_instance
  have h := isIso_ringedToposCotangentMap_of_quasiIso φ (𝟙 Z) g a comm (hiso _)
  exact ⟨h.1, h.2.1⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the derived with the ordinary module pullback is an isomorphism on a K-flat
complex with flat terms. -/
theorem isIso_pullbackCochainComparison_of_flat {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (B : Sheaf J CommRingCat.{w}) (B' : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism B B')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (K₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ)
    (hFlat : ∀ i, Flat B (K₀.X i)) (hK : CochainComplex.IsKFlat K₀) :
    IsIso ((ringedToposPullbackCochainComparison B B' g).app K₀) := by
  let F := modulePullback B B' g
  let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
  have : F.Additive := H.choose
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)
  have : G.HasLeftDerivedFunctor W := H.choose_spec.2
  have hcounit : IsIso ((G.totalLeftDerivedCounit DerivedCategory.Qh W).app
      ((HomotopyCategory.quotient _ _).obj K₀)) := by
    let PR : ObjectProperty (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf B))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat B (X.as.X n)
    let PcR := PR.inverseImage (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
    let Xc : PcR.FullSubcategory := ⟨K₀, ⟨hK, hFlat⟩⟩
    have : IsIso (totalLeftPullbackFlatKFlatComparison B B' g) :=
      totalLeftPullbackFlatKFlatComparisonIsIso B B' g
    have hcomp : IsIso ((totalLeftPullbackFlatKFlatComparison B B' g).app Xc) := inferInstance
    rw [totalLeftPullbackFlatKFlatComparison_app B B' g Xc] at hcomp
    have : IsIso (((G.totalLeftDerivedCounit DerivedCategory.Qh W).app
        ((HomotopyCategory.quotient _ _).obj K₀)) ≫
        DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K₀)) := hcomp
    have : IsIso (DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K₀)) := inferInstance
    exact IsIso.of_isIso_comp_right
      ((G.totalLeftDerivedCounit DerivedCategory.Qh W).app ((HomotopyCategory.quotient _ _).obj K₀))
      (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K₀))
  rw [ringedToposPullbackCochainComparison_app]
  have : IsIso ((G.totalLeftDerivedCounit DerivedCategory.Qh W).app
      ((HomotopyCategory.quotient _ _).obj K₀)) := hcounit
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the derived with the ordinary module pullback is an isomorphism on the
cotangent complex. -/
theorem isIso_pullbackCochainComparison_cotangent {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}} (φ : A ⟶ B)
    (g : RingedToposMorphism B B')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    IsIso ((ringedToposPullbackCochainComparison B B' g).app
      (cotangentCochainComplexOfSheafMap.{w} φ)) :=
  isIso_pullbackCochainComparison_of_flat B B' g _ (cotangentCochainComplexOfSheafMap_flat φ).1
    (cotangentCochainComplexOfSheafMap_flat φ).2

end HodgeAtoms.Stack
