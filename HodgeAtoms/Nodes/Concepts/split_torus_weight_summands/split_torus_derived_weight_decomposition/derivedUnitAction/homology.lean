module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.degree_zero
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.derived_unit_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization

/-- A morphism of short complexes whose middle component is a unit action induces the unit action
on homology. -/
private theorem shortComplex_homologyMap_unitAction {A : Type*} [Category* A] [MonoidalCategory A]
    [Abelian A] (σ : 𝟙_ A ⟶ 𝟙_ A) (S : ShortComplex A) (φ : S ⟶ S)
    (h₂ : φ.τ₂ = (λ_ (S.X₂)).inv ≫ (σ ▷ (S.X₂)) ≫ (λ_ (S.X₂)).hom) :
    ShortComplex.homologyMap φ = (λ_ (S.homology)).inv ≫ (σ ▷ (S.homology)) ≫ (λ_ (S.homology)).hom := by
  have hc : ShortComplex.cyclesMap φ = (λ_ (S.cycles)).inv ≫ (σ ▷ (S.cycles)) ≫ (λ_ (S.cycles)).hom := by
    rw [← cancel_mono S.iCycles, ShortComplex.cyclesMap_i, h₂]
    exact (unit_action_naturality σ S.iCycles).symm
  rw [← cancel_epi S.homologyπ, ShortComplex.homologyπ_naturality, hc]
  exact unit_action_naturality σ S.homologyπ

/-- On a cochain complex, the derived unit action is represented by any cochain map acting by the
unit endomorphism in every degree. -/
theorem derivedUnitAction_Q_obj {Z : StackInGroupoids.{u}}
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (D : CochainComplex (DifferentialStackModules Z) ℤ) (c : D ⟶ D)
    (hc : ∀ n, c.f n = (λ_ (D.X n)).inv ≫ (σ ▷ (D.X n)) ≫ (λ_ (D.X n)).hom) :
    derivedUnitAction σ (DerivedCategory.Q.obj D) = DerivedCategory.Q.map c := by
  let RZ := structureSheafCommRing Z.toSchPseudofunctor
  letI := (SchemeFlatCochain.sourceData RZ).monoidal
  haveI : (SchemeFlatCochain.sourceData RZ).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure RZ
  letI : (SchemeFlatCochain.localizationData RZ).functor.Monoidal :=
    SchemeFlatCochain.localizationMonoidal RZ
  obtain ⟨r⟩ := (FlatKResolution.exists RZ).1 D
  let P : (SchemeFlatCochain.sourceData RZ).flatKFlat.FullSubcategory :=
    ⟨r.P, r.kFlat, r.flat_terms⟩
  let s₀ : 𝟙_ (SchemeFlatCochain.sourceData RZ).flatKFlat.FullSubcategory ⟶ 𝟙_ _ :=
    ObjectProperty.homMk ((HomologicalComplex.single (DifferentialStackModules Z)
      (ComplexShape.up ℤ) 0).map σ)
  let q := HomotopyCategory.quotient (DifferentialStackModules Z) (ComplexShape.up ℤ)
  let κ := DerivedCategory.quotientCompQhIso (DifferentialStackModules Z)
  let ν := κ.app (HomologicalComplex.tensorUnit (DifferentialStackModules Z) (ComplexShape.up ℤ))
  haveI : QuasiIso r.toK := r.quasi_iso
  let g : (SchemeFlatCochain.localizationData RZ).functor.obj P ⟶ DerivedCategory.Q.obj D :=
    κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK
  haveI : IsIso g := inferInstanceAs (IsIso (κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK))
  have hcochain : (λ_ D).inv ≫ (((HomologicalComplex.single (DifferentialStackModules Z)
        (ComplexShape.up ℤ) 0).map σ : 𝟙_ (CochainComplex (DifferentialStackModules Z) ℤ) ⟶ 𝟙_ _)
          ▷ D) ≫ (λ_ D).hom = c := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [hc]
    exact cochain_unit_action_f σ D n
  rw [derivedUnitAction_def,
    unit_conj_eq (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z) ν]
  refine unit_action_eq_of_iso (SchemeFlatCochain.localizationData RZ).functor s₀ P g _ ?_ _ ?_
  · change DerivedCategory.Qh.map (q.map ((λ_ r.P).inv ≫
        (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map σ :
          𝟙_ (CochainComplex _ ℤ) ⟶ 𝟙_ _) ▷ r.P) ≫ (λ_ r.P).hom)) ≫
          κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK =
      (κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK) ≫ DerivedCategory.Q.map c
    rw [← hcochain, Category.assoc]
    refine Eq.trans (κ.hom.naturality_assoc _ (DerivedCategory.Q.map r.toK)) ?_
    refine congrArg (κ.hom.app r.P ≫ ·) ?_
    exact (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (unit_action_naturality _ r.toK)).trans
        (DerivedCategory.Q.map_comp _ _))
  · change ν.hom ≫ (DerivedCategory.singleFunctor _ 0).map σ ≫ ν.inv =
      𝟙 _ ≫ DerivedCategory.Qh.map (q.map ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map σ)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, ← Category.assoc, Iso.comp_inv_eq]
    exact (κ.hom.naturality ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map σ)).symm

/-- On cohomology sheaves, the derived unit action is the unit action. -/
theorem homologyFunctor_map_derivedUnitAction {Z : StackInGroupoids.{u}}
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (M : DerivedCategory.{u + 1} (DifferentialStackModules Z)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (DifferentialStackModules Z) n).map
        (derivedUnitAction σ M) =
      (λ_ ((DerivedCategory.homologyFunctor (DifferentialStackModules Z) n).obj M)).inv ≫
        (σ ▷ (DerivedCategory.homologyFunctor (DifferentialStackModules Z) n).obj M) ≫
        (λ_ ((DerivedCategory.homologyFunctor (DifferentialStackModules Z) n).obj M)).hom := by
  let F := DerivedCategory.homologyFunctor (DifferentialStackModules Z) n
  suffices h : ∀ D : CochainComplex (DifferentialStackModules Z) ℤ,
      F.map (derivedUnitAction σ (DerivedCategory.Q.obj D)) =
        (λ_ (F.obj (DerivedCategory.Q.obj D))).inv ≫ (σ ▷ (F.obj (DerivedCategory.Q.obj D))) ≫ (λ_ (F.obj (DerivedCategory.Q.obj D))).hom by
    let e := DerivedCategory.Q.objObjPreimageIso M
    change F.map (derivedUnitAction σ M) = (λ_ (F.obj M)).inv ≫ (σ ▷ (F.obj M)) ≫ (λ_ (F.obj M)).hom
    rw [← cancel_epi (F.map e.hom), ← F.map_comp, ← derivedUnitAction_naturality (σ := σ) e.hom,
      F.map_comp, h]
    exact unit_action_naturality σ (F.map e.hom)
  intro D
  let c : D ⟶ D :=
    { f := fun i => (λ_ (D.X i)).inv ≫ (σ ▷ (D.X i)) ≫ (λ_ (D.X i)).hom
      comm' := fun i j _ => unit_action_naturality σ (D.d i j) }
  rw [derivedUnitAction_Q_obj σ D c (fun _ => rfl)]
  let κ := DerivedCategory.homologyFunctorFactors (DifferentialStackModules Z) n
  have hc : HomologicalComplex.homologyMap c n = (λ_ (D.homology n)).inv ≫ (σ ▷ (D.homology n)) ≫ (λ_ (D.homology n)).hom :=
    shortComplex_homologyMap_unitAction σ (D.sc n)
      ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) n).map c) rfl
  rw [← cancel_mono (κ.hom.app D), DerivedCategory.homologyFunctorFactors_hom_naturality, hc]
  exact (unit_action_naturality σ (κ.hom.app D)).symm

end HodgeAtoms
