module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

/-!
# Endomorphisms of the derived tensor unit acting on modules in degree zero

An endomorphism `t` of the structure sheaf acts on a module `N` by multiplication. On `N` placed in
degree zero in the derived category, the corresponding endomorphism of the derived tensor unit acts
by the same multiplication, placed in degree zero.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

/-- The action of an endomorphism of the unit can be computed after a monoidal functor `L`, on any
object isomorphic to a value of `L`. -/
theorem unit_action_eq_of_iso {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal] (s₀ : 𝟙_ C ⟶ 𝟙_ C) (P : C)
    {M : D} (g : L.obj P ⟶ M) [IsIso g] (b : M ⟶ M)
    (hb : L.map ((λ_ P).inv ≫ (s₀ ▷ P) ≫ (λ_ P).hom) ≫ g = g ≫ b) (s : 𝟙_ D ⟶ 𝟙_ D)
    (hs : s = Functor.LaxMonoidal.ε L ≫ L.map s₀ ≫ Functor.OplaxMonoidal.η L) :
    (λ_ M).inv ≫ (s ▷ M) ≫ (λ_ M).hom = b := by
  rw [← cancel_epi g, ← hb, ← unit_action_naturality s g, map_unit_action, hs]

section Complexes

variable {A : Type*} [Category* A] [MonoidalCategory A] [Preadditive A] [HasZeroObject A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A, GradedObject.HasTensor X₁ X₂]
  [∀ X, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- On complexes concentrated in degree zero, an endomorphism of the unit acts as it does on the
object in degree zero. -/
private theorem cochain_unit_action_single (t : 𝟙_ A ⟶ 𝟙_ A) (N : A) :
    (λ_ ((single A (ComplexShape.up ℤ) 0).obj N)).inv ≫
        (((single A (ComplexShape.up ℤ) 0).map t :
          𝟙_ (CochainComplex A ℤ) ⟶ 𝟙_ (CochainComplex A ℤ)) ▷
            (single A (ComplexShape.up ℤ) 0).obj N) ≫
          (λ_ ((single A (ComplexShape.up ℤ) 0).obj N)).hom =
      (single A (ComplexShape.up ℤ) 0).map ((λ_ N).inv ≫ (t ▷ N) ≫ (λ_ N).hom) := by
  apply from_single_hom_ext
  rw [single_map_f_self]
  refine (cochain_unit_action_f t _ 0).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Iso.eq_comp_inv _).mpr ?_
  exact unit_action_naturality t (singleObjXSelf (ComplexShape.up ℤ) 0 N).hom

end Complexes

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] derived_monoidal_structure flatCochainLocalization

/-- An endomorphism `t` of the structure sheaf, seen as an endomorphism of the derived tensor unit,
acts on a module `N` in degree zero as the action of `t` on `N`, placed in degree zero. -/
@[blueprint "derived_unit_action_degree_zero"]
theorem derivedUnit_action_single {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (t : 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    (N : SheafOfModules.{u} (ringCatSheaf R)) :
    let ν : 𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (𝟙_ _) :=
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringCatSheaf R))).app
        (tensorUnit (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let N₀ := (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj N
    (λ_ N₀).inv ≫ ((ν.hom ≫ (DerivedCategory.singleFunctor _ 0).map t ≫ ν.inv) ▷ N₀) ≫
        (λ_ N₀).hom =
      (DerivedCategory.singleFunctor _ 0).map ((λ_ N).inv ≫ (t ▷ N) ≫ (λ_ N).hom) := by
  intro ν N₀
  letI := (SchemeFlatCochain.sourceData R).monoidal
  haveI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
  letI : (SchemeFlatCochain.localizationData R).functor.Monoidal :=
    SchemeFlatCochain.localizationMonoidal R
  obtain ⟨r⟩ := (FlatKResolution.exists R).1
    ((single (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj N)
  let P : (SchemeFlatCochain.sourceData R).flatKFlat.FullSubcategory :=
    ⟨r.P, r.kFlat, r.flat_terms⟩
  let s₀ : 𝟙_ (SchemeFlatCochain.sourceData R).flatKFlat.FullSubcategory ⟶ 𝟙_ _ :=
    ObjectProperty.homMk
      ((single (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).map t)
  let q := HomotopyCategory.quotient (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let κ := DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringCatSheaf R))
  haveI : QuasiIso r.toK := r.quasi_iso
  let g : (SchemeFlatCochain.localizationData R).functor.obj P ⟶ N₀ :=
    κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK
  haveI : IsIso g := inferInstanceAs (IsIso (κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK))
  refine unit_action_eq_of_iso (SchemeFlatCochain.localizationData R).functor s₀ P g _ ?_ _ ?_
  · change DerivedCategory.Qh.map (q.map ((λ_ r.P).inv ≫
        (((single _ (ComplexShape.up ℤ) 0).map t : 𝟙_ (CochainComplex _ ℤ) ⟶ 𝟙_ _) ▷ r.P) ≫
          (λ_ r.P).hom)) ≫ κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK =
      (κ.hom.app r.P ≫ DerivedCategory.Q.map r.toK) ≫
        DerivedCategory.Q.map ((single _ (ComplexShape.up ℤ) 0).map
          ((λ_ N).inv ≫ (t ▷ N) ≫ (λ_ N).hom))
    rw [← cochain_unit_action_single, Category.assoc]
    refine Eq.trans (κ.hom.naturality_assoc ((λ_ r.P).inv ≫
      (((single _ (ComplexShape.up ℤ) 0).map t : 𝟙_ (CochainComplex _ ℤ) ⟶ 𝟙_ _) ▷ r.P) ≫
        (λ_ r.P).hom) (DerivedCategory.Q.map r.toK)) ?_
    refine congrArg (κ.hom.app r.P ≫ ·) ?_
    exact (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (unit_action_naturality _ r.toK)).trans
        (DerivedCategory.Q.map_comp _ _))
  · change ν.hom ≫ (DerivedCategory.singleFunctor _ 0).map t ≫ ν.inv =
      𝟙 _ ≫ DerivedCategory.Qh.map (q.map ((single _ (ComplexShape.up ℤ) 0).map t)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, ← Category.assoc, Iso.comp_inv_eq]
    exact (κ.hom.naturality ((single _ (ComplexShape.up ℤ) 0).map t)).symm

end HodgeAtoms
