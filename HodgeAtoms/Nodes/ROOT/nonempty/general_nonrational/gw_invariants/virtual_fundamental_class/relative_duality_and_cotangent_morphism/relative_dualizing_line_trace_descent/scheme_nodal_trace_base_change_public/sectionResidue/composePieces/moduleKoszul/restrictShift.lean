module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.api
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleFunctorShift

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Transport of a map along two commutative squares of isomorphisms. -/
theorem iso_square_transport {D : Type*} [Category* D] {X X' Y Y' Z Z' W W' : D} (p : X ≅ Y)
    (m : Y ≅ Z) (n : X ≅ W) (s : W ≅ Z) (h : p.hom ≫ m.hom = n.hom ≫ s.hom) (p' : X' ≅ Y')
    (m' : Y' ≅ Z') (n' : X' ≅ W') (s' : W' ≅ Z') (h' : p'.hom ≫ m'.hom = n'.hom ≫ s'.hom)
    (x : X ⟶ X') :
    m.inv ≫ (p.inv ≫ x ≫ p'.hom) ≫ m'.hom = s.inv ≫ (n.inv ≫ x ≫ n'.hom) ≫ s'.hom := by
  have h1 : m.inv ≫ p.inv = s.inv ≫ n.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc,
      Iso.eq_comp_inv, h]
  simp only [Category.assoc]
  rw [h', reassoc_of% h1]

/-- The comparison of an exact functor with modules placed in one degree commutes with the shift. -/
theorem mapDerivedCategorySingleFunctor_shift {C₁ C₂ : Type*} [Category* C₁] [Abelian C₁]
    [Category* C₂] [Abelian C₂] (F : C₁ ⥤ C₂) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F] {a a' : ℤ} (ha : 1 + a' = a) (M : C₁) :
    (F.mapDerivedCategory.commShiftIso (1 : ℤ)).inv.app ((DerivedCategory.singleFunctor C₁ a).obj M) ≫
      F.mapDerivedCategory.map (((DerivedCategory.singleFunctors C₁).shiftIso 1 a' a ha).hom.app M) ≫
      (F.mapDerivedCategorySingleFunctor a').hom.app M =
    ((F.mapDerivedCategorySingleFunctor a).hom.app M)⟦(1 : ℤ)⟧' ≫
      ((DerivedCategory.singleFunctors C₂).shiftIso 1 a' a ha).hom.app (F.obj M) := by
  have hc := congrArg (fun t => NatTrans.app t M)
    ((Stacks.MapDerivedCategorySingleShift.mapDerivedCategorySingleFunctorsIso F).hom.comm 1 a' a ha)
  simp only [NatTrans.comp_app, SingleFunctors.postcomp_shiftIso_hom_app,
    Functor.whiskerRight_app, Stacks.MapDerivedCategorySingleShift.precomp_shiftIso_hom_app,
    Stacks.MapDerivedCategorySingleShift.mapDerivedCategorySingleFunctorsIso_hom_hom_app] at hc
  exact (Category.assoc _ _ _).symm.trans hc

/-- Restriction of scalars commutes with the shift by one of maps between modules in one degree. -/
theorem shiftedSingleMap_restrictScalars {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {M N : ModuleCat.{u} B} {a a' b b' : ℤ} (ha : 1 + a' = a) (hb : 1 + b' = b)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) b).obj N) :
    ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor a').inv.app M ≫
        (ModuleCat.restrictScalars φ).mapDerivedCategory.map (shiftedSingleMap ha hb σ) ≫
          ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor b').hom.app N =
      shiftedSingleMap ha hb
        (((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor a).inv.app M ≫
          (ModuleCat.restrictScalars φ).mapDerivedCategory.map σ ≫
            ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor b).hom.app N) := by
  let F := ModuleCat.restrictScalars.{u} φ
  let p := fun {a a' : ℤ} (ha : 1 + a' = a) (M : ModuleCat.{u} B) =>
    ((F.mapDerivedCategory.commShiftIso (1 : ℤ)).app ((DerivedCategory.singleFunctor _ a).obj M)).symm ≪≫
      F.mapDerivedCategory.mapIso (((DerivedCategory.singleFunctors _).shiftIso 1 a' a ha).app M)
  have hp : ∀ {a a' : ℤ} (ha : 1 + a' = a) (M : ModuleCat.{u} B),
      (p ha M).hom ≫ ((F.mapDerivedCategorySingleFunctor a').app M).hom =
        ((shiftFunctor _ (1 : ℤ)).mapIso ((F.mapDerivedCategorySingleFunctor a).app M)).hom ≫
          (((DerivedCategory.singleFunctors _).shiftIso 1 a' a ha).app (F.obj M)).hom :=
    fun ha M => (Category.assoc _ _ _).trans (mapDerivedCategorySingleFunctor_shift F ha M)
  have h := iso_square_transport _ _ _ _ (hp ha M) _ _ _ _ (hp hb N)
    ((F.mapDerivedCategory.map σ)⟦(1 : ℤ)⟧')
  have h1 : F.mapDerivedCategory.map (shiftedSingleMap ha hb σ) =
      (p ha M).inv ≫ (F.mapDerivedCategory.map σ)⟦(1 : ℤ)⟧' ≫ (p hb N).hom := by
    have n := (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.naturality σ
    simp only [Functor.comp_map] at n
    simp only [p, shiftedSingleMap_eq, CategoryTheory.Functor.map_comp, Iso.trans_inv, Iso.trans_hom,
      Iso.symm_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
      Category.assoc]
    rw [← reassoc_of% n, Iso.hom_inv_id_app_assoc]
  refine (congrArg (fun x => (F.mapDerivedCategorySingleFunctor a').inv.app M ≫ x ≫
    (F.mapDerivedCategorySingleFunctor b').hom.app N) h1).trans (h.trans ?_)
  rw [shiftedSingleMap_eq]
  simp only [CategoryTheory.Functor.map_comp, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv,
    Iso.app_hom]
  rfl

end HodgeAtoms
