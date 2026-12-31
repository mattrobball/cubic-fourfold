module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback derivedPushforwardCompIso derivedAdjunction pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- The structure sheaf comparison of the affine Koszul condition is `affineDirectImageUnit` for the
quotient map. -/
theorem isSchemeAffineKoszulEta_eq_unit {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    isSchemeAffineKoszulEta r = affineDirectImageUnit
      (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) (-1)
      (ModuleCat.of _ (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) :=
  (rfl)

/-- The map of sheaves of the affine Koszul condition is `tildeDerivedMap`. -/
theorem isSchemeAffineKoszulModelMap_eq_tilde (A : Type u) [CommRing A] {c : ℕ} (r : Fin c → A)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)) :
    isSchemeAffineKoszulModelMap A r σ = tildeDerivedMap σ :=
  (rfl)

/-- `tildeSelfULift` is the isomorphism of sheaves of the isomorphism of modules. -/
theorem tildeSelfULift_eq (B : Type u) [CommRing B] :
    tildeSelfULift B = (tilde.functor (CommRingCat.of B)).mapIso
      (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm :=
  (rfl)

/-- The map of `tildeSelfULift` is the map of sheaves of `x ↦ ULift.up x`. -/
theorem tildeSelfULift_hom_eq (B : Type u) [CommRing B] :
    (tildeSelfULift B).hom = (tilde.functor (CommRingCat.of B)).map
      (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv :=
  (rfl)

/-- The map of sheaves of a composite is the composite of the maps of sheaves. -/
theorem tildeDerivedMap_comp {A : Type u} [CommRing A] {M N K : ModuleCat.{u} A} {a b c : ℤ}
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N)
    (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) c).obj K) :
    tildeDerivedMap (σ ≫ τ) = tildeDerivedMap σ ≫ tildeDerivedMap τ := by
  simp only [tildeDerivedMap, CategoryTheory.Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app_assoc]

/-- The map of sheaves of a map of modules placed in one degree. -/
theorem tildeDerivedMap_single {A : Type u} [CommRing A] {M N : ModuleCat.{u} A} (a : ℤ)
    (f : M ⟶ N) :
    tildeDerivedMap ((DerivedCategory.singleFunctor (ModuleCat.{u} A) a).map f) =
      (D[Spec (CommRingCat.of A), a]).map ((tilde.functor (CommRingCat.of A)).map f) := by
  let F := tilde.functor (CommRingCat.of A)
  letI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  letI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  letI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  letI : Limits.PreservesFiniteColimits F := inferInstance
  have h := (F.mapDerivedCategorySingleFunctor a).hom.naturality f
  have h' := congrArg (fun k => (F.mapDerivedCategorySingleFunctor a).inv.app M ≫ k) h
  exact h'.trans (Iso.inv_hom_id_app_assoc (F.mapDerivedCategorySingleFunctor a) M _)

/-- An exact functor applied to a map of modules placed in one degree. -/
theorem restrictScalars_mapDerived_single_comp {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {M N K : ModuleCat.{u} B} {m n : ℤ} (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N) (f : N ⟶ K) :
    ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor m).inv.app M ≫
        (ModuleCat.restrictScalars φ).mapDerivedCategory.map
          (σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B) n).map f) ≫
          ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor n).hom.app K =
      ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor m).inv.app M ≫
        (ModuleCat.restrictScalars φ).mapDerivedCategory.map σ ≫
          ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor n).hom.app N ≫
            (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).map
              ((ModuleCat.restrictScalars φ).map f) := by
  have h := ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor n).hom.naturality f
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  exact congrArg (fun k => _ ≫ _ ≫ k) h

end HodgeAtoms
