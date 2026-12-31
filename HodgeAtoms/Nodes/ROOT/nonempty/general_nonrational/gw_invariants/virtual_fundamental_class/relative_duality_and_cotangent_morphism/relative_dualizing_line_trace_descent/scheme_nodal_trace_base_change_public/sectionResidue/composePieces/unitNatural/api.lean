module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

public section

open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The functor `tilde.functor` is additive. -/
noncomputable def tildeAdditive (A : Type u) [CommRing A] :
    (tilde.functor (CommRingCat.of A)).Additive :=
  ⟨fun {X Y} f g => tilde.map_add f g⟩

/-- Unfolding of `affineDirectImageUnit` in terms of the single-term comparison, the inverse of
the single-term comparison for direct image, and the right-derived pushforward unit. -/
theorem affineDirectImageUnit_eq {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (n : ℤ)
    (M : ModuleCat.{u} B) :
    affineDirectImageUnit φ n M =
      (DerivedCategory.singleFunctor (Scheme.Modules (Spec (CommRingCat.of A))) n).map
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom ≫
        (DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))).map
          (((HomologicalComplex.singleMapHomologicalComplex
            (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
            (ComplexShape.up ℤ) n).app
            ((tilde.functor (CommRingCat.of B)).obj M)).inv) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) n).obj
            ((tilde.functor (CommRingCat.of B)).obj M)) := by
  rfl

/-- Unfolding of `affineDirectImageUnit` with the single-term map and the direct-image comparison
combined into one map of cochain complexes. -/
theorem affineDirectImageUnit_eq_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (n : ℤ) (M : ModuleCat.{u} B) :
    affineDirectImageUnit φ n M =
      (DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))).map
        (((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
          (ComplexShape.up ℤ) n).map
            (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom) ≫
          ((HomologicalComplex.singleMapHomologicalComplex
            (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
            (ComplexShape.up ℤ) n).app
            ((tilde.functor (CommRingCat.of B)).obj M)).inv) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) n).obj
            ((tilde.functor (CommRingCat.of B)).obj M)) := by
  rw [affineDirectImageUnit_eq]
  have hsingle :
      (DerivedCategory.singleFunctor (Scheme.Modules (Spec (CommRingCat.of A))) n).map
        (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom =
      (DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))).map
        ((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
          (ComplexShape.up ℤ) n).map
            (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom) := rfl
  have hmap :
      (DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))).map
          ((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
            (ComplexShape.up ℤ) n).map
              (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom) ≫
        (DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))).map
          ((HomologicalComplex.singleMapHomologicalComplex
            (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
            (ComplexShape.up ℤ) n).app
            ((tilde.functor (CommRingCat.of B)).obj M)).inv =
      (DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))).map
        (((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
          (ComplexShape.up ℤ) n).map
            (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom) ≫
          ((HomologicalComplex.singleMapHomologicalComplex
            (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
            (ComplexShape.up ℤ) n).app
            ((tilde.functor (CommRingCat.of B)).obj M)).inv) :=
    (CategoryTheory.Functor.map_comp
      (DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))) _ _).symm
  rw [← Category.assoc, hsingle, hmap]

/-- The unfolding of `tildeDerivedMap` into the inverse single-term comparison at the source, the
derived sheaf map of `σ`, and the single-term comparison at the target. -/
theorem tildeDerivedMap_eq {A : Type u} [CommRing A] {M N : ModuleCat.{u} A} {a b : ℤ}
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N) :
    let F := tilde.functor (CommRingCat.of A)
    letI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
    letI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
    letI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
    letI : Limits.PreservesFiniteColimits F := inferInstance
    tildeDerivedMap σ =
      (F.mapDerivedCategorySingleFunctor a).inv.app M ≫
        (F.mapDerivedCategory.map σ) ≫ (F.mapDerivedCategorySingleFunctor b).hom.app N := by
  let F := tilde.functor (CommRingCat.of A)
  letI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  letI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  letI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  letI : Limits.PreservesFiniteColimits F := inferInstance
  rfl

end HodgeAtoms
