module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_family
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_global
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_nowhere_vanishing_bridge
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The top global section of the pulled-back family `σ` at a test point `x`, transported
along the slice comparison isomorphism, is the section induced by `b` at the image point. -/
theorem pullback_section_top {P_X Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom Z P_X)
    (M L : StackFiniteLocallyFreeModule P_X)
    (b : ∀ z : P_X.toSchPseudofunctor.CoGrothendieck, (L.pullback z).obj ⟶ (M.pullback z).obj)
    (σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_pullback i
        (stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L))).carrier.val.obj
          (op x))
    (hσ_eq : ∀ x, σ x = ((stackFiniteLocallyFree_tensor M
        (stackFiniteLocallyFree_dual L)).pullbackIso
          ((Pseudofunctor.CoGrothendieck.map i).obj x)).inv.app
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map i).obj x))))
          ((((Scheme.Modules.pullbackId
              ((Pseudofunctor.CoGrothendieck.map i).obj x).base).inv.app
            ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback
              ((Pseudofunctor.CoGrothendieck.map i).obj x)).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b _))))))
    (x : Z.toSchPseudofunctor.CoGrothendieck) :
    ((Scheme.Modules.pullbackId x.base).hom.app
        ((stackFiniteLocallyFree_pullback i
          (stackFiniteLocallyFree_tensor M
            (stackFiniteLocallyFree_dual L))).pullback x).obj).val.app (op ⊤)
      (((stackFiniteLocallyFree_pullback i
          (stackFiniteLocallyFree_tensor M
            (stackFiniteLocallyFree_dual L))).pullbackIso x).hom.app
          (op (Over.mk (𝟙 x))) (σ x)) =
      (((M.pullback ((Pseudofunctor.CoGrothendieck.map i).obj x)) ⊗
          ((L.pullback ((Pseudofunctor.CoGrothendieck.map i).obj x)).dual)).obj.unitHomEquivTop
        (sectionOfFLFHom (b ((Pseudofunctor.CoGrothendieck.map i).obj x)))) := by
  set y := (Pseudofunctor.CoGrothendieck.map i).obj x
  have hcomp : ((stackFiniteLocallyFree_pullback i (stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L))).pullbackIso x).hom.app
        (op (Over.mk (𝟙 x))) =
      (((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullbackIso y).hom.app (op (Over.mk (𝟙 y)))) := by
    show (((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullbackIso y).hom.app
        (op (Over.mk ((Pseudofunctor.CoGrothendieck.map i).map (𝟙 x))))) =
      (((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullbackIso y).hom.app (op (Over.mk (𝟙 y))))
    congr 3
    exact (Pseudofunctor.CoGrothendieck.map i).map_id x
  have h1 : ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
        (((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
          ((((Scheme.Modules.pullbackId y.base).inv.app
              ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback y).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b y)))))) =
      (((Scheme.Modules.pullbackId y.base).inv.app
          ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback y).obj).val.app (op ⊤)
        (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b y)))) := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.app (op (Over.mk (𝟙 y))))
        (((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullbackIso y).inv_hom_id)) _
  have h2 : ((stackFiniteLocallyFree_pullback i (stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L))).pullbackIso x).hom.app
        (op (Over.mk (𝟙 x))) (σ x) =
      (((Scheme.Modules.pullbackId y.base).inv.app
          ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback y).obj).val.app (op ⊤)
        (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b y)))) := by
    rw [hσ_eq x, hcomp]
    exact h1
  rw [h2]
  have h3 : ((Scheme.Modules.pullbackId x.base).hom.app
        ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback y).obj).val.app (op ⊤)
      ((((Scheme.Modules.pullbackId y.base).inv.app
          ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback y).obj).val.app (op ⊤)
        (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b y))))) =
      (((M.pullback y) ⊗ ((L.pullback y).dual)).obj.unitHomEquivTop
        (sectionOfFLFHom (b y))) := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun ψ => ψ.val.app (op ⊤))
        (congrArg (fun φ => φ.app
          ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback y).obj)
          (Scheme.Modules.pullbackId y.base).inv_hom_id)) _
  exact h3

end HodgeAtoms.Stack
