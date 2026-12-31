module
import TauCeti.AlgebraicGeometry.RelativeSpec.Contraction
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_embedding
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_arrow_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_pullback
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u

theorem regularSpecialization_pointCorrection {C W Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom C W) (t : StackInGroupoids.Hom W Y)
    (μ : map q ⋙ map t ⟶ map q ⋙ map t) (hμ : ∀ x, (μ.app x).base = 𝟙 _)
    {U T : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) W}
    {c : StackInGroupoids.Hom (schemeStack i.normalCone) C}
    (a : (map q).obj (schemePointObject c) ⟶ schemePointObject j)
    (ha : a.base = i.normalConeToBase)
    (y : W.toSchPseudofunctor.CoGrothendieck) (r : y ⟶ schemePointObject j) :
    ∃ θ : (map t).obj y ⟶ (map t).obj y, θ.base = 𝟙 _ ∧
      ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (φ : y ⟶ w)
        (γ : (map t).obj w ⟶ (map t).obj w),
        (∀ (x : C.toSchPseudofunctor.CoGrothendieck) (s : (map q).obj x ⟶ w),
          μ.app x ≫ (map t).map s = (map t).map s ≫ γ) →
        θ ≫ (map t).map φ = (map t).map φ ≫ γ := by
  let z : Over.mk (𝟙 U) ⟶ Over.mk i.normalConeToBase :=
    CartesianMonoidalCategory.toUnit _ ≫ gradedRelativeSpecVertex i.normalConeAlgebra
  have hz : z.left ≫ i.normalConeToBase = 𝟙 U := Over.w z
  let k : y.base ⟶ i.normalCone := r.base ≫ z.left
  let x := domainCartesianLift (schemePointObject c).fiber k
  let l : x ⟶ schemePointObject c := cartesianLift (schemePointObject c).fiber k
  have hl : (show y.base ⟶ U from l.base ≫ a.base) = r.base := by
    change (r.base ≫ z.left) ≫ a.base = _
    rw [ha]
    let r₀ : y.base ⟶ U := r.base
    let z₀ : U ⟶ i.normalCone := z.left
    exact (Category.assoc r₀ z₀ i.normalConeToBase).trans
      ((congrArg (r₀ ≫ ·) hz).trans (Category.comp_id _))
  obtain ⟨s,hs,_⟩ := StackBigFlatSite.factor_over W.toSchPseudofunctor W.isGroupoid
    ((map q).map l ≫ a) r (𝟙 y.base) ((Category.id_comp _).trans hl.symm)
  have hi : IsIso s := by
    obtain ⟨b,hb⟩ := exists_ι_map_of_base_eq_id s hs
    have := W.isGroupoid y.base
    rw [← hb]
    exact (ι W.toSchPseudofunctor y.base).map_isIso b
  let θ := inv ((map t).map s) ≫ μ.app x ≫ (map t).map s
  have eq : (map t).map s ≫ θ = μ.app x ≫ (map t).map s :=
    IsIso.hom_inv_id_assoc _ _
  refine ⟨θ,?_,?_⟩
  · have he : s.base ≫ θ.base = (μ.app x).base ≫ s.base :=
      congrArg (fun f => f.base) eq
    rw [hs,hμ] at he
    change 𝟙 y.base ≫ θ.base = 𝟙 y.base ≫ 𝟙 y.base at he
    exact (cancel_epi (𝟙 y.base)).mp he
  intro w φ γ h
  apply (cancel_epi ((map t).map s)).mp
  rw [← Category.assoc,eq,Category.assoc,← Functor.map_comp,h,Functor.map_comp,Category.assoc]
end HodgeAtoms.Stack
