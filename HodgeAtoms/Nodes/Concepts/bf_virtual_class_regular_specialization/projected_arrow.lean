module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_defect
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_projectedArrow
    {C₀ W Y' Z D₀ Y : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom C₀ Y') (t : StackInGroupoids.Hom W Y')
    (i : StackInGroupoids.Hom Y' Y) (hi : IsClosedImmersion i)
    (w : StackInGroupoids.Hom W Z) (g : StackInGroupoids.Hom Z Y)
    (v : StackInGroupoids.Hom C₀ D₀) (a₀ : StackInGroupoids.Hom D₀ Y)
    (B : map w ⋙ map g ≅ map t ⋙ map i)
    (V : map π ⋙ map i ≅ map v ⋙ map a₀)
    {c c₀ : C₀.toSchPseudofunctor.CoGrothendieck} {b j : W.toSchPseudofunctor.CoGrothendieck}
    {j₀ : Y'.toSchPseudofunctor.CoGrothendieck} {z : Z.toSchPseudofunctor.CoGrothendieck}
    {y : Y.toSchPseudofunctor.CoGrothendieck}
    (ξ : c ⟶ c₀) (α : b ⟶ j) (α₀ : (map π).obj c₀ ⟶ j₀)
    (β : (map w).obj j ⟶ z) (β₀ : (map i).obj j₀ ⟶ y)
    (mono : Mono β₀.base)
    (h : (map t).obj j ⟶ j₀) (k : (map g).obj z ⟶ y)
    (r : (map π).obj c ⟶ (map t).obj b)
    (F : (map a₀).obj ((map v).obj c) ⟶ (map g).obj ((map w).obj b))
    (l : (map a₀).obj ((map v).obj c₀) ⟶ y)
    (hr : (map i).map r = V.hom.app c ≫ F ≫ B.hom.app b)
    (hh : (map i).map h ≫ β₀ = B.inv.app j ≫ (map g).map β ≫ k)
    (ha : (map i).map α₀ ≫ β₀ = V.hom.app c₀ ≫ l)
    (hf : (map a₀).map ((map v).map ξ) ≫ l =
      F ≫ (map g).map ((map w).map α ≫ β) ≫ k) :
    (map π).map ξ ≫ α₀ = r ≫ (map t).map α ≫ h := by
  let := (isClosedImmersion_map_fullyFaithful i hi).2
  apply (map i).map_injective
  suffices ∀ f g : (map i).obj ((map π).obj c) ⟶ (map i).obj j₀,
      f ≫ β₀ = g ≫ β₀ → f = g by
    apply this
    have hn : (map i).map ((map π).map ξ) ≫ V.hom.app c₀ =
        V.hom.app c ≫ (map a₀).map ((map v).map ξ) := V.hom.naturality ξ
    have hn' : (map i).map ((map t).map α) ≫ B.inv.app j =
        B.inv.app b ≫ (map g).map ((map w).map α) := B.inv.naturality α
    rw [Functor.map_comp,Category.assoc,ha,← Category.assoc,hn,Category.assoc,hf,
      Functor.map_comp,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
      Category.assoc,hh,← Category.assoc _ (B.inv.app j),hn',hr]
    simp only [Category.assoc,Iso.hom_inv_id_app_assoc]
  intro f g eq
  exact eq_of_comp_eq_of_base_eq Y.toSchPseudofunctor Y.isGroupoid f g β₀
    ((cancel_mono β₀.base).mp (congrArg (fun a => a.base) eq)) eq
end HodgeAtoms.Stack
