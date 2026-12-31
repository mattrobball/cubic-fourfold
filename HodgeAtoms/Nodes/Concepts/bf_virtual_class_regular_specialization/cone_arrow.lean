module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.deformation_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_coneArrow {C C₀ D D₀ Z Y : StackInGroupoids.{u}}
    {ι : StackInGroupoids.Hom C D} {ι₀ : StackInGroupoids.Hom C₀ D₀}
    (hi : IsClosedImmersion ι₀) {e : StackInGroupoids.Hom C C₀}
    {f : StackInGroupoids.Hom D D₀} {p : StackInGroupoids.Hom D Z}
    {p₀ : StackInGroupoids.Hom D₀ Y} {g : StackInGroupoids.Hom Z Y}
    (M : map f ⋙ map p₀ ≅ map p ⋙ map g)
    {c : C.toSchPseudofunctor.CoGrothendieck} {d : D.toSchPseudofunctor.CoGrothendieck}
    {c₀ : C₀.toSchPseudofunctor.CoGrothendieck} {d₀ : D₀.toSchPseudofunctor.CoGrothendieck}
    {z : Z.toSchPseudofunctor.CoGrothendieck} {y : Y.toSchPseudofunctor.CoGrothendieck}
    (E : (map ι₀).obj ((map e).obj c) ⟶ (map f).obj ((map ι).obj c))
    (hE : E.base = 𝟙 c.base)
    (s : (map ι).obj c ⟶ d) (s₀ : (map ι₀).obj c₀ ⟶ d₀)
    (m : (map f).obj d ⟶ d₀) (r : c.base ⟶ c₀.base)
    (hr : r ≫ s₀.base = s.base ≫ m.base)
    (a : (map p).obj d ⟶ z) (a₀ : (map p₀).obj d₀ ⟶ y)
    (b : (map g).obj z ⟶ y)
    (hm : (map p₀).map m ≫ a₀ = M.hom.app d ≫ (map g).map a ≫ b) :
    ∃ ξ : (map e).obj c ⟶ c₀, ξ.base = r ∧
      (map ι₀).map ξ ≫ s₀ = E ≫ (map f).map s ≫ m ∧
      (map p₀).map ((map ι₀).map ξ) ≫ (map p₀).map s₀ ≫ a₀ =
        (map p₀).map E ≫ M.hom.app ((map ι).obj c) ≫
          (map g).map ((map p).map s ≫ a) ≫ b := by
  obtain ⟨u,hu,eu⟩ := StackBigFlatSite.factor_over D₀.toSchPseudofunctor D₀.isGroupoid
    (E ≫ (map f).map s ≫ m) s₀ r (by
      change r ≫ s₀.base = E.base ≫ s.base ≫ m.base
      rw [hr,hE]; exact (Category.id_comp (show c.base ⟶ d₀.base from s.base ≫ m.base)).symm)
  obtain ⟨ξ,hξ⟩ := IsClosedImmersion.exists_map_eq hi u
  rw [← hξ] at eu hu
  refine ⟨ξ,hu,eu,?_⟩
  have nat : (map p₀).map ((map f).map s) ≫ M.hom.app d =
      M.hom.app ((map ι).obj c) ≫ (map g).map ((map p).map s) := M.hom.naturality s
  rw [← Category.assoc, ← Functor.map_comp,eu,Functor.map_comp,Functor.map_comp,
    Category.assoc,Category.assoc,hm,← Category.assoc _ (M.hom.app d),nat,
    Category.assoc,Functor.map_comp,Category.assoc]
end HodgeAtoms.Stack
