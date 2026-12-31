module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.projected_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.projection_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_defect
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_alignedCone
    {C N W C₀ Y' D D₀ Z Y : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom C N) (b : StackInGroupoids.Hom N C₀)
    (p : StackInGroupoids.Hom N W) (π : StackInGroupoids.Hom C₀ Y')
    (t : StackInGroupoids.Hom W Y') (i : StackInGroupoids.Hom Y' Y) (hi : IsClosedImmersion i)
    (w : StackInGroupoids.Hom W Z) (g : StackInGroupoids.Hom Z Y)
    (u : StackInGroupoids.Hom C D) (v : StackInGroupoids.Hom C₀ D₀)
    (f : StackInGroupoids.Hom D D₀) (a : StackInGroupoids.Hom D Z)
    (a₀ : StackInGroupoids.Hom D₀ Y)
    (A : map b ⋙ map π ≅ map p ⋙ map t)
    (E : map (e.vcomp b) ⋙ map v ≅ map u ⋙ map f) (hE : ∀ x, (E.hom.app x).base = 𝟙 _)
    (M : map f ⋙ map a₀ ≅ map a ⋙ map g)
    (B : map w ⋙ map g ≅ map t ⋙ map i)
    (U : map u ⋙ map a ≅ map (e.vcomp p) ⋙ map w)
    (V : map π ⋙ map i ≅ map v ⋙ map a₀)
    (μ : map (e.vcomp p) ⋙ map t ⟶ map (e.vcomp p) ⋙ map t)
    (cmp : ∀ x, (map i).map (A.hom.app ((map e).obj x) ≫ μ.app x) =
        V.hom.app ((map (e.vcomp b)).obj x) ≫ (map a₀).map (E.hom.app x) ≫
        M.hom.app ((map u).obj x) ≫ (map g).map (U.hom.app x) ≫
        B.hom.app ((map (e.vcomp p)).obj x))
    (hv : IsClosedImmersion v)
    {c : C.toSchPseudofunctor.CoGrothendieck} {c₀ : C₀.toSchPseudofunctor.CoGrothendieck}
    {j : W.toSchPseudofunctor.CoGrothendieck} {j₀ : Y'.toSchPseudofunctor.CoGrothendieck}
    {z : Z.toSchPseudofunctor.CoGrothendieck} {y : Y.toSchPseudofunctor.CoGrothendieck}
    {d : D.toSchPseudofunctor.CoGrothendieck} {d₀ : D₀.toSchPseudofunctor.CoGrothendieck}
    (α : (map (e.vcomp p)).obj c ⟶ j) (α₀ : (map π).obj c₀ ⟶ j₀)
    (β : (map w).obj j ⟶ z) (β₀ : (map i).obj j₀ ⟶ y) (mono : Mono β₀.base)
    (h : (map t).obj j ⟶ j₀) (k : (map g).obj z ⟶ y)
    (s : (map u).obj c ⟶ d) (s₀ : (map v).obj c₀ ⟶ d₀)
    (l : (map a).obj d ⟶ z) (l₀ : (map a₀).obj d₀ ⟶ y)
    (m : (map f).obj d ⟶ d₀) (r : c.base ⟶ c₀.base)
    (hr : r ≫ s₀.base = s.base ≫ m.base)
    (hh : (map i).map h ≫ β₀ = B.inv.app j ≫ (map g).map β ≫ k)
    (ha : (map w).map α ≫ β = U.inv.app c ≫ (map a).map s ≫ l)
    (ha₀ : (map i).map α₀ ≫ β₀ = V.hom.app c₀ ≫ (map a₀).map s₀ ≫ l₀)
    (hm : (map a₀).map m ≫ l₀ = M.hom.app d ≫ (map g).map l ≫ k) :
    ∃ ξ : (map (e.vcomp b)).obj c ⟶ c₀, ξ.base = r ∧
      (map π).map ξ ≫ α₀ = A.hom.app ((map e).obj c) ≫ μ.app c ≫ (map t).map α ≫ h := by
  obtain ⟨ξ,hξ,_,eq⟩ := regularSpecialization_coneArrow (e := e.vcomp b) hv M
    (E.hom.app c) (hE c) s s₀ m r hr l l₀ k hm
  let F := (map a₀).map (E.hom.app c) ≫ M.hom.app ((map u).obj c) ≫ (map g).map (U.hom.app c)
  refine ⟨ξ,hξ,?_⟩
  rw [← Category.assoc (A.hom.app _)]
  refine regularSpecialization_projectedArrow π t i hi w g v a₀ B V ξ α α₀ β β₀ mono h k
    _ F ((map a₀).map s₀ ≫ l₀) ?_ hh ha₀ ?_
  · simpa only [F,Category.assoc] using cmp c
  · rw [eq,ha]
    simp only [F,Category.assoc]
    rw [← Category.assoc ((map g).map (U.hom.app c)), ← Functor.map_comp, Iso.hom_inv_id_app_assoc]
end HodgeAtoms.Stack
