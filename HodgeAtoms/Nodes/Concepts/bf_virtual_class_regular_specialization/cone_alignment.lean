module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_correction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_terminal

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

theorem regularSpecialization_coneAlignment {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {C W D : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom C W) (t : StackInGroupoids.Hom W Q.X)
    (π : StackInGroupoids.Hom D Q.X)
    (μ : map q ⋙ map t ⟶ map q ⋙ map t) (hμ : ∀ x, (μ.app x).base = 𝟙 _)
    {U T V V₀ U₀ : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (j : StackInGroupoids.Hom (schemeStack U) W)
    (c : StackInGroupoids.Hom (schemeStack i.normalCone) C)
    (a : (map q).obj (schemePointObject c) ⟶ schemePointObject j)
    (ha : a.base = i.normalConeToBase) (ta : Nonempty (IsTerminal (CostructuredArrow.mk a)))
    (j₀ : StackInGroupoids.Hom (schemeStack U₀) Q.X)
    (c₀ : StackInGroupoids.Hom (schemeStack V₀) D)
    (a₀ : (map π).obj (schemePointObject c₀) ⟶ schemePointObject j₀)
    (ta₀ : Nonempty (IsTerminal (CostructuredArrow.mk a₀)))
    (n : StackInGroupoids.Hom (schemeStack V) D)
    (m : (map π).obj (schemePointObject n) ⟶ (map t).obj (schemePointObject j))
    (tm : Nonempty (IsTerminal (CostructuredArrow.mk m)))
    (h : (map t).obj (schemePointObject j) ⟶ schemePointObject j₀)
    {z : D.toSchPseudofunctor.CoGrothendieck}
    (l : z ⟶ schemePointObject n) (ξ : z ⟶ schemePointObject c₀)
    (r : (map π).obj z ⟶ (map t).obj ((map q).obj (schemePointObject c)))
    (hl : (map π).map l ≫ m = r ≫ (map t).map a)
    (hr : (map π).map ξ ≫ a₀ = r ≫ μ.app (schemePointObject c) ≫ (map t).map a ≫ h) :
    ∃ (x : schemePointObject n ⟶ schemePointObject c₀)
      (g : (map t).obj (schemePointObject j) ⟶ (map t).obj (schemePointObject j)),
      g.base = 𝟙 _ ∧ l ≫ x = ξ ∧ IsPullback x.base m.base a₀.base h.base ∧
      (map π).map x ≫ a₀ = m ≫ g ≫ h ∧
      ∀ (y : C.toSchPseudofunctor.CoGrothendieck) (s : (map q).obj y ⟶ schemePointObject j),
        μ.app y ≫ (map t).map s = (map t).map s ≫ g := by
  obtain ⟨g,hg,eg⟩ := regularSpecialization_coneCorrection Q hQ hsep q t μ hμ i j c a ha ta
  obtain ⟨x,hx,_⟩ := (terminal_arrow_iff a₀).mp ta₀ (schemePointObject n) (m ≫ g ≫ h)
  refine ⟨x,g,hg,?_,?_,hx,eg⟩
  · apply ((terminal_arrow_iff a₀).mp ta₀ z ((map π).map ξ ≫ a₀)).unique _ rfl
    rw [Functor.map_comp, Category.assoc,hx,← Category.assoc,hl,hr,
      Category.assoc,← Category.assoc (μ.app _),eg,Category.assoc]
  · have pb := isPullback_of_terminal_arrows a₀ ta₀ m tm (g ≫ h) x hx.symm
    have he : (g ≫ h).base = h.base := by
      change g.base ≫ h.base = _
      rw [hg,Category.id_comp]
    rwa [he] at pb
end HodgeAtoms.Stack
