module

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

set_option backward.isDefEq.respectTransparency false in
/-- The special-fibre comparison determines the chart of an embedding
into a pulled back cone. Descent along the cone projection aligns the
two centre markings, so the square of schemes is a pullback. -/
theorem regularSpecialization_coneComparison {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {C N W D : StackInGroupoids.{u}}
    {e : StackInGroupoids.Hom C N} {p : StackInGroupoids.Hom N W}
    {q : StackInGroupoids.Hom C W} (he : IsClosedImmersion e)
    (eq : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp p) q)
    {b : StackInGroupoids.Hom N D} {π : StackInGroupoids.Hom D Q.X}
    {t : StackInGroupoids.Hom W Q.X} (pb : IsTwoCartesian b p π t)
    {U T U₀ V V₀ : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) W}
    {c : StackInGroupoids.Hom (schemeStack i.normalCone) C}
    (hc : IsTwoCartesian c (schemeStackMap i.normalConeToBase) q j)
    {n : StackInGroupoids.Hom (schemeStack V) N} {v : V ⟶ U}
    (hn : IsTwoCartesian n (schemeStackMap v) p j)
    {j₀ : StackInGroupoids.Hom (schemeStack U₀) Q.X}
    {c₀ : StackInGroupoids.Hom (schemeStack V₀) D} {v₀ : V₀ ⟶ U₀}
    (hc₀ : IsTwoCartesian c₀ (schemeStackMap v₀) π j₀)
    (h : U ⟶ U₀) (r : i.normalCone ⟶ V₀) (w : r ≫ v₀ = i.normalConeToBase ≫ h)
    (ξ : (map b).obj (schemePointObject (c.vcomp e)) ⟶ schemePointObject c₀)
    (hξ : ξ.base = r) :
    ∃ (x : V ⟶ V₀) (δ : i.normalCone ⟶ V), IsPullback x v v₀ h ∧
      δ ≫ x = r ∧ δ ≫ v = i.normalConeToBase ∧ IsTwoCartesian c (schemeStackMap δ) e n := by
  obtain ⟨a, ha, ta⟩ := hn.exists_terminal_arrow
  obtain ⟨a₀, ha₀, ta₀⟩ := hc₀.exists_terminal_arrow
  obtain ⟨δ, hδ, cart⟩ := regularSpecialization_terminalEmbedding he eq hc a ta
  obtain ⟨M, hM, tm⟩ := regularSpecialization_terminalPullback pb
  let m : (map π).obj ((map b).obj (schemePointObject n)) ⟶ (map t).obj (schemePointObject j) :=
    M.hom.app (schemePointObject n) ≫ (map t).map a
  have mt := tm _ _ a ta
  have hm : m.base = v := (congrArg₂ (fun (f : V ⟶ V) (g : V ⟶ U) => f ≫ g)
    (hM (schemePointObject n)) ha).trans (Category.id_comp _)
  let l := (map b).map δ
  have hl : (show i.normalCone ⟶ U from l.base ≫ m.base) = i.normalConeToBase :=
    (congrArg (fun f : V ⟶ U => l.base ≫ f) (hm.trans ha.symm)).trans hδ
  have hr : (show i.normalCone ⟶ U₀ from ξ.base ≫ a₀.base) = i.normalConeToBase ≫ h :=
    (congrArg₂ (fun (f : i.normalCone ⟶ V₀) (g : V₀ ⟶ U₀) => f ≫ g) hξ ha₀).trans w
  obtain ⟨g, hg, eg⟩ := exists_arrow_over_normalCone_base Q hQ hsep i
    ((map π).obj ((map b).obj (schemePointObject (c.vcomp e)))).fiber
    ((map t).obj (schemePointObject j)).fiber (y := schemePointObject j₀)
    ((map π).map l ≫ m) hl h ((map π).map ξ ≫ a₀) hr
  obtain ⟨x, hx, -⟩ := (terminal_arrow_iff a₀).mp ta₀ ((map b).obj (schemePointObject n)) (m ≫ g)
  have px : IsPullback (show V ⟶ V₀ from x.base) (show V ⟶ U from m.base)
      (show V₀ ⟶ U₀ from a₀.base) (show U ⟶ U₀ from g.base) :=
    isPullback_of_terminal_arrows a₀ ta₀ m mt g x hx.symm
  rw [hm, ha₀, hg] at px
  have ex : l ≫ x = ξ := by
    apply ((terminal_arrow_iff a₀).mp ta₀ _ ((map π).map ξ ≫ a₀)).unique _ rfl
    rw [Functor.map_comp, Category.assoc, hx, ← Category.assoc, ← eg]
  exact ⟨x.base, δ.base, px, (congrArg (fun k => k.base) ex).trans hξ,
    (congrArg (fun f : V ⟶ U => δ.base ≫ f) hm.symm).trans hl, cart⟩
end HodgeAtoms.Stack
