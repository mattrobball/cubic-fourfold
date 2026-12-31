module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_alignment
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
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

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_alignedEmbedding {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {C W D N : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom C N) (he : IsClosedImmersion e)
    (p : StackInGroupoids.Hom N W) (b : StackInGroupoids.Hom N D) (t : StackInGroupoids.Hom W Q.X)
    (π : StackInGroupoids.Hom D Q.X)
    (μ : map (e.vcomp p) ⋙ map t ⟶ map (e.vcomp p) ⋙ map t) (hμ : ∀ x, (μ.app x).base = 𝟙 _)
    {U T V V₀ U₀ : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (j : StackInGroupoids.Hom (schemeStack U) W)
    (c : StackInGroupoids.Hom (schemeStack i.normalCone) C)
    (a : (map (e.vcomp p)).obj (schemePointObject c) ⟶ schemePointObject j)
    (ha : a.base = i.normalConeToBase) (ta : Nonempty (IsTerminal (CostructuredArrow.mk a)))
    (j₀ : StackInGroupoids.Hom (schemeStack U₀) Q.X)
    (c₀ : StackInGroupoids.Hom (schemeStack V₀) D)
    (a₀ : (map π).obj (schemePointObject c₀) ⟶ schemePointObject j₀)
    (ta₀ : Nonempty (IsTerminal (CostructuredArrow.mk a₀)))
    (n : StackInGroupoids.Hom (schemeStack V) N)
    (m : (map p).obj (schemePointObject n) ⟶ schemePointObject j)
    (tm : Nonempty (IsTerminal (CostructuredArrow.mk m)))
    (A : map b ⋙ map π ≅ map p ⋙ map t) (hA : ∀ x, (A.hom.app x).base = 𝟙 _)
    (tm' : Nonempty (IsTerminal (CostructuredArrow.mk
      (A.hom.app (schemePointObject n) ≫ (map t).map m) :
        CostructuredArrow (map π) ((map t).obj (schemePointObject j)))))
    (h : (map t).obj (schemePointObject j) ⟶ schemePointObject j₀)
    (ξ : (map b).obj ((map e).obj (schemePointObject c)) ⟶ schemePointObject c₀)
    (hr : (map π).map ξ ≫ a₀ = A.hom.app ((map e).obj (schemePointObject c)) ≫
      μ.app (schemePointObject c) ≫ (map t).map a ≫ h) :
    ∃ (x : (map b).obj (schemePointObject n) ⟶ schemePointObject c₀)
      (δ : i.normalCone ⟶ V)
      (g : (map t).obj (schemePointObject j) ⟶ (map t).obj (schemePointObject j)),
      g.base = 𝟙 _ ∧ δ ≫ x.base = ξ.base ∧ IsPullback x.base m.base a₀.base h.base ∧
      δ ≫ m.base = i.normalConeToBase ∧ IsTwoCartesian c (schemeStackMap δ) e n ∧
      (map π).map x ≫ a₀ = A.hom.app (schemePointObject n) ≫ (map t).map m ≫ g ≫ h ∧
      ∀ (y : C.toSchPseudofunctor.CoGrothendieck) (s : (map (e.vcomp p)).obj y ⟶ schemePointObject j),
        μ.app y ≫ (map t).map s = (map t).map s ≫ g := by
  obtain ⟨δ,hδ,-⟩ := (terminal_arrow_iff m).mp tm ((map e).obj (schemePointObject c)) a
  have hl : (map π).map ((map b).map δ) ≫ A.hom.app (schemePointObject n) ≫ (map t).map m =
      A.hom.app ((map e).obj (schemePointObject c)) ≫ (map t).map a := by
    have nat : (map π).map ((map b).map δ) ≫ A.hom.app (schemePointObject n) =
        A.hom.app ((map e).obj (schemePointObject c)) ≫ (map t).map ((map p).map δ) :=
      A.hom.naturality δ
    rw [← Category.assoc,nat,Category.assoc,← Functor.map_comp,hδ]
  obtain ⟨x,g,hg,ex,pb,hx,eg⟩ := regularSpecialization_coneAlignment Q hQ hsep
    (e.vcomp p) t π μ hμ i j c a ha ta j₀ c₀ a₀ ta₀ (n.vcomp b) _ tm' h
    ((map b).map δ) ξ (A.hom.app ((map e).obj (schemePointObject c))) hl hr
  have hm : (A.hom.app (schemePointObject n) ≫ (map t).map m).base = m.base :=
    (congrArg (fun r : V ⟶ V => r ≫ m.base) (hA (schemePointObject n))).trans (Category.id_comp _)
  rw [hm] at pb
  refine ⟨x,δ.base,g,hg,congrArg (fun k => k.base) ex,pb,
    (congrArg (fun k => k.base) hδ).trans ha,
    isTwoCartesian_of_terminal_arrow he n c δ ((terminal_arrow_iff δ).mpr ?_),?_,eg⟩
  intro d γ
  have E (k : d ⟶ schemePointObject c) :
      (map p).map ((map e).map k ≫ δ) ≫ m = (map (e.vcomp p)).map k ≫ a := by
    rw [Functor.map_comp, Category.assoc, hδ, map_vcomp_map]
  obtain ⟨k, hk, hu⟩ := (terminal_arrow_iff a).mp ta d ((map p).map γ ≫ m)
  exact ⟨k, ((terminal_arrow_iff m).mp tm ((map e).obj d) ((map p).map γ ≫ m)).unique
    ((E k).trans hk) rfl, fun l hl => hu l ((E l).symm.trans
      (congrArg (fun r => (map p).map r ≫ m) hl))⟩
  exact hx.trans (Category.assoc _ _ _)
end HodgeAtoms.Stack
