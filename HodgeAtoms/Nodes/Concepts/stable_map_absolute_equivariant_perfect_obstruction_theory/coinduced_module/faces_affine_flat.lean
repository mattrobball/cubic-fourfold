module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_projection_affine
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Affineness and flatness of the faces of an action of a flat affine group scheme
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "IsFlatRep" => IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} {X : StackInGroupoids.{u}}
  {tB : StackInGroupoids.Hom X (schemeStack S)}

local notation "gB" => groupToBase (G := G)
set_option quotPrecheck false in
local notation "pr(" t ")" => groupSchemeActionProjectionPseudofunctor G ⟨_, t⟩

private theorem va {A B C D : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B)
    (g : StackInGroupoids.Hom B C) (h : StackInGroupoids.Hom C D) :
    (f ≫ₛ g) ≫ₛ h = f ≫ₛ (g ≫ₛ h) := Category.assoc (obj := StackInGroupoids.{u}) f g h

/-- The projection from the product with a flat group scheme is flat. -/
theorem actionProjection_flat [GrpObj G] [Flat G.hom] : IsFlatRep
    (pr(tB) : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, tB⟩).X X) :=
  isRepresentableWith_fst_of_isTwoCartesian
    (isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := tB))
    (schemeStackMap_representableFlat G.hom)

variable [GrpObj G] (a : DmStackGroupAction (G := G) X tB)

/-- The action map of a flat group scheme is flat. -/
theorem actionMap_flat [Flat G.hom] : IsFlatRep a.smul :=
  isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_groupSchemeAction a)
    (schemeStackMap_representableFlat G.hom)

/-- Flat maps of stacks compose. -/
theorem representableFlat_vcomp {A B C : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B)
    (g : StackInGroupoids.Hom B C) (hf : IsFlatRep f) (hg : IsFlatRep g) : IsFlatRep (f ≫ₛ g) :=
  compositionRepresentable_of_comp (fun k l hk hl => by
    have := hk
    have := hl
    exact inferInstanceAs (Flat (k ≫ l))) f g hf hg

/-- The square of the faces `b : (g, h, x) ↦ (g, h x)` and `q : (g, h, x) ↦ (h, x)` over the
projection and the action, with the properties of its sides. -/
theorem action_flat_square [Flat G.hom] [IsAffineHom G.hom] :
    IsStrictTwoCartesian a.faceDrop (a.assoc ≫ₛ a.actWhisker) a.smul pr(tB)
      (equivariantLinearization_hbq S G a).symm ∧
    IsRepresentableWith affineOverTest.{u} a.faceDrop ∧
    IsFlatRep (a.assoc ≫ₛ a.actWhisker) := by
  have hs := isStrictTwoCartesian_action a
  have hc := hs.isTwoCartesian
  exact ⟨hs,
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hc)
      groupSchemeActionProjection_affineOverTest,
    isRepresentableWith_fst_of_isTwoCartesian hc (actionMap_flat a)⟩

/-- The further faces of the quadruple product of a flat affine group scheme acting on a stack:
the projection `r` to the triple product and the map `c` to the action product which form a
2-Cartesian square over the projection and the twofold action. -/
theorem exists_quadruple_flat_square [Flat G.hom] [IsAffineHom G.hom] :
    let b := a.assoc ≫ₛ a.actWhisker
    let Q := (groupSchemeActionProduct G ⟨_, (b ≫ₛ a.smul) ≫ₛ tB⟩).X
    ∃ (r m' b' n : StackInGroupoids.Hom Q (tripDom (G := G) tB))
      (c : StackInGroupoids.Hom Q (groupSchemeActionProduct G ⟨X, tB⟩).X)
      (comm : r ≫ₛ (b ≫ₛ a.smul) = c ≫ₛ pr(tB)),
      (r ≫ₛ b = b' ≫ₛ a.faceDrop ∧ r ≫ₛ a.mulWhisker = m' ≫ₛ a.faceDrop ∧
        m' ≫ₛ b = b' ≫ₛ b ∧ b' ≫ₛ a.mulWhisker = n ≫ₛ b ∧ n ≫ₛ a.faceDrop = r ≫ₛ a.faceDrop ∧
        n ≫ₛ a.mulWhisker = m' ≫ₛ a.mulWhisker ∧ m' ≫ₛ b = c) ∧
      IsStrictTwoCartesian r c (b ≫ₛ a.smul) pr(tB) comm ∧
      IsRepresentableWith affineOverTest.{u} r ∧ IsFlatRep c := by
  intro b Q
  obtain ⟨m', b', n, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_actionQuadrupleFaces a
  let tS : StackInGroupoids.Hom (tripDom (G := G) tB) (schemeStack S) := (b ≫ₛ a.smul) ≫ₛ tB
  let r : StackInGroupoids.Hom Q (tripDom (G := G) tB) := pr(tS)
  have comm : r ≫ₛ (b ≫ₛ a.smul) = (m' ≫ₛ b) ≫ₛ pr(tB) := by
    calc r ≫ₛ (b ≫ₛ a.smul) = r ≫ₛ (a.mulWhisker ≫ₛ a.smul) := congrArg (r ≫ₛ ·) a.mul_smul.symm
      _ = (r ≫ₛ a.mulWhisker) ≫ₛ a.smul := (va _ _ _).symm
      _ = (m' ≫ₛ a.faceDrop) ≫ₛ a.smul := congrArg (· ≫ₛ a.smul) h₂
      _ = m' ≫ₛ (a.faceDrop ≫ₛ a.smul) := va _ _ _
      _ = m' ≫ₛ (b ≫ₛ pr(tB)) :=
        congrArg (m' ≫ₛ ·) (equivariantLinearization_hbq S G a).symm
      _ = (m' ≫ₛ b) ≫ₛ pr(tB) := (va _ _ _).symm
  have hc : IsTwoCartesian r ((m' ≫ₛ b) ≫ₛ actFst (G := G) tB) ((b ≫ₛ a.smul) ≫ₛ tB) gB := by
    rw [h₇]
    exact isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := tS)
  have hs := isStrictTwoCartesian_of_outer r (m' ≫ₛ b) (b ≫ₛ a.smul) pr(tB)
    (actFst (G := G) tB) tB gB
    (isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := tB)) hc comm
  have hq := hs.isTwoCartesian
  exact ⟨r, m', b', n, m' ≫ₛ b, comm, ⟨h₁, h₂, h₃, h₄, h₅, h₆, rfl⟩, hs,
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hq)
      groupSchemeActionProjection_affineOverTest,
    isRepresentableWith_fst_of_isTwoCartesian hq
      (representableFlat_vcomp b a.smul (action_flat_square a).2.2 (actionMap_flat a))⟩

end HodgeAtoms
