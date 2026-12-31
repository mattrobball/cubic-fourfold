module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.diagonal_isClosedImmersion_iff
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Under the hypotheses of `isProperHom_iff_isProper_spaceRestriction`, `q` is separated
(`IsSeparatedHom`) exactly when the structure map of the restriction of `F` to `U`, read over
`S`, is separated in the sense of StacksFrontier. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_separated"]
theorem isSeparatedHom_iff_isSeparated_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    IsSeparatedHom q ↔ Stacks.AlgebraicGeometry.Space.IsSeparated B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨_, hG⟩)).hom := by
  have hsep : Stacks.AlgebraicGeometry.Space.IsSeparated B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨_, hG⟩)).hom ↔
      Stacks.AlgebraicGeometry.Space.IsSeparated B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor) := by
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B U.left.obj S U.left.property hS U.hom ⟨_, hG⟩
    have hcomp := (Stacks.AlgebraicGeometry.Space.isSeparated_isIso_comp_iff B S hS
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B U.left.obj S U.left.property hS U.hom).inv.app
        ⟨_, hG⟩)
      (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
        ⟨_, hG⟩).obj.hom)).symm
    rw [heq] at hcomp
    exact hcomp.trans
      (Stacks.AlgebraicGeometry.Space.isSeparated_relocalizeToYoneda_iff B U.left.obj S U.left.property hS U.hom _ hG)
  exact (diagonal_isClosedImmersion_iff B S hS U F hF q π hπ hG).trans hsep.symm

end HodgeAtoms.Stack.StacksBridge
