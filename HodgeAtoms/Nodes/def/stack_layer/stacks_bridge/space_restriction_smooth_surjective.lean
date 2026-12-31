module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Stacks.TwoFibreProductSliceAtlas
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbertRelativeEtale
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionQC

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The morphism of schemes `yoneda.preimage f` is the one the Yoneda lemma reads off `f`. -/
private theorem yoneda_preimage_eq_yonedaEquiv {X Y : Scheme.{u}}
    (f : yoneda.obj X ⟶ yoneda.obj Y) :
    yoneda.preimage f = yonedaEquiv f := by
  rw [← yonedaEquiv_yoneda_map (yoneda.preimage f), Functor.map_preimage]

/-- Let `F` be a TauCeti algebraic space over the scheme of an object `U` of the big fppf site of
`S` (through `q : F ⟶ h_U`) whose projection `q` is smooth (read on some étale presentation),
and with an étale presentation `π` whose scheme lies in `B`. If the restriction of `F` to the big
fppf site of `U` is an algebraic space, its structure map to
`U`, read as a morphism of algebraic spaces over `S`, is smooth. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_smooth"]
theorem smoothMorphismProperty_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (hq : HoldsViaSome @Smooth q) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨_, hG⟩)) := by
  obtain ⟨V, x, e, he, key⟩ :=
    exists_chart_spaceRestriction B U.left.obj U.left.property F q π hπ
  have hsm : Smooth (yonedaEquiv (π.a ≫ q)) := by
    rw [← yoneda_preimage_eq_yonedaEquiv]
    exact (Stack.holdsViaSome_iff_holdsViaEvery (Or.inl rfl) hF q).1 hq π
  have hV : Smooth (B.inclusion.map V.hom) := by
    rw [← he]
    have := hsm
    infer_instance
  refine Stacks.AlgebraicGeometry.Stack.smoothMorphismProperty_algebraicSpaceMap_of_smooth_atlas
    B S hS U hG V (yonedaEquiv.symm x) ?_ ?_ hV
  · exact Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective _ _ _ _ (key _ π.isEtaleAtlas.surjective)
  · exact Stacks.AlgebraicGeometry.Space.isSmooth_of_isEtale _ _ _ hG
      (Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale _ _ _ (key _ π.isEtaleAtlas.etale))

/-- Let `F` be a TauCeti algebraic space over the scheme of an object `U` of the big fppf site of
`S` (through `q : F ⟶ h_U`) whose projection `q` is surjective (read on some étale
presentation), and with an étale presentation `π` whose scheme lies in `B`. If the restriction of
`F` to the big fppf site of `U` is an algebraic space, its
structure map to `U`, read as a morphism of algebraic spaces over `S`, is surjective. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_surjective"]
theorem surjectiveMorphismProperty_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (hq : HoldsViaSome @Surjective q) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨_, hG⟩)) := by
  obtain ⟨V, x, e, he, key⟩ :=
    exists_chart_spaceRestriction B U.left.obj U.left.property F q π hπ
  have hsu : Surjective (yonedaEquiv (π.a ≫ q)) := by
    rw [← yoneda_preimage_eq_yonedaEquiv]
    exact (Stack.holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) hF q).1 hq π
  have hV : Surjective (B.inclusion.map V.hom) := by
    rw [← he]
    have := hsu
    infer_instance
  refine Stacks.AlgebraicGeometry.Stack.surjectiveMorphismProperty_algebraicSpaceMap_of_isSurjective
    U _ hG ?_
  let T := Over.mk (𝟙 (B.obj U.left.property))
  have hT : IsTerminal (yoneda.obj T) :=
    (Over.mkIdTerminal (X := B.obj U.left.property)).isTerminalObj yoneda _
  let φ : V ⟶ T := Over.homMk V.hom (by simp [T])
  have : IsIso (terminal.from (yoneda.obj T)) := isIso_of_isTerminal hT terminalIsTerminal _
  have hφ : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property
      (yoneda.map φ ≫ terminal.from (yoneda.obj T)) :=
    Stacks.AlgebraicGeometry.Space.isSurjective_comp _ _ _
      (Stacks.AlgebraicGeometry.Space.isSurjective_yoneda_map _ _ _ φ hV) (Stacks.AlgebraicGeometry.Space.isSurjective_of_isIso _ _ _ _)
  have hcomp : yonedaEquiv.symm x ≫ terminal.from _ =
      yoneda.map φ ≫ terminal.from (yoneda.obj T) :=
    terminalIsTerminal.hom_ext _ _
  intro y
  obtain ⟨z, hz⟩ := hφ y
  rw [← hcomp, Stacks.AlgebraicGeometry.Space.pointsMap_comp] at hz
  exact ⟨_, hz⟩

end HodgeAtoms.Stack.StacksBridge
