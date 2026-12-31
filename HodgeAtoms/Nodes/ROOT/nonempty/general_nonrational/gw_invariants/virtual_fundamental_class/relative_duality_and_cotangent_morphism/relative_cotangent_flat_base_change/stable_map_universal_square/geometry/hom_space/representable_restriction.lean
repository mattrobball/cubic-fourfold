module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ProperCriteria
import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismAlgebraicSpace
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.QuasiAffineClosedInFinitePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation

public section

open CategoryTheory Limits Opposite AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (BigFppfSite BigFppfOver)

namespace HodgeAtoms.Stack

universe u

/-- The restriction to a big site of a scheme over `T` is the representable presheaf of that scheme
over `T`. -/
private noncomputable def representableRestrictionIso (B : BigFppfSite.{u}) {T Y : Scheme.{u}}
    (hT : B.Contains T) (hY : B.Contains Y) (s : Y ⟶ T) :
    yoneda.obj (Stacks.AlgebraicGeometry.siteObject B T hT hY s) ≅
      (StacksBridge.spaceRestriction B T hT (yoneda.obj Y) (yoneda.map s)).toFunctor :=
  NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun (f : V.unop ⟶ Stacks.AlgebraicGeometry.siteObject B T hT hY s) =>
        ⟨(BigFppfOver.toScheme B T hT).map f,
          (StacksBridge.mem_spaceRestriction_iff B T hT _ _ V _).2
            (congrArg B.inclusion.map (Over.w f))⟩
      invFun := fun y => Over.homMk (ObjectProperty.homMk y.1) (by
        apply B.inclusion.map_injective
        exact (StacksBridge.mem_spaceRestriction_iff B T hT _ _ V _).1 y.2)
      left_inv := fun f => by
        apply Over.OverMorphism.ext
        apply B.inclusion.map_injective
        rfl
      right_inv := fun y => rfl }) (by
    intro V V' f
    ext h
    apply Subtype.ext
    exact (BigFppfOver.toScheme B T hT).map_comp f.unop h)

/-- A scheme separated and of finite presentation over `T` restricts, on every big fppf site
containing both schemes, to an algebraic space separated and of finite presentation over `T`. -/
theorem representable_spaceRestriction_props (B : BigFppfSite.{u}) {T Y : Scheme.{u}}
    (hT : B.Contains T) (hY : B.Contains Y) (s : Y ⟶ T) [IsSeparated s]
    (hs : Stacks.AlgebraicGeometry.FinitePresentation s) :
    let X := (StacksBridge.spaceRestriction B T hT (yoneda.obj Y) (yoneda.map s)).toFunctor
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT X ∧
      Stacks.AlgebraicGeometry.Space.IsFinitePresentation B T hT
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT X) ∧
      Stacks.AlgebraicGeometry.Space.IsSeparated B T hT
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT X) := by
  intro X
  let i := representableRestrictionIso B hT hY s
  let t : BigFppfOver B T hT := Over.mk (𝟙 (B.obj hT))
  have hterm : IsTerminal (yoneda.obj t) := (Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _
  let f : Stacks.AlgebraicGeometry.siteObject B T hT hY s ⟶ t :=
    Over.homMk (ObjectProperty.homMk s) (Category.comp_id _)
  have hcomm : i.hom ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B T hT X =
      yoneda.map f ≫ 𝟙 (yoneda.obj t) := hterm.hom_ext _ _
  refine ⟨(Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T hT _).of_iso i, ?_, ?_⟩
  · exact Stacks.AlgebraicGeometry.Space.isFinitePresentation_of_arrowIso B T hT (yoneda.map f)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT X) i.hom (𝟙 (yoneda.obj t)) hcomm
      (Stacks.AlgebraicGeometry.Space.isFinitePresentation_yoneda_map B T hT f hs)
  · have h1 : Stacks.AlgebraicGeometry.Space.IsSeparated B T hT
        (i.hom ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B T hT X) := by
      rw [hcomm, Category.comp_id]
      have h0 : IsSeparated ((BigFppfOver.toScheme B T hT).map f) := ‹IsSeparated s›
      exact (Stacks.AlgebraicGeometry.Space.isSeparated_yoneda_map_iff B T hT f).2 h0
    exact (Stacks.AlgebraicGeometry.Space.isSeparated_isIso_comp_iff B T hT i.hom _).1 h1

end HodgeAtoms.Stack
