module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Read an etale-local scheme property of an actual atlas on the native bounded
restriction, then use Stacks 03MJ and change of base to the absolute site. -/
@[blueprint "native_chart_property_of_atlas"]
theorem native_chart_property_of_atlas
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T.left.obj)
    (p : EtalePresentation X) (hp : B.Contains p.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T.left.obj T.left.property
      (StacksBridge.spaceRestriction B T.left.obj T.left.property X π).toFunctor)
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hP : Stacks.AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P)
    (h : P (yoneda.preimage (p.a ≫ π))) :
    Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B S hS P
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T.left.obj S T.left.property hS T.hom).obj
          ⟨_, hG⟩)).hom := by
  obtain ⟨V, x, e, he, key⟩ :=
    StacksBridge.exists_chart_spaceRestriction B T.left.obj T.left.property X π p hp
  let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T.left.obj T.left.property :=
    Over.mk (𝟙 (B.obj T.left.property))
  let hV : V ⟶ termObj := Over.homMk V.hom (by simp [termObj])
  have hterm : IsTerminal (yoneda.obj termObj) :=
    (Over.mkIdTerminal (X := B.obj T.left.property)).isTerminalObj yoneda _
  have hcomm : yoneda.map hV ≫ 𝟙 (yoneda.obj termObj) =
      yonedaEquiv.symm x ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B T.left.obj T.left.property
        (StacksBridge.spaceRestriction B T.left.obj T.left.property X π).toFunctor :=
    hterm.hom_ext _ _
  have hpre : yoneda.preimage (p.a ≫ π) = yonedaEquiv (p.a ≫ π) := by
    rw [← yonedaEquiv_yoneda_map (yoneda.preimage (p.a ≫ π)), Functor.map_preimage]
  have hPV : P ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T.left.obj T.left.property).map hV) := by
    change P (B.inclusion.map V.hom)
    rw [← he]
    exact (P.cancel_left_of_respectsIso e.hom _).mpr (hpre ▸ h)
  have hlocal : Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B T.left.obj T.left.property P
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T.left.obj T.left.property
        (StacksBridge.spaceRestriction B T.left.obj T.left.property X π).toFunctor) := by
    apply (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B T.left.obj T.left.property
      P hP hG (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T.left.obj T.left.property termObj) _).mpr
    exact ⟨V, termObj, yonedaEquiv.symm x, 𝟙 _, hV, key _ p.isEtaleAtlas.etale,
      Stacks.AlgebraicGeometry.Space.presheaf_etale_id B T.left.obj T.left.property termObj,
      key _ p.isEtaleAtlas.surjective, hcomm, hPV⟩
  apply (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iso_comp_iff B S hS P
    ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B T.left.obj S T.left.property hS T.hom).inv.app
      ⟨_, hG⟩) _).mp
  change Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B S hS P
    (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B T.left.obj S T.left.property hS T.hom).inv.app
      ⟨_, hG⟩) ≫
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T.left.obj S T.left.property hS T.hom).obj
        ⟨_, hG⟩).obj.hom)
  rw [Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq]
  exact (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_relocalizeToYoneda_iff B T.left.obj S
    T.left.property hS T.hom P _).mpr hlocal

end HodgeAtoms.Stack
