module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FinitePresentationLocalAtSource

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- For an algebraic space `F` over `T` with an étale presentation `π` in `B`, local finite
presentation of the restriction to `B`, read as the structure morphism of an algebraic space
over `T`, is equivalent to local finite presentation of the chart `π.U ⟶ T`. -/
theorem isLocallyOfFinitePresentation_spaceRestriction_iff
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀)
    (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj T₀)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀
      (spaceRestriction B T₀ hT₀ F q).toFunctor) :
    Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ (spaceRestriction B T₀ hT₀ F q).toFunctor) ↔
      LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ q)) := by
  have : MorphismProperty.RespectsIso
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hpre : yoneda.preimage (π.a ≫ q) = yonedaEquiv (π.a ≫ q) := by
    rw [← yonedaEquiv_yoneda_map (yoneda.preimage (π.a ≫ q)), Functor.map_preimage]
  obtain ⟨V, x, e, he, key⟩ := exists_chart_spaceRestriction B T₀ hT₀ F q π hπ
  have haEtale := key _ π.isEtaleAtlas.etale
  have haSurj := key _ π.isEtaleAtlas.surjective
  let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
  have hbEtale := Stacks.AlgebraicGeometry.Space.presheaf_etale_id B T₀ hT₀ termObj
  let hV : V ⟶ termObj := Over.homMk V.hom (by simp [termObj])
  have hterm : Limits.IsTerminal (yoneda.obj termObj) :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  have hcomm : yoneda.map hV ≫ 𝟙 (yoneda.obj termObj) =
      yonedaEquiv.symm x ≫
        Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ (spaceRestriction B T₀ hT₀ F q).toFunctor :=
    hterm.hom_ext _ _
  have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map hV = B.inclusion.map V.hom := rfl
  have hlocmap : LocallyOfFinitePresentation ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map hV) ↔
      LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ q)) := by
    rw [hmap, ← he, hpre]
    exact MorphismProperty.cancel_left_of_respectsIso _ e.hom _
  constructor
  · intro hEvery
    exact hlocmap.1 (hEvery V termObj (yonedaEquiv.symm x) (𝟙 (yoneda.obj termObj)) hV
      haEtale hbEtale hcomm)
  · intro hlfp
    refine (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B T₀ hT₀
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hG
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ termObj) _).mpr ?_
    exact ⟨V, termObj, yonedaEquiv.symm x, 𝟙 (yoneda.obj termObj), hV, haEtale, hbEtale,
      haSurj, hcomm, hlocmap.2 hlfp⟩

end HodgeAtoms.Stack.StacksBridge
