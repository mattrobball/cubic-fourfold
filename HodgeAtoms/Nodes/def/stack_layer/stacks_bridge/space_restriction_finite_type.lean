module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Under the hypotheses of `isProperHom_iff_isProper_spaceRestriction`, `q` is quasi-compact
and locally of finite type (read on some étale presentation) exactly when the structure map of
the restriction of `F` to `U`, read over `S`, is of finite type in the sense of StacksFrontier. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_finite_type"]
theorem isFiniteType_iff_isFiniteType_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    (IsQuasiCompactHom q ∧ HoldsViaSome @LocallyOfFiniteType q) ↔
      Stacks.AlgebraicGeometry.Space.IsFiniteType B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨_, hG⟩)).hom := by
  haveI : MorphismProperty.RespectsIso (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hpre : ∀ {X Y : Scheme.{u}} (f : yoneda.obj X ⟶ yoneda.obj Y),
      yoneda.preimage f = yonedaEquiv f := fun f => by
    rw [← yonedaEquiv_yoneda_map (yoneda.preimage f), Functor.map_preimage]
  -- The chart of the restriction given by `π`.
  obtain ⟨V, x, e, he, key⟩ :=
    exists_chart_spaceRestriction B U.left.obj U.left.property F q π hπ
  have haEtale := key _ π.isEtaleAtlas.etale
  have haSurj := key _ π.isEtaleAtlas.surjective
  let termObj : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
    Over.mk (𝟙 (B.obj U.left.property))
  have hbEtale := Stacks.AlgebraicGeometry.Space.presheaf_etale_id B U.left.obj U.left.property termObj
  let hV : V ⟶ termObj := Over.homMk V.hom (by simp [termObj])
  have hterm : IsTerminal (yoneda.obj termObj) :=
    (Over.mkIdTerminal (X := B.obj U.left.property)).isTerminalObj yoneda _
  have hcomm : yoneda.map hV ≫ 𝟙 (yoneda.obj termObj) =
      yonedaEquiv.symm x ≫
        Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor :=
    hterm.hom_ext _ _
  have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map hV =
      B.inclusion.map V.hom := rfl
  have hlocmap : LocallyOfFiniteType
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map hV) ↔
      LocallyOfFiniteType (yonedaEquiv (π.a ≫ q)) := by
    rw [hmap, ← he]
    exact MorphismProperty.cancel_left_of_respectsIso _ e.hom _
  -- Locally finite type, read on the site of `U.left.obj`, is `HoldsViaSome`.
  have hloc : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor) ↔
      HoldsViaSome @LocallyOfFiniteType q := by
    constructor
    · intro hEvery
      have h1 := hEvery V termObj (yonedaEquiv.symm x) (𝟙 (yoneda.obj termObj)) hV
        haEtale hbEtale hcomm
      refine ⟨π, ?_⟩
      rw [hpre]
      exact hlocmap.1 h1
    · intro hsome
      have hπlft : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)) :=
        (Stack.holdsViaSome_iff_holdsViaEvery
          (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hF q).1 hsome π
      rw [hpre] at hπlft
      refine (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B U.left.obj U.left.property
        (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
        Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType hG
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B U.left.obj U.left.property termObj) _).mpr ?_
      exact ⟨V, termObj, yonedaEquiv.symm x, 𝟙 (yoneda.obj termObj), hV, haEtale, hbEtale,
        haSurj, hcomm, hlocmap.2 hπlft⟩
  have hqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor) ↔
      IsQuasiCompactHom q :=
    isQuasiCompact_toYonedaId_iff_isQuasiCompactHom B S hS U F hF q π hπ hG
  -- Read the finite type condition over `S` through the relocalization to `U.left.obj`.
  have hfin : Stacks.AlgebraicGeometry.Space.IsFiniteType B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨_, hG⟩)).hom ↔
      Stacks.AlgebraicGeometry.Space.IsFiniteType B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor) := by
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B U.left.obj S U.left.property hS U.hom ⟨_, hG⟩
    have hcomp := (Stacks.AlgebraicGeometry.Space.isFiniteType_isIso_comp_iff B S hS
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B U.left.obj S U.left.property hS U.hom).inv.app
        ⟨_, hG⟩)
      (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
        ⟨_, hG⟩).obj.hom)).symm
    rw [heq] at hcomp
    exact hcomp.trans
      (Stacks.AlgebraicGeometry.Space.isFiniteType_relocalizeToYoneda_iff B U.left.obj S U.left.property hS U.hom _)
  rw [hfin]
  exact ⟨fun h => ⟨hloc.2 h.2, hqc.2 h.1⟩, fun h => ⟨hqc.1 h.2, hloc.1 h.1⟩⟩

end HodgeAtoms.Stack.StacksBridge
