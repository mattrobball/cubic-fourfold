module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_lfp
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothMonomorphismOpenImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeProperties
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (BigFppfOver)
namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry.Spaces
set_option backward.isDefEq.respectTransparency false

/-- On a big fppf site containing an étale presentation, the restriction of a locally finitely presented algebraic space monomorphism to a scheme is representable. -/
theorem qrrProperTestRestriction (U : Scheme.{0}) (F : SchemePresheaf.{0}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj U) [Mono q] (π : EtalePresentation F)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{0}) (hu : B.Contains U) (hp : B.Contains π.U)
    (hl : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ q))) :
    (StacksBridge.spaceRestriction B U hu F q).toFunctor.IsRepresentable := by
  let G := (StacksBridge.spaceRestriction B U hu F q).toFunctor
  have hG := StacksBridge.isAlgebraicSpace_spaceRestriction B U hu F hF q π hp
  have hl' := (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff
    B U hu F q π hp hG).mpr hl
  let r := Stacks.AlgebraicGeometry.Space.toYonedaId B U hu G
  have hm : Mono r := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ r ?_
    intro Y
    apply (CategoryTheory.mono_iff_injective _).2
    intro x y _
    apply Subtype.ext
    have : Mono (q.app (op ((BigFppfOver.toScheme B U hu).obj Y.unop))) :=
      ((evaluation _ _).obj _).map_mono q
    apply (CategoryTheory.mono_iff_injective _).mp this
    exact ((StacksBridge.mem_spaceRestriction_iff B U hu F q Y x.1).mp x.2).trans
      ((StacksBridge.mem_spaceRestriction_iff B U hu F q Y y.1).mp y.2).symm
  exact Stacks.AlgebraicGeometry.Space.isRepresentable_of_mono_of_isLocallyOfFiniteType
    B U hu r hG (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B U hu _)
    (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation
      B U hu hl') hm inferInstance

/-- Representability of an algebraic space monomorphism on a big site containing its presentation implies representability on all schemes. -/
theorem qrrProperTestExtend (U : Scheme.{0}) (F : SchemePresheaf.{0}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj U) [Mono q] (π : EtalePresentation F)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{0}) (hu : B.Contains U) (hp : B.Contains π.U)
    (hr : (StacksBridge.spaceRestriction B U hu F q).toFunctor.IsRepresentable) :
    ∃ V : Scheme.{0}, Nonempty (yoneda.obj V ≅ F) := by
  let G := (StacksBridge.spaceRestriction B U hu F q).toFunctor
  let W := G.reprX
  let ι := BigFppfOver.toScheme B U hu
  let V := ι.obj W
  let w : V ⟶ U := B.inclusion.map W.hom
  let P := yoneda.obj V
  let a : yoneda.obj V ⟶ F := yonedaEquiv.symm G.reprx.1
  have ha : a ≫ q = yoneda.map w := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact (congrArg (q.app (op V)) (yonedaEquiv.apply_symm_apply _)).trans
      ((StacksBridge.mem_spaceRestriction_iff B U hu F q (op W) G.reprx.1).mp G.reprx.2)
  let k : yoneda.obj W ⟶ (StacksBridge.spaceRestriction B U hu P (yoneda.map w)).toFunctor :=
    yonedaEquiv.symm ⟨𝟙 V, (StacksBridge.mem_spaceRestriction_iff B U hu P
      (yoneda.map w) (op W) _).mpr (show 𝟙 V ≫ w = w from Category.id_comp _)⟩
  have hP : Spaces.IsAlgebraicSpace P := (AlgSpace.ofScheme.obj V).2
  obtain ⟨j, hj, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
    B U hu hF.isSheaf hP.isSheaf q (yoneda.map w) π hp (G.reprW.inv ≫ k)
  refine ⟨V, ⟨⟨a, j, ?_, ?_⟩⟩⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    have he : G.reprW.inv.app (op W) G.reprx = 𝟙 W := by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app G.reprW.hom_inv_id (op W)) (𝟙 W)
    have hh := hj.2 (op W) G.reprx
    change (k.app (op W) (G.reprW.inv.app (op W) G.reprx)).1 = j.app (op V) G.reprx.1 at hh
    rw [he] at hh
    change j.app (op V) (yonedaEquiv (yonedaEquiv.symm G.reprx.1)) = 𝟙 V
    rw [Equiv.apply_symm_apply, ← hh]
    change ι.map (𝟙 W) ≫ 𝟙 V = 𝟙 V
    exact (Category.comp_id _).trans (ι.map_id W)
  · apply (cancel_mono q).mp
    rw [Category.assoc, ha, hj.1, Category.id_comp]

end HodgeAtoms
