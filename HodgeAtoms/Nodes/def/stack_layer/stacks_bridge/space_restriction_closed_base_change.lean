module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_closed_base_change_homeomorph

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `F` be a TauCeti algebraic space over a scheme `W` of `B` (through `q`), with an étale
presentation whose scheme lies in `B`, and let `G` be its restriction to the big fppf site of `W`.
For an object `Z` of that site, the base change of the structure morphism of `G` along any
`g : h_Z ⟶ h_W` is closed on points (StacksFrontier) exactly when the projection
`|F ×_{h_W} h_Z| → |h_Z|` on TauCeti points is a closed map. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_closed_base_change"]
theorem isClosedMorphism_baseChange_spaceRestriction_iff (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (W : Scheme.{u})
    (hW : B.Contains W) (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj W) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (Z : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (g : yoneda.obj Z ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hW)))) :
    Stacks.AlgebraicGeometry.Space.IsClosedMorphism B W hW
        (pullback.fst g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) ↔
      IsClosedMap (Points.map (pullback.snd q (yoneda.map Z.hom.hom))) := by
  obtain ⟨φ, ψ, hcomm⟩ :=
    exists_homeomorph_spaceRestriction_baseChange B W hW F hF q π hπ Z g
  letI := Stacks.AlgebraicGeometry.Space.pointTopology B W hW
    (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
  letI := Stacks.AlgebraicGeometry.Space.pointTopology B W hW (yoneda.obj Z)
  have hfun : Points.map (pullback.snd q (yoneda.map Z.hom.hom)) =
      ψ ∘ Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (pullback.fst g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) ∘ φ.symm := by
    funext p
    simp only [Function.comp_apply]
    rw [hcomm (φ.symm p), Homeomorph.apply_symm_apply]
  have hfun2 : Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (pullback.fst g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) =
      ψ.symm ∘ Points.map (pullback.snd q (yoneda.map Z.hom.hom)) ∘ φ := by
    funext p
    simp only [Function.comp_apply]
    rw [← hcomm p, Homeomorph.symm_apply_apply]
  change IsClosedMap (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ _) ↔ _
  constructor
  · intro h
    rw [hfun]
    exact ψ.isClosedMap.comp (h.comp φ.symm.isClosedMap)
  · intro h
    rw [hfun2]
    exact ψ.symm.isClosedMap.comp (h.comp φ.isClosedMap)

end HodgeAtoms.Stack.StacksBridge
