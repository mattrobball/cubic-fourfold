module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.simultaneous_bases.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A strict representative through the projected point admits bases on both
ends of the bundle extension, including after restriction to the closed chart. -/
theorem coneSpecialization_strictMatched
    {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hf : IsClosedImmersion f) (e : f ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (B : StackFiniteLocallyFreeModule X) (U : StackFiniteLocallyFreeModule F) (η₀ : StackPoints F)
    (C : RelativeConeEmbeddingChart p) (y : C.U)
    (hy : StackPoints.ofScheme C.toSource y = stackPointsMap f η₀)
    {Good : ∀ W : RelativeConeEmbeddingChart p, W.U → Prop}
    (near : ∀ V : C.U.Opens, y ∈ V → ∃ (W : RelativeConeEmbeddingChart p) (x : W.U),
      (∃ t : W.point ⟶ C.point, Etale t.base ∧ t.base x = y ∧ Set.range t.base ⊆ V) ∧ Good W x) :
    ∃ (W : RelativeConeEmbeddingChart p) (x : W.U) (n l : ℕ)
      (_ : Module.Basis (Fin n) Γ(W.U, ⊤) (B.carrier.val.obj (op W.point))),
      (∀ {a : F.toSchPseudofunctor.CoGrothendieck}
        (_ : (Pseudofunctor.CoGrothendieck.map f).obj a ⟶ W.point),
        Nonempty (Module.Basis (Fin l) Γ(a.base, ⊤) (U.carrier.val.obj (op a)))) ∧
      Good W x := by
  obtain ⟨O,ho,n,l,bases⟩ := coneSpecialization_basisNeighborhood hf e B U C y η₀ hy
  obtain ⟨W,x,⟨t,_,_,ht⟩,hx⟩ := near O ho
  obtain ⟨a,φ,-⟩ := exists_terminal_arrow_of_isClosedImmersion hf W.toSource
  obtain ⟨b⟩ := (bases t φ ht).1
  exact ⟨W,x,n,l,b,fun ψ => (bases t ψ ht).2,hx⟩
end HodgeAtoms.Stack
