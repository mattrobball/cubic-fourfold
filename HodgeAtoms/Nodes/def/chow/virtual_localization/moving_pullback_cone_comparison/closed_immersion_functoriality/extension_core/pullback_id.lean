module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Opposite
set_option backward.isDefEq.respectTransparency false in
/-- Pullback along the identity preserves the entire Cartesian presentation of a bundle. -/
theorem stackFiniteLocallyFree_pullback_id_eq {W : StackInGroupoids.{0}} (M : StackFiniteLocallyFreeModule W) :
    stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) M = M := by
  have ext (L N : StackFiniteLocallyFreeModule W)
      (h : L.carrier.val = N.carrier.val)
      (hp : ∀ x, L.pullback x = N.pullback x)
      (he : ∀ x w, HEq ((L.pullbackIso x).hom.app w) ((N.pullbackIso x).hom.app w)) :
      L = N := by
    obtain ⟨⟨c,hc⟩,p,q⟩ := L
    obtain ⟨⟨d,hd⟩,s,t⟩ := N
    change c = d at h
    cases h
    have hps : p = s := funext hp
    cases hps
    have hqt : q = t := by
      funext x
      apply Iso.ext
      ext w : 1
      exact eq_of_heq (he x w)
    cases hqt
    rfl
  have dep {A : Type 1} {B : A → Type 1} (f : ∀ x, B x) {x y : A} (h : x = y) :
      HEq (f x) (f y) := by cases h; rfl
  have dep0 {A : Type 1} {B : A → Type} (f : ∀ x, B x) {x y : A} (h : x = y) :
      HEq (f x) (f y) := by cases h; rfl
  apply ext
  · rw [stackFiniteLocallyFree_pullback_carrier_val]
    have h := dep (fun t => (PresheafOfModules.pushforward₀ t _).obj M.carrier.val)
      (Pseudofunctor.CoGrothendieck.map_id_eq W.toSchPseudofunctor)
    exact eq_of_heq h
  · intro x; rfl
  · intro x w
    exact dep0 (fun v => (M.pullbackIso x).hom.app v)
      (congrArg (fun f => op (Over.mk f)) (Pseudofunctor.CoGrothendieck.map_id_map w.unop.hom))
end HodgeAtoms.Stack
