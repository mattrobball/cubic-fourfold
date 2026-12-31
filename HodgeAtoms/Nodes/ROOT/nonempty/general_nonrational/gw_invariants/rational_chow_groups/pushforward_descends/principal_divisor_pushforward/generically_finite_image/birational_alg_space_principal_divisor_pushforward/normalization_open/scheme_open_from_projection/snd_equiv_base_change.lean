module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the second projection `X ×_Y V ⟶ V` is an equivalence on every fibre, then so is the second
projection `X ×_Y W ⟶ W` for the composite `W ⟶ V ⟶ Y`. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.snd_equiv_base_change"]
theorem twoFibreProductSnd_isEquivalence_vcomp {X Y V W : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (j : StackInGroupoids.Hom V Y)
    (k : StackInGroupoids.Hom W V)
    (hProj : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p j).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p (k.vcomp j)).app ⟨b⟩).toFunctor.IsEquivalence := by
  intro b
  have h : (Limits.CategoricalPullback.π₂ (p.app ⟨b⟩).toFunctor
      (j.app ⟨b⟩).toFunctor).IsEquivalence := hProj b
  have key : (Limits.CategoricalPullback.π₂ (p.app ⟨b⟩).toFunctor
      ((k.app ⟨b⟩).toFunctor ⋙ (j.app ⟨b⟩).toFunctor)).IsEquivalence := by
    set F := (p.app ⟨b⟩).toFunctor with hF
    set G := (j.app ⟨b⟩).toFunctor with hG
    set K := (k.app ⟨b⟩).toFunctor with hK
    refine ⟨?_, ?_, ?_⟩
    · -- faithful: lift both morphisms to `F ⊡ G` and use faithfulness there
      refine ⟨fun {x y} f g hfg => ?_⟩
      have hsnd : f.snd = g.snd := hfg
      have h1 : (Limits.CategoricalPullback.π₂ F G).map
          (⟨f.fst, K.map f.snd, f.w⟩ :
            (⟨x.fst, K.obj x.snd, x.iso⟩ : Limits.CategoricalPullback F G) ⟶
              (⟨y.fst, K.obj y.snd, y.iso⟩ : Limits.CategoricalPullback F G)) =
          (Limits.CategoricalPullback.π₂ F G).map
          (⟨g.fst, K.map g.snd, g.w⟩ :
            (⟨x.fst, K.obj x.snd, x.iso⟩ : Limits.CategoricalPullback F G) ⟶
              (⟨y.fst, K.obj y.snd, y.iso⟩ : Limits.CategoricalPullback F G)) := by
        simp only [Limits.CategoricalPullback.π₂_map]
        rw [hsnd]
      have h2 := h.faithful.map_injective h1
      have h3 : Limits.CategoricalPullback.Hom.fst
          (⟨f.fst, K.map f.snd, f.w⟩ :
            (⟨x.fst, K.obj x.snd, x.iso⟩ : Limits.CategoricalPullback F G) ⟶
              (⟨y.fst, K.obj y.snd, y.iso⟩ : Limits.CategoricalPullback F G)) =
          Limits.CategoricalPullback.Hom.fst
            (⟨g.fst, K.map g.snd, g.w⟩ :
              (⟨x.fst, K.obj x.snd, x.iso⟩ : Limits.CategoricalPullback F G) ⟶
                (⟨y.fst, K.obj y.snd, y.iso⟩ : Limits.CategoricalPullback F G)) :=
        congrArg _ h2
      exact Limits.CategoricalPullback.hom_ext h3 hsnd
    · -- full: solve for the lift of `K ψ` in `F ⊡ G`
      refine ⟨fun {x y} ψ => ?_⟩
      obtain ⟨g, hg⟩ := h.full.map_surjective
        (X := (⟨x.fst, K.obj x.snd, x.iso⟩ : Limits.CategoricalPullback F G))
        (Y := (⟨y.fst, K.obj y.snd, y.iso⟩ : Limits.CategoricalPullback F G)) (K.map ψ)
      have gsnd : g.snd = K.map ψ := hg
      refine ⟨⟨g.fst, ψ, ?_⟩, ?_⟩
      · have gw := g.w
        rw [gsnd] at gw
        exact gw
      · rfl
    · -- essentially surjective: hit `K c` in `F ⊡ G` and transport the iso through `G`
      refine ⟨fun c => ?_⟩
      obtain ⟨x', hx'⟩ := h.essSurj.mem_essImage (K.obj c)
      obtain ⟨i⟩ := hx'
      exact ⟨⟨x'.fst, c, x'.iso ≪≫ G.mapIso i⟩, ⟨Iso.refl c⟩⟩
  exact key

end HodgeAtoms.Stack
