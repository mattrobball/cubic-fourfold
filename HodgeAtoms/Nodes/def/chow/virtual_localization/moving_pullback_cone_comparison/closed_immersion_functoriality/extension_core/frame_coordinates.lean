module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_cotangent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import Mathlib.Tactic.Abel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- For an independent frame, adding a boundary to the vector is
absorbed by translating the geometric cone point by the chart tangent. -/
theorem coneSpecialization_frameCoordinates {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) {n : ℕ}
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (s : Fin n → N.carrier.val.obj (op c.point))
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point)
    (m : N.carrier.val.obj (op x)) :
    letI := c.isClosedImmersion
    let T := Over.mk (c.pointBase φ)
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
    let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
      (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s i))
    ∀ (V : QuasicoherentSheaf c.U) (d : c.i.conormal.obj ⟶ V.obj)
      (_ : IsChartCotangentDifferential hS a c V.obj d)
      (_ : Function.Injective F) (u : Fin n → Γ(T.left, ⊤)) (_ : m = -F u)
      (_ : ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj V.obj ⟶ 𝟙_ T.left.Modules,
        δ.val.app (op x) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
            (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i)))),
      ConePointEquationAt c w δ s φ m ↔
        ∃ z : T ⟶ Over.mk c.i.normalConeToBase, ∀ i,
          normalConeSectionValue c.i T z (w i) = u i := by
  let := c.isClosedImmersion
  intro T O F V d hd inj u hm hb
  rw [conePointEquationAt_iff]
  constructor
  · rintro ⟨z,b,he⟩
    obtain ⟨v,hv⟩ := hb b
    obtain ⟨z',hz⟩ := normalConeSectionValue_translate hS a c c.i.conormal.property V d hd T v z
    refine ⟨z', fun i => congrFun (inj (a₁ := fun j => normalConeSectionValue c.i T z' (w j))
      (a₂ := u) ?_) i⟩
    have he' : δ.val.app (op x) b = -F (fun j => normalConeSectionValue c.i T z (w j)) - m := he
    rw [hm] at he'
    have e : F (fun j => normalConeSectionValue c.i T z' (w j)) =
        δ.val.app (op x) b + F (fun j => normalConeSectionValue c.i T z (w j)) := by
      rw [hv]
      unfold F
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [hz]
      exact add_smul (show O from ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
        (T.hom.pullbackSections c.i.conormal.obj ⊤ (w j))) (show O from normalConeSectionValue c.i T z (w j)) _
    rw [e, he']
    abel
  · rintro ⟨z,hz⟩
    refine ⟨z, 0, ?_⟩
    rw [map_zero, hm]
    change 0 = -F (fun i => normalConeSectionValue c.i T z (w i)) - -F u
    rw [show (fun i => normalConeSectionValue c.i T z (w i)) = u from funext hz, sub_self]
end HodgeAtoms.Stack
