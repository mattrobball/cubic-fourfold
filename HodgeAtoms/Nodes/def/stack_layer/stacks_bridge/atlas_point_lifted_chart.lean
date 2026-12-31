module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Size.Cutoff

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `P` be a presheaf of sets on all schemes with two morphisms `p₁ p₂ : P ⟶ h_U` to the functor
of points of a scheme `U`, and `π` an étale presentation of `P`. Let `s₁ : W' ⟶ U`,
`s₂ : V' ⟶ U` be morphisms of schemes. If `π.U`, `W'` and `V'` lie in the big fppf site `B`, then
some scheme `Y` of `B` has a morphism `h_Y ⟶ h_{W'} ×_{s₁, p₁} P ×_{p₂, s₂} h_{V'}` that is
representable by schemes, étale and surjective (for instance `Y = W' ×_U π.U ×_U V'`, the base
change of `π`). -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_lifted_chart"]
theorem exists_chart_lifted_overlap (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {P : SchemePresheaf.{u}}
    {U : Scheme.{u}} (p₁ p₂ : P ⟶ yoneda.obj U) (π : EtalePresentation P)
    {W' V' : Scheme.{u}} (s₁ : W' ⟶ U) (s₂ : V' ⟶ U)
    (hπ : B.Contains π.U) (hW' : B.Contains W') (hV' : B.Contains V') :
    ∃ (Y : Scheme.{u}) (y : yoneda.obj Y ⟶
        pullback (pullback.snd (yoneda.map s₁) p₁ ≫ p₂) (yoneda.map s₂)),
      B.Contains Y ∧ MorphismProperty.presheaf @Etale y ∧ MorphismProperty.presheaf @Surjective y := by
  let q₁ : π.U ⟶ U := yoneda.preimage (π.a ≫ p₁)
  let q₂ : π.U ⟶ U := yoneda.preimage (π.a ≫ p₂)
  have hq₁ : yoneda.map q₁ = π.a ≫ p₁ := yoneda.map_preimage _
  have hq₂ : yoneda.map q₂ = π.a ≫ p₂ := yoneda.map_preimage _
  let h₁₁ : yoneda.obj (pullback s₁ q₁) ⟶ pullback (yoneda.map s₁) p₁ :=
    pullback.lift (yoneda.map (pullback.fst s₁ q₁)) (yoneda.map (pullback.snd s₁ q₁) ≫ π.a) (by
      rw [Category.assoc, ← hq₁, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
  have hh₁₁ : h₁₁ ≫ pullback.snd (yoneda.map s₁) p₁ = yoneda.map (pullback.snd s₁ q₁) ≫ π.a :=
    pullback.lift_snd _ _ _
  let k : yoneda.obj (pullback (pullback.snd s₁ q₁ ≫ q₂) s₂) ⟶
      pullback (pullback.snd (yoneda.map s₁) p₁ ≫ p₂) (yoneda.map s₂) :=
    pullback.lift (yoneda.map (pullback.fst (pullback.snd s₁ q₁ ≫ q₂) s₂) ≫ h₁₁)
      (yoneda.map (pullback.snd (pullback.snd s₁ q₁ ≫ q₂) s₂)) (by
        rw [Category.assoc, reassoc_of% hh₁₁, ← hq₂, ← yoneda.map_comp, ← yoneda.map_comp,
          ← yoneda.map_comp, pullback.condition])
  have hA : IsPullback h₁₁ (yoneda.map (pullback.snd s₁ q₁))
      (pullback.snd (yoneda.map s₁) p₁) π.a := by
    refine IsPullback.of_right ?_ hh₁₁ (IsPullback.of_hasPullback (yoneda.map s₁) p₁)
    rw [pullback.lift_fst, ← hq₁]
    exact (IsPullback.of_hasPullback s₁ q₁).map yoneda
  have hB : IsPullback k (yoneda.map (pullback.fst (pullback.snd s₁ q₁ ≫ q₂) s₂))
      (pullback.fst (pullback.snd (yoneda.map s₁) p₁ ≫ p₂) (yoneda.map s₂)) h₁₁ := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (pullback.snd (yoneda.map s₁) p₁ ≫ p₂) (yoneda.map s₂)).flip
    rw [pullback.lift_snd, reassoc_of% hh₁₁, ← hq₂, ← yoneda.map_comp]
    exact ((IsPullback.of_hasPullback (pullback.snd s₁ q₁ ≫ q₂) s₂).map yoneda).flip
  have hP := hB.paste_vert hA
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact ⟨_, k, Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hW' hπ) hV',
    MorphismProperty.of_isPullback hP.flip π.isEtaleAtlas.etale,
    MorphismProperty.of_isPullback hP.flip π.isEtaleAtlas.surjective⟩

end HodgeAtoms.Stack.StacksBridge
