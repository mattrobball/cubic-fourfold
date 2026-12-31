module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.witness_alignment
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

open TauCeti.Stack.twoFiberProduct

attribute [local irreducible] stackActionQuotientSlicePresentation

/-- Normalize two mixed witnesses and compare them at every aligned pair of tests. -/
theorem mixedCanonicalWitnessAlignment {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    let q := stackActionQuotientForget G F A
    let P := stackActionQuotientSlicePresentation G F A
    let c := Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q.left a.classifying.left)
    let σF := sliceExtensionTotalComparison P.1
    let E := P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let R := (c ⋙ σF ⋙ E) ⋙ Pseudofunctor.CoGrothendieck.forget _
    let p := a.classifying
    let D := TauCeti.Stack.twoFiberProduct.{1, 0} q.left p.left
    let z := (StackOver.twoFibreProductFst q p).left
    let b := (StackOver.twoFibreProductSnd q p).left
    ∀ (σ₁ σ₂ : R ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (σ₁.app x)) →
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (σ₂.app x)) →
      ∃ L₁ L₂ : StackOver.Hom (StackOver.twoFibreProduct q p) (StackOver.twoFibreProduct q p),
        L₁.left.vcomp b = b ∧ L₂.left.vcomp b = b ∧
        L₁.left.vcomp z = z ∧ L₂.left.vcomp z = z ∧
        ∀ τ : D ⟶ D, ((show D ⟶ D from τ.vcomp L₁.left) ≅ L₂.left) → ∀ x : D.CoGrothendieck,
          ∃ i : c.obj ((Pseudofunctor.CoGrothendieck.map τ).obj x) ≅ c.obj x,
            i.hom.base = 𝟙 x.base ∧
            ((σF ⋙ E).map i.hom).base ≫ σ₂.app x =
              σ₁.app ((Pseudofunctor.CoGrothendieck.map τ).obj x) := by
  intro G H q P c σF E t R p D z b σ₁ σ₂ h₁ h₂
  have twist := mixedCanonicalWitnessTwist a F A
  obtain ⟨L₁, e₁, hz₁, hb₁, hl₁, ht₁⟩ := twist σ₁ h₁
  obtain ⟨L₂, e₂, hz₂, hb₂, hl₂, ht₂⟩ := twist σ₂ h₂
  refine ⟨L₁, L₂, hb₁, hb₂, hz₁, hz₂, ?_⟩
  intro τ θ
  rw [hl₁, hl₂] at θ
  exact mixedWitnessAlignment q p (D₁ := P.1.CoGrothendieck)
    (T := StackActionQuotientTotal G A) σF E (Pseudofunctor.CoGrothendieck.forget _)
    t (mixedCanonicalTorsorMap a F A) σ₁ σ₂ e₁ e₂ ht₁ ht₂ τ θ

end HodgeAtoms.Stack
