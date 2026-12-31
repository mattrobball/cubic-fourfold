module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.low_alignment
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_alignment
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.projection_inverse
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed.api
public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
/-- Under the projection rigidity hypothesis in ranks one and two, the comparison of two torsor witnesses can be made by an equivalence preserving both projections up to isomorphism. -/
theorem mixedAlignedProjection
    {m : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m)))) F.val) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m))
    let H := quotientSlice T.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget T F A
    let P := stackActionQuotientSlicePresentation T F A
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
    (∀ L : StackOver.Hom (StackOver.twoFibreProduct q p) (StackOver.twoFibreProduct q p),
      L.left.vcomp z = z → L.left.vcomp b = b → L.left.IsFiberwiseEquiv) →
    ∀ (σ₁ σ₂ : R ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (σ₁.app x)) →
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (σ₂.app x)) →
      ∃ τ : StackOver.Hom (StackOver.twoFibreProduct q p) (StackOver.twoFibreProduct q p), τ.left.vcomp b = b ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct q p).X.toSchPseudofunctor)
          (G := (stackActionQuotient T F A).X.toSchPseudofunctor)) (τ.left.vcomp z) z) ∧ τ.left.IsFiberwiseEquiv ∧
        ∀ x : D.CoGrothendieck,
          ∃ i : c.obj ((Pseudofunctor.CoGrothendieck.map τ.left).obj x) ≅ c.obj x,
            i.hom.base = 𝟙 x.base ∧
            ((σF ⋙ E).map i.hom).base ≫ σ₂.app x =
              σ₁.app ((Pseudofunctor.CoGrothendieck.map τ.left).obj x) := by
  intro T H q P c σF E t R p D z b hlow σ₁ σ₂ h₁ h₂
  have hh := mixedCanonicalWitnessAlignment a F A σ₁ σ₂ h₁ h₂
  refine hh.elim fun L₁ h => h.elim fun L₂ hL => ?_
  have he₁ := hlow L₁ hL.2.2.1 hL.1
  have he₂ := hlow L₂ hL.2.2.2.1 hL.2.1
  have hτ := mixedProjectionTwist_inverse_equiv
    (StackOver.twoFibreProductFst q p) b L₁ L₂ hL.1 hL.2.1
    ⟨eqToIso hL.2.2.1⟩ ⟨eqToIso hL.2.2.2.1⟩ he₁ he₂
  exact hτ.elim fun τ h => ⟨τ, h.1, h.2.2.1, h.2.1, hL.2.2.2.2 τ.left h.2.2.2.some⟩

end HodgeAtoms.Stack
