module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_dm
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_quotient
import TauCeti.AlgebraicGeometry.Noetherian

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {s : ℕ}

local notation "H" => TauCeti.SplitTorus.groupScheme k (ULift (Fin s))
local notation "S" => Spec (CommRingCat.of k)

/-- A stable pair gives an equivariant product presentation of its mixed space
over the quotient of the original stack. -/
theorem equivariantProductPresentation (Z : AffineEquivariantDMStack k s)
    {j d : ℤ} (a : EdidinGrahamStablePair (K := k) s j d) :
    letI := a.pair.action
    letI := a.pair.openTorsor.act
    let z := stackActionQuotientForget H Z.stack Z.action
    ∃ U E : AffineEquivariantDMStack k s,
      U.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj a.pair.openTorsor.E) ∧
      U.action.action = (schemeActionPoints H a.pair.openTorsor.E ⋙
        discreteCat.{u, u + 1}).toPseudofunctor' ∧
      ∃ (f : E.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj H)
          (equivariantChowToPoint Z) (equivariantChowToPoint U))
        (q : StackOver.Hom (stackActionQuotient H E.stack E.action) (a.mixed z)),
        let p := coherentActionFibreProjection (yonedaGrp.obj H)
          (equivariantChowToPoint Z) (equivariantChowToPoint U) f
        (∀ x, (f.app x).toFunctor.IsEquivalence) ∧
        (∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
        ∃ c : Pseudofunctor.StrongTrans.Modification
          (q.left.vcomp (a.toQuotient z).left)
          (stackActionQuotientMap H E.stack Z.stack E.action Z.action p).left,
          ∀ x, IsIso (c.app x) := by
  letI := a.pair.action
  letI := a.pair.openTorsor.act
  obtain ⟨XU, AU, hXU, hAU, -⟩ := stackActionQuotient_ofScheme H a.pair.openTorsor.E
  have hDM : IsSeparatedDMFiniteType (StackOver.ofSlice XU.val XU.property.1 XU.property.2) := by
    let V := AffineSpace (ULift.{u} (Fin a.pair.dimension)) S
    have h : a.pair.openTorsor.E.hom = a.pair.openTorsor.eps.left ≫ (V ↘ S) :=
      a.pair.openTorsor.eps.w.symm
    have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
    have : SmoothOfRelativeDimension a.pair.dimension (V ↘ S) :=
      AffineSpace.smoothOfRelativeDimension_fin a.pair.dimension
    have : AlgebraicGeometry.IsNoetherian S := AlgebraicGeometry.IsNoetherian.mk
    have : AlgebraicGeometry.IsNoetherian V :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ S)
    have : IsSeparated a.pair.openTorsor.E.hom := by rw [h]; infer_instance
    have : LocallyOfFiniteType a.pair.openTorsor.E.hom := by rw [h]; infer_instance
    have : QuasiCompact a.pair.openTorsor.E.hom := by
      refine ⟨fun _ _ _ => ?_⟩
      exact a.pair.openTorsor.eps.left.isOpenEmbedding.isInducing.isCompact_iff.mpr
        (@TopologicalSpace.NoetherianSpace.isCompact _ _
          (AlgebraicGeometry.IsNoetherian.noetherianSpace (X := V)) _)
    exact representedSliceDMFiniteType a.pair.openTorsor.E XU hXU
  let U : AffineEquivariantDMStack k s := ⟨XU, AU, hDM⟩
  obtain ⟨E, hE⟩ := equivariantDMStack_twoFibreProduct_exists Z U (equivariantChowPoint s)
    (equivariantChowToPoint Z) (equivariantChowToPoint U)
  have hp : ∃ f : E.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1}
      (yonedaGrp.obj H) (equivariantChowToPoint Z) (equivariantChowToPoint U),
      ∀ x, (f.app x).toFunctor.IsEquivalence := by
    rw [← hE]
    exact ⟨Pseudofunctor.StrongTrans.id _, fun _ => by change (𝟭 _).IsEquivalence; infer_instance⟩
  obtain ⟨f, hf⟩ := hp
  obtain ⟨q, hq, hc⟩ := equivariantProductQuotient_mixed Z U E a hAU f hf
  exact ⟨U, E, hXU, hAU, f, q, hf, hq, hc⟩

end HodgeAtoms.Stack
