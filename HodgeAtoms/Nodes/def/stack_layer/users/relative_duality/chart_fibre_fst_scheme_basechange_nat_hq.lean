module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}}
  {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (T : Scheme.{u}) (t : yoneda.obj T ⟶ U₁.V.obj)
  (R : SpaceRep U₂.v
    (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v))

/-- The fibre-product map sends the base-change point to the triple formed from the restricted
2-fibre-product object. -/
@[blueprint "chart_fibre_fst_scheme_basechange_nat_hq"]
theorem chartFibreFst_schemeBaseChangeNat_hq {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
    (x : R.space.obj b) :
    let qB : CategoricalPullback (U₁.v.app ⟨b⟩).toFunctor (U₂.v.app ⟨b⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (t.app b (R.toBase.app b x))),
        ULift.up (Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst)),
        ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩
    let q' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB
    (chartFibrePresheaf U₁ U₂).map w
      (⟨Discrete.mk (t.app b (R.toBase.app b x)),
        Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst),
        ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor)) =
      (⟨q'.fst.down, q'.snd.down, q'.iso⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor)) := rfl

end HodgeAtoms.Stack
