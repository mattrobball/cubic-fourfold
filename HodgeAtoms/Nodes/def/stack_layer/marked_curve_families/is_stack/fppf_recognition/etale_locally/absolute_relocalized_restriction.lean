module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBaseRestriction

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over the terminal integer scheme, extending the relative restriction forgets
only the redundant factorization, and recovers the actual absolute restriction. -/
@[blueprint "absolute_relocalized_restriction"]
theorem absolute_relocalized_restriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) (T : Scheme.{u}) (hT : B.Contains T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT
      (StacksBridge.spaceRestriction B T hT X π).toFunctor) :
    let g : B.obj hT ⟶ B.obj hZ := ObjectProperty.homMk (specULiftZIsTerminal.from T)
    let D := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T Stacks.AlgebraicGeometry.integerBase hT hZ g).obj ⟨_, hG⟩
    ∃ eX : D.obj.left ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X,
      ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : D.obj.left.obj (op V)),
        π.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj V))
            (eX.hom.app (op V) x) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (D.obj.hom.app (op V) x) := by
  let g : B.obj hT ⟶ B.obj hZ := ObjectProperty.homMk (specULiftZIsTerminal.from T)
  let G : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT :=
    ⟨(StacksBridge.spaceRestriction B T hT X π).toFunctor, hG⟩
  let K := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ
  let R := (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).obj G.obj
  let e : R ≅ K.op ⋙ X := NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun x => x.1.2.1
      invFun := fun x =>
        ⟨⟨ObjectProperty.homMk (π.app (op (K.obj V.unop)) x),
          ⟨x, (StacksBridge.mem_spaceRestriction_iff B T hT X π _ _).mpr rfl⟩⟩,
          by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _⟩
      left_inv := by
        rintro ⟨⟨ψ, ⟨x, hx⟩⟩, hψ⟩
        have hx' : ObjectProperty.homMk (π.app (op (K.obj V.unop)) x) = ψ := by
          apply ObjectProperty.hom_ext
          exact (StacksBridge.mem_spaceRestriction_iff B T hT X π _ _).mp hx
        apply Subtype.ext
        apply Sigma.ext hx'
        apply (Subtype.heq_iff_coe_eq (fun y => by dsimp only; rw [hx'])).mpr
        rfl
      right_inv := fun _ => rfl })
    (by intro V W f; ext x; rfl)
  let E := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B T Stacks.AlgebraicGeometry.integerBase hT hZ g).app G
  refine ⟨E ≪≫ e, ?_⟩
  intro V x
  have h := Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor_hom_app_forgetIso_inv_app
    B T Stacks.AlgebraicGeometry.integerBase hT hZ g G (op V) (E.hom.app (op V) x)
  have hinv : E.inv.app (op V) (E.hom.app (op V) x) = x :=
    ConcreteCategory.congr_hom (E.hom_inv_id_app (op V)) x
  change (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T Stacks.AlgebraicGeometry.integerBase hT hZ g).obj G).obj.hom.app (op V))
    (E.inv.app (op V) (E.hom.app (op V) x)) = _ at h
  rw [hinv] at h
  change π.app (op (K.obj V)) ((E.hom.app (op V) x).1.2.1) = _
  calc
    _ = B.inclusion.map (E.hom.app (op V) x).1.1 :=
      (StacksBridge.mem_spaceRestriction_iff B T hT X π _ _).mp
        (E.hom.app (op V) x).1.2.2
    _ = _ := (congrArg K.map h).symm

end HodgeAtoms.Stack
