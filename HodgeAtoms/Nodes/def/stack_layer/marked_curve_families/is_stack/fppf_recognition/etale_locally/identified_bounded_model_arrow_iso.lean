module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.absolute_relocalized_restriction

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The actual bounded model is isomorphic, as an arrow, to the canonical relative
restriction extended to the integer base. This uses no geometric property bridge. -/
@[blueprint "identified_bounded_model_arrow_iso"]
theorem identified_bounded_model_arrow_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) {T : Scheme.{u}}
    (T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (X₀ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase hZ)
    (r : X₀ ⟶ Stacks.AlgebraicGeometry.schemeSpace T₀) (X : SchemePresheaf.{u})
    (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (eT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj T₀ ≅ T)
    (eX : X₀.obj ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X)
    (hcompat : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : X₀.obj.obj (op V)),
      π.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj V))
          (eX.hom.app (op V) x) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (r.hom.app (op V) x) ≫ eT.hom)
    (p : EtalePresentation X) (hp : B.Contains p.U) :
    let hT : B.Contains T := B.contains_of_mono eT.inv T₀.left.property
    let g : B.obj hT ⟶ B.obj hZ := ObjectProperty.homMk (specULiftZIsTerminal.from T)
    let T₁ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ := Over.mk g
    let hG := StacksBridge.isAlgebraicSpace_spaceRestriction B T hT X hX π p hp
    let G : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT :=
      ⟨(StacksBridge.spaceRestriction B T hT X π).toFunctor, hG⟩
    let D := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T Stacks.AlgebraicGeometry.integerBase hT hZ g).obj G
    let q := Stacks.AlgebraicGeometry.algebraicSpaceMap B Stacks.AlgebraicGeometry.integerBase hZ T₁ D
    ∃ (E : D.obj.left ≅ X₀.obj) (eB : T₁ ≅ T₀),
      E.hom ≫ r.hom = q.hom ≫ yoneda.map eB.hom := by
  have hT : B.Contains T := B.contains_of_mono eT.inv T₀.left.property
  let g : B.obj hT ⟶ B.obj hZ := ObjectProperty.homMk (specULiftZIsTerminal.from T)
  let T₁ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ := Over.mk g
  have hG := StacksBridge.isAlgebraicSpace_spaceRestriction B T hT X hX π p hp
  let G : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT :=
    ⟨(StacksBridge.spaceRestriction B T hT X π).toFunctor, hG⟩
  let D := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T Stacks.AlgebraicGeometry.integerBase hT hZ g).obj G
  let q := Stacks.AlgebraicGeometry.algebraicSpaceMap B Stacks.AlgebraicGeometry.integerBase hZ T₁ D
  let K := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ
  obtain ⟨eC, heC⟩ := absolute_relocalized_restriction B hZ T hT X π hG
  let E : D.obj.left ≅ X₀.obj := eC ≪≫ eX.symm
  let eB : T₁ ≅ T₀ := Over.isoMk (ObjectProperty.isoMk _ eT.symm)
    (by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _)
  have hE (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : D.obj.left.obj (op V)) :
      eX.hom.app (op V) (E.hom.app (op V) x) = eC.hom.app (op V) x := by
    have h : E.hom ≫ eX.hom = eC.hom := by simp [E]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) x
  have hsq : E.hom ≫ r.hom = q.hom ≫ yoneda.map eB.hom := by
    ext V x
    apply K.map_injective
    apply (cancel_mono eT.hom).mp
    calc
      _ = π.app (op (K.obj V.unop)) (eX.hom.app V (E.hom.app V x)) :=
        (hcompat V.unop _).symm
      _ = π.app (op (K.obj V.unop)) (eC.hom.app V x) := by rw [hE]
      _ = K.map (q.hom.app V x) := heC V.unop x
      _ = _ := by
        change K.map (q.hom.app V x) = K.map (q.hom.app V x ≫ eB.hom) ≫ eT.hom
        rw [K.map_comp]
        change _ = (K.map (q.hom.app V x) ≫ eT.inv) ≫ eT.hom
        simp
  exact ⟨E, eB, hsq⟩

end HodgeAtoms.Stack
