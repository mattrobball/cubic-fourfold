module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

universe u

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
def normalScalarOneEquation
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩) : Prop :=
  (∀ z : N.toSchPseudofunctor.CoGrothendieck,
    let y := normalModel.obj z
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι Pflat y.base
    let scaled (a : O.obj.obj (op y.base)) : Pflat.CoGrothendieck :=
      ⟨y.base, (linearFlat.scalar y.base a).obj y.fiber⟩
    ∃ h1 : normalScalar z 1 = 1,
      normalModel.map (IN.map ((action.unitIso z.base).hom.app z.fiber)) ≫
          (normalScalarCmp z 1).hom ≫ eqToHom (congrArg scaled h1) ≫
          IP.map ((linearFlat.scalarOne y.base).hom.app y.fiber) = 𝟙 (normalModel.obj z))

set_option backward.isDefEq.respectTransparency false in
def normalScalarMulEquation
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩) : Prop :=
  (∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
    let y := normalModel.obj z
    let zt : N.toSchPseudofunctor.CoGrothendieck :=
      ⟨z.base, (action.m z.base t).obj z.fiber⟩
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι Pflat y.base
    let scaled (a : O.obj.obj (op y.base)) : Pflat.CoGrothendieck :=
      ⟨y.base, (linearFlat.scalar y.base a).obj y.fiber⟩
    ∃ (hm : normalScalar z (s * t) = normalScalar z s * normalScalar z t)
      (hRes : normalScalar zt s =
        O.obj.map (normalScalarCmp z t).hom.base.op (normalScalar z s)),
      (normalScalarCmp z (s * t)).hom ≫ eqToHom (congrArg scaled hm) ≫
          IP.map ((linearFlat.scalarMul y.base (normalScalar z s)
            (normalScalar z t)).hom.app y.fiber) =
        normalModel.map (IN.map ((action.assocIso z.base s t).hom.app z.fiber)) ≫
          (normalScalarCmp zt s).hom ≫
          normalPicardScaledArrowFrom linearFlat (normalScalarCmp z t).hom
            (normalScalar z s) (normalScalar zt s) hRes)

set_option backward.isDefEq.respectTransparency false in
def normalScalarZeroEquation
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩)
    (normalZeroCmp : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      let y := normalModel.obj z
      letI := linearFlat.monoidal y.base
      normalModel.obj ⟨z.base, (action.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
        ⟨y.base, 𝟙_ (Pflat.obj ⟨op y.base⟩)⟩) : Prop :=
  (∀ z : N.toSchPseudofunctor.CoGrothendieck,
    let y := normalModel.obj z
    letI := linearFlat.monoidal y.base
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι Pflat y.base
    let scaled (a : O.obj.obj (op y.base)) : Pflat.CoGrothendieck :=
      ⟨y.base, (linearFlat.scalar y.base a).obj y.fiber⟩
    ∃ h0 : normalScalar z 0 = 0,
      (normalScalarCmp z 0).hom ≫ eqToHom (congrArg scaled h0) ≫
          IP.map ((linearFlat.scalarZero y.base).hom.app y.fiber) =
        normalModel.map (IN.map ((action.zeroIso z.base).hom.app z.fiber)) ≫
          (normalZeroCmp z).hom)

set_option backward.isDefEq.respectTransparency false in
def normalScalarRestrictionEquation
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩) : Prop :=
  (∀ {z w : N.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) (s : Γ(w.base, ⊤)),
    let s' := f.base.appTop s
    let e := normalModel.map f
    ∃ hRes : normalScalar z s' = O.obj.map e.base.op (normalScalar w s),
      normalModel.map (normalActionScaledArrow action f s) ≫ (normalScalarCmp w s).hom =
        (normalScalarCmp z s').hom ≫
          normalPicardScaledArrowFrom linearFlat e (normalScalar w s) (normalScalar z s') hRes)

set_option backward.isDefEq.respectTransparency false in
theorem normalScalarUnitMulOfEquations
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩)
    (h : normalScalarOneEquation action linearFlat normalModel normalScalar normalScalarCmp)
    (k : normalScalarMulEquation action linearFlat normalModel normalScalar normalScalarCmp) :
    normalGlobalScalarUnitMulCoherence action linearFlat normalModel normalScalar normalScalarCmp :=
  (normalGlobalScalarUnitMulCoherence_iff action linearFlat normalModel normalScalar normalScalarCmp).2 ⟨h, k⟩

set_option backward.isDefEq.respectTransparency false in
theorem normalScalarCoherenceOfEquations
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩)
    (normalZeroCmp : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      let y := normalModel.obj z
      letI := linearFlat.monoidal y.base
      normalModel.obj ⟨z.base, (action.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
        ⟨y.base, 𝟙_ (Pflat.obj ⟨op y.base⟩)⟩)
    (h : normalScalarZeroEquation action linearFlat normalModel normalScalar normalScalarCmp normalZeroCmp)
    (k : normalScalarRestrictionEquation action linearFlat normalModel normalScalar normalScalarCmp) :
    normalGlobalScalarCoherence action linearFlat normalModel normalScalar normalScalarCmp normalZeroCmp :=
  (normalGlobalScalarCoherence_iff action linearFlat normalModel normalScalar normalScalarCmp normalZeroCmp).2 ⟨h, k⟩

end HodgeAtoms.Stack.CotangentLocal
