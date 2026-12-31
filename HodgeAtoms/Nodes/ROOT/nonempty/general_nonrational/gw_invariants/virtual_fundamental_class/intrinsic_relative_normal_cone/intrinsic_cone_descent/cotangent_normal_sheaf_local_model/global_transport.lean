module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The predicate that the chosen global scalar sections and comparison
isomorphisms obey zero-section compatibility and restriction naturality.
Both diagrams are in the total category of `Pflat`. -/
def normalGlobalScalarCoherence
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
          (normalZeroCmp z).hom) ∧
  (∀ {z w : N.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) (s : Γ(w.base, ⊤)),
    let s' := f.base.appTop s
    let e := normalModel.map f
    ∃ hRes : normalScalar z s' = O.obj.map e.base.op (normalScalar w s),
      normalModel.map (normalActionScaledArrow action f s) ≫ (normalScalarCmp w s).hom =
        (normalScalarCmp z s').hom ≫
          normalPicardScaledArrowFrom linearFlat e (normalScalar w s) (normalScalar z s') hRes)


end HodgeAtoms.Stack
