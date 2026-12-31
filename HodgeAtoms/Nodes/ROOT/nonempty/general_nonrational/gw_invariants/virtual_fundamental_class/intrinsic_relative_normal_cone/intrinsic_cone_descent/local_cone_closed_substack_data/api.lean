module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

/-- The clauses of `chartClosedImmersionData`, for use outside its defining file. -/
theorem chartClosedImmersionData_iff
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {Base : Scheme.{0}} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (chartQ : LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}) (Q : StackOver c.U)
    (eQ : Q.X.toSchPseudofunctor.CoGrothendieck ≌ chartQ.CoGrothendieck)
    (ι : Q.X.toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor) :
    chartClosedImmersionData model c chartQ Q eQ ι ↔
  letI := c.isClosedImmersion
  let C := (Over.mk c.i.normalConeToBase)
  let Ic : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
  let Vc := model.cotangent c
  let dQ : Ic ⟶ Vc := ⟨model.differential c⟩
  let J := Scheme.fppfTopology.over c.U
  let Aval := (linearFunctionalsPresheaf c.U).obj (op Vc)
  let Bval := (linearFunctionalsPresheaf c.U).obj (op Ic)
  ∃ (hA : Presheaf.IsSheaf J Aval) (hB : Presheaf.IsSheaf J Bval),
    let A : Sheaf J AddCommGrpCat.{0} := ⟨Aval, hA⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨Bval, hB⟩
    let δ : A ⟶ B := ⟨(linearFunctionalsPresheaf c.U).map (Quiver.Hom.op dQ)⟩
    let j : ∀ (T : Over c.U), (T ⟶ C) → B.obj.obj (op T) := fun T z =>
      let z' : T ⟶ (MorphismProperty.Over.forget _ _ c.U).obj c.i.normalConeOver := z
      relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
        (z' ≫ (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver)
    ∃ hQ : chartQ = normalConeQuotientSubstack J A B δ (yoneda.obj C) j,
      letI := normalConeFactorsClosedUnderMapObjInstance J A B δ (yoneda.obj C) j
      let incl : chartQ ⟶ abelianQuotientStack J A B δ :=
        eqToHom hQ ≫ (normalConeObjectProperty J A B δ (yoneda.obj C) j).ι
      let Bscheme := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op Ic)).X
      ∃ (eG : (model.quotient c).X.toSchPseudofunctor.CoGrothendieck ≌
          (abelianQuotientStack J A B δ).CoGrothendieck)
        (iCone : C ⟶ Bscheme),
        (∀ x, (eQ.functor.obj x).base =
          Over.mk (((Q.toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
        (∀ x, (eG.functor.obj x).base =
          Over.mk ((((model.quotient c).toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
        (∀ {x y : Q.X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
          Functor.IsHomLift (Over.forget c.U) m.base (eQ.functor.map m).base) ∧
        (∀ {x y : (model.quotient c).X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
          Functor.IsHomLift (Over.forget c.U) m.base (eG.functor.map m).base) ∧
        AlgebraicGeometry.IsClosedImmersion iCone.left ∧
        (∀ (T : Over c.U) (z : T ⟶ C),
          relativeSpecSymmetricAlgebraPullbackHomEquiv Ic T (z ≫ iCone) =
            ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
              (Scheme.Hom.conormal c.i).obj (𝟙_ T.left.Modules)).symm (j T z)) ∧
        (∃ inc : Pseudofunctor.CoGrothendieck.map ι ⋙ eG.functor ≅
            eQ.functor ⋙ Pseudofunctor.CoGrothendieck.map incl,
          ∀ x, Functor.IsHomLift (Over.forget c.U) (𝟙 x.base) (inc.hom.app x).base) ∧
        IsClosedImmersion (X := Q.X) (Y := (model.quotient c).X) ι ∧
        ∃ aC : (schemeStack C.left).toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor,
          let aN := model.atlas c
          (∀ (T : Over c.U) (t : T ⟶ Bscheme),
            let x := (aN.app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left))
            let tVal := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
              Ic.1 (𝟙_ T.left.Modules) (relativeSpecSymmetricAlgebraPullbackHomEquiv Ic T t)
            ∃ (q : sliceQuotientObjects J A B δ T)
              (e : eG.functor.obj ⟨T.left, x⟩ ≅
                (⟨T, q⟩ : (abelianQuotientStack J A B δ).CoGrothendieck)),
              Nonempty (QuotientObject.Trivialization J A B δ T q tVal) ∧
              Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) e.hom.base) ∧
          (∀ (T : Over c.U) (z : T ⟶ C),
            let x := (aC.app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk z.left))
            ∃ (q : chartQ.obj ⟨op T⟩)
              (e : eQ.functor.obj ⟨T.left, x⟩ ≅ (⟨T, q⟩ : chartQ.CoGrothendieck)),
              Nonempty (QuotientObject.Trivialization J A B δ T
                ((incl.app ⟨op T⟩).toFunctor.obj q) (j T z)) ∧
              Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) e.hom.base) ∧
          let topMap : (schemeStack C.left).toSchPseudofunctor ⟶
              (schemeStack Bscheme.left).toSchPseudofunctor := schemeStackMap iCone.left
          ∃ (square : (topMap ≫ aN) ≅ (aC ≫ ι))
            (cart : Bicategory.Equivalence (schemeStack C.left).toSchPseudofunctor
              (TauCeti.Stack.twoFiberProduct.{1, 0} aN ι))
            (top : cart.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} aN ι ≅ topMap)
            (left : cart.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} aN ι ≅ aC),
            top.hom ▷ aN ≫ square.hom =
              (associator cart.hom (TauCeti.Stack.twoFiberProduct.fst.{1, 0} aN ι) aN).hom ≫
              cart.hom ◁ (twoFibreProductComm aN ι).hom ≫
              (associator cart.hom (TauCeti.Stack.twoFiberProduct.snd.{1, 0} aN ι) ι).inv ≫ left.hom ▷ ι := by
  rfl

/-- Unfolding equation for `coneOverlapAmbientData`. -/
theorem coneOverlapAmbientData_iff
    {B : Scheme.{0}} (base : StackOver B) (atlas : SmoothAtlas base.X.toSchPseudofunctor)
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X base.X}
    (chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (comparison : ∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) w),
      coneQuotientOn chartQ b₀ ⟶ coneQuotientOn chartQ b₁)
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) w) :
    coneOverlapAmbientData base atlas chartQ comparison b₀ b₁ ↔
  ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage W,
    ∀ i : cover.I₀,
      let r := cover.f i
      ∃ hr : Etale r,
        let b₀' := restrictConeChartLift b₀ r hr
        let b₁' := restrictConeChartLift b₁ r hr
        ∃ (common : RelativeConeChartLift (p := p) (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w))
          (ambient : RelativeConeAmbientQuotientComparisonData B b₀' b₁' (chartQ b₀'.chart)
            (chartQ b₁'.chart) (coneQuotientOn chartQ common)),
          ambient.refinementLift = common ∧ ambient.baseStack = base ∧ HEq ambient.atlas atlas ∧
          Nonempty (comparison b₀' common ≅ ambient.equivalence₀.hom) ∧
          Nonempty (comparison b₁' common ≅ ambient.equivalence₁.hom) ∧
          Nonempty (comparison b₀' b₁' ≫ comparison b₁' common ≅ comparison b₀' common) := by
  rfl

end HodgeAtoms.Stack
