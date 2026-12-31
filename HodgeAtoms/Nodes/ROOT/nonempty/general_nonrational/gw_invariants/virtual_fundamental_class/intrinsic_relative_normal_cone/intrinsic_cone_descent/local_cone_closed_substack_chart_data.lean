module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.model_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.translation_quotient_comparison.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.translation_quotient_comparison.model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_cone_action_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

attribute [local instance] ClosedSubstack.isClosedUnderMapObj

/-- A lift over identities through a pseudofunctor map is still one after composing that map
with an identity. -/
private theorem exists_iso_coGrothendieckMap_id_comp {C D K : Type*} [Category* C] [Category* D]
    [Category* K] {H G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}} (N : H ⟶ G) (p : C ⥤ D) (d : K → D)
    (L : K ⥤ G.CoGrothendieck) (R : K ⥤ H.CoGrothendieck)
    (h : ∃ inc : L ≅ R ⋙ Pseudofunctor.CoGrothendieck.map N,
      ∀ x, Functor.IsHomLift p (𝟙 (d x)) (inc.hom.app x).base) :
    ∃ inc : L ≅ R ⋙ Pseudofunctor.CoGrothendieck.map (𝟙 H ≫ N),
      ∀ x, Functor.IsHomLift p (𝟙 (d x)) (inc.hom.app x).base := by
  have e : Pseudofunctor.CoGrothendieck.map (𝟙 H ≫ N) = Pseudofunctor.CoGrothendieck.map N := by
    rw [Pseudofunctor.CoGrothendieck.map_comp_eq, Pseudofunctor.CoGrothendieck.map_id_eq,
      Functor.id_comp]
  rw [e]
  exact h

/-- The stack over the chart underlying a closed substack of the model quotient. -/
private abbrev coneStackOver
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (V : ClosedSubstack (model.quotient c).X) : StackOver c.U :=
  ⟨V.toStack, show V.toStack.toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor from
    V.objects.ι ≫ (model.quotient c).toBase⟩

/-- The atlas points of a chart quotient that lie in a closed substack are the points of the
normal cone. -/
private def ConeAtlasPoints
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (V : ClosedSubstack (model.quotient c).X) : Prop :=
  letI := c.isClosedImmersion
  let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
  let cone := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
  let iCone : Over.mk c.i.normalConeToBase ⟶
      (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj
        ((relativeSpec c.U).obj (op ((symmetricAlgebra c.U).obj c.i.conormal))) :=
    (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver
  let iC : c.i.normalCone ⟶ cone.left := iCone.left
  ∀ (T : Scheme.{0}) (t : T ⟶ cone.left),
    V.objects.prop ⟨op T⟩
        (((model.atlas c).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) ↔
      ∃ z : T ⟶ c.i.normalCone, z ≫ iC = t

/-- The closed immersion data of one chart, for any chart quotient which is the normal cone
quotient substack of the model's differential and is a stack. -/
private theorem coneChartClosedImmersion
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (quotientScalar : model.HasScalarPresentation c)
    (chartQ : LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (hstack : chartQ.IsStack (Scheme.fppfTopology.over c.U))
    (hchart : letI := c.isClosedImmersion
      let Ic : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
      let J := Scheme.fppfTopology.over c.U
      let Aval := (linearFunctionalsPresheaf c.U).obj (op (model.cotangent c))
      let Bval := (linearFunctionalsPresheaf c.U).obj (op Ic)
      ∃ (hA : Presheaf.IsSheaf J Aval) (hB : Presheaf.IsSheaf J Bval),
        let A : Sheaf J AddCommGrpCat.{0} := ⟨Aval, hA⟩
        let B : Sheaf J AddCommGrpCat.{0} := ⟨Bval, hB⟩
        let δ : A ⟶ B := ⟨(linearFunctionalsPresheaf c.U).map
          (Quiver.Hom.op (⟨model.differential c⟩ : Ic ⟶ model.cotangent c))⟩
        let j : ∀ (T : Over c.U), (T ⟶ Over.mk c.i.normalConeToBase) → B.obj.obj (op T) :=
          fun T z => relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
            (z ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map
              c.i.normalConeToNormalSheafOver)
        chartQ = normalConeQuotientSubstack J A B δ (yoneda.obj (Over.mk c.i.normalConeToBase)) j) :
    ∃ (V : ClosedSubstack (model.quotient c).X)
      (eQ : V.toStack.toSchPseudofunctor.CoGrothendieck ≌ chartQ.CoGrothendieck),
      chartClosedImmersionData model c chartQ
          (coneStackOver model c V) eQ V.objects.ι ∧
        ConeAtlasPoints model c V := by
  let := c.isClosedImmersion
  let Ic : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
  let J := Scheme.fppfTopology.over c.U
  let Aval := (linearFunctionalsPresheaf c.U).obj (op (model.cotangent c))
  let Bval := (linearFunctionalsPresheaf c.U).obj (op Ic)
  obtain ⟨hA, hB, hQ⟩ := hchart
  let A : Sheaf J AddCommGrpCat.{0} := ⟨Aval, hA⟩
  let B : Sheaf J AddCommGrpCat.{0} := ⟨Bval, hB⟩
  let δ : A ⟶ B := ⟨(linearFunctionalsPresheaf c.U).map
    (Quiver.Hom.op (⟨model.differential c⟩ : Ic ⟶ model.cotangent c))⟩
  let C : Over c.U := Over.mk c.i.normalConeToBase
  let Bs := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op Ic)).X
  let iCone : C ⟶ Bs :=
    (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver
  let j : ∀ (T : Over c.U), (T ⟶ C) → B.obj.obj (op T) :=
    fun T z => relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T (z ≫ iCone)
  change chartQ = normalConeQuotientSubstack J A B δ (yoneda.obj C) j at hQ
  subst hQ
  have hci : AlgebraicGeometry.IsClosedImmersion iCone.left := by
    have h : iCone.left = c.i.normalConeToNormalSheaf :=
      Scheme.Hom.normalConeToNormalSheafOver_left c.i
    rw [h]
    exact Scheme.Hom.isClosedImmersion_normalConeToNormalSheaf c.i
  have : Mono iCone := Over.mono_of_mono_left iCone
  have hE : ∀ (T : Over c.U) (a b : T ⟶ Bs),
      relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T a =
        relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T b → a = b := fun T a b h =>
    (relativeSpecSymmetricAlgebraHomEquiv c.i.conormal T).injective
      ((relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal T a).symm.trans
        (h.trans (relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal T b)))
  have hinj : ∀ T, Function.Injective (j T) := fun T _ _ h =>
    (cancel_mono iCone).1 (hE T _ _ h)
  have hnat : ∀ {W T : Over c.U} (g : W ⟶ T) (z : T ⟶ C),
      j W (g ≫ z) = B.obj.map g.op (j T z) := fun g z => by
    refine (congrArg (relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal _)
      (Category.assoc g z iCone)).trans ?_
    exact relativeSpecSymmetricAlgebraHomAddEquiv_comp _ g (z ≫ iCone)
  have htrans : ∀ (W : Over c.U) (φ : A.obj.obj (op W)) (z : W ⟶ C),
      ∃ z', j W z' = δ.hom.app (op W) φ + j W z := fun W φ z =>
    model.normalCone_translation_stable c W φ z
  have htval : ∀ (T : Over c.U) (t : T ⟶ Bs),
      (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
          Ic.1 (𝟙_ T.left.Modules) (relativeSpecSymmetricAlgebraPullbackHomEquiv Ic T t) =
        relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T t := fun T t => by
    refine (congrArg _ (relativeSpecSymmetricAlgebraPullbackHomEquiv_apply Ic T t)).trans ?_
    refine (Equiv.apply_symm_apply _ _).trans ?_
    exact (relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal T t).symm
  obtain ⟨eG, hbase, hlift, hat⟩ :=
    exists_modelQuotient_abelianComparison model c quotientScalar hA hB
  obtain ⟨hsm, hsur, -, -⟩ := quotientScalar.atlas_facts
  have hat' : ∀ (T : Over c.U) (t : T ⟶ Bs),
      ∃ (q : sliceQuotientObjects J A B δ T)
        (e' : eG.functor.obj ⟨T.left, ((model.atlas c).app ⟨op T.left⟩).toFunctor.obj
            ⟨⟨t.left⟩⟩⟩ ≅ (⟨T, q⟩ : (abelianQuotientStack J A B δ).CoGrothendieck)),
        Nonempty (QuotientObject.Trivialization J A B δ T q
          (relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T t)) ∧
          Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) e'.hom.base := fun T t => by
    obtain ⟨q, e', ⟨τ⟩, h⟩ := hat T t
    rw [htval] at τ
    exact ⟨q, e', ⟨τ⟩, h⟩
  have key := normalConeFactors_atlasPoint_iff ⟨(model.quotient c).X, (model.quotient c).toBase⟩
    A B δ C Bs iCone (fun T t => relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T t)
    (fun T _ _ h => hE T _ _ h) j (fun _ _ => rfl) hinj hnat htrans eG (model.atlas c) hat'
  obtain ⟨V, eQ, ι, hobj, hι, hQbase, hQlift, ⟨inc, hinc⟩, hcl, aC, square, cart, top, left,
      hcoh⟩ :=
    exists_coneClosedSubstack (model.quotient c) A B δ C j hstack eG hbase hlift
      ⟨Bs.left, model.atlas c, hsm, hsur⟩ iCone.left key
  obtain rfl := hι V.isClosedUnderMapObj
  refine ⟨V, eQ, ?_, fun T t => (hobj T _).trans (key T t)⟩
  have : (normalConeObjectProperty J A B δ (yoneda.obj C) j).IsClosedUnderMapObj :=
    normalConeFactorsClosedUnderMapObjInstance J A B δ (yoneda.obj C) j
  refine (chartClosedImmersionData_iff model c _ (coneStackOver model c V) eQ
    V.objects.ι).2
    ⟨hA, hB, rfl, eG, iCone, hQbase, hbase, hQlift, hlift, hci, fun T z => ?_,
      exists_iso_coGrothendieckMap_id_comp _ (Over.forget c.U) (fun x : V.toStack.toSchPseudofunctor.CoGrothendieck => x.base) _ _
        ⟨inc, hinc⟩, hcl, aC, hat, ?_, square, cart, top, left, hcoh⟩
  · refine (relativeSpecSymmetricAlgebraPullbackHomEquiv_apply Ic T _).trans ?_
    exact congrArg _ (relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal T _).symm
  · exact exists_trivialization_coneSubstack_point
      ⟨(model.quotient c).X, (model.quotient c).toBase⟩
      A B δ C Bs iCone (fun T t => relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T t)
      (fun T _ _ h => hE T _ _ h) j (fun _ _ => rfl) hinj hnat htrans eG hlift V.toStack
      V.objects.ι eQ inc hinc (model.atlas c) hat' aC
      (fun T z => (square.hom.as.app ⟨op T.left⟩).toNatTrans.app ⟨⟨z.left⟩⟩)

/-- The cone substack of a chart carries the restricted action, and maps equivariantly into the
model's normal stack by a closed immersion. -/
private theorem coneChartAction
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (quotientScalar : model.HasScalarPresentation c)
    (V : ClosedSubstack (model.quotient c).X)
    (hV : letI := c.isClosedImmersion
      let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
      let cone := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
      let iCone : Over.mk c.i.normalConeToBase ⟶
          (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj
            ((relativeSpec c.U).obj (op ((symmetricAlgebra c.U).obj c.i.conormal))) :=
        (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver
      let iC : c.i.normalCone ⟶ cone.left := iCone.left
      ∀ (T : Scheme.{0}) (t : T ⟶ cone.left),
        V.objects.prop ⟨op T⟩
            (((model.atlas c).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) ↔
          ∃ z : T ⟶ c.i.normalCone, z ≫ iC = t) :
    ∃ (action : PointedContractingA1Action (schemeStack c.U) (coneStackOver model c V).X
        (coneStackOver model c V).toBase (schemeStackMap (model.ground c)))
      (E : EquivariantMorphism action (model.quotientAction c)),
      E.φ = V.objects.ι ∧
        IsClosedImmersion (X := V.toStack)
          (Y := twoFibreProductStack model.projection c.toSource)
          (E.comp (model.equivariant c)).φ := by
  obtain ⟨hZero, hAct⟩ := quotientScalar.coneSubstack_invariant V hV
  obtain ⟨action, E, hE, -⟩ := HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_cone_action_restrict
    _ _ V (model.quotientAction c) hZero hAct
  refine ⟨action, E, hE, ?_⟩
  have h : IsClosedImmersion (X := V.toStack)
      (Y := twoFibreProductStack model.projection c.toSource)
      (V.objects.ι ≫ (model.equivalence c).hom) := by
    rw [isClosedImmersion_iff_isRepresentableWith]
    exact isRepresentableWith_postcomp_of_equivalenceData
      ((isClosedImmersion_iff_isRepresentableWith (X := V.toStack)
        (Y := (model.quotient c).X) V.objects.ι).1 V.isClosedImmersion)
      (model.equivalence c).hom (model.equivalence c).inv
      (model.equivalence c).unit.symm (model.equivalence c).counit
  have hφ : (E.comp (model.equivariant c)).φ = V.objects.ι ≫ (model.equivalence c).hom := by
    change E.φ ≫ (model.equivariant c).φ = _
    rw [hE, model.equivariantEquivalence c]
    rfl
  exact hφ ▸ h

/-- The chosen chart quotients for the target and atlas contained in a cotangent normal-sheaf
model carry local cone inclusions into that model. -/
@[blueprint "HodgeAtoms.Stack.localConeClosedSubstackChartData"]
theorem localConeClosedSubstackChartData
    {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {S : StackOver Base} {p : StackInGroupoids.Hom X S.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX)
    (quotientScalar : ∀ c, model.HasScalarPresentation c) :
    ∃ localData : RelativeConeLocalInclusions model,
      ∀ c, localData.chartQ c =
        chosenRelativeConeChartQuotient model.targetAlgebraic model.targetAtlas c := by
  have hdata := fun c => coneChartClosedImmersion model c (quotientScalar c)
    (chosenRelativeConeChartQuotient model.targetAlgebraic model.targetAtlas c)
    (existsRelativeConeChartQuotient model.targetAlgebraic c model.targetAtlas).choose_spec.2
    (chosenRelativeConeChartQuotient_eq_modelNormalCone model c)
  choose V eQ hchart hV using hdata
  choose action E hE hclosed using fun c =>
    coneChartAction model c (quotientScalar c) (V c) (hV c)
  exact ⟨{
    chartQ := fun c =>
      chosenRelativeConeChartQuotient model.targetAlgebraic model.targetAtlas c
    Q := fun c => coneStackOver model c (V c)
    eQ := eQ
    inclusion := fun c => (V c).objects.ι
    chartQuotient := fun c =>
      (existsRelativeConeChartQuotient model.targetAlgebraic c model.targetAtlas).choose_spec
    chartClosedImmersion := hchart
    action := action
    equivariantInclusion := E
    equivariantInclusionMap := hE
    j := fun c => (E c).comp (model.equivariant c)
    jMap := fun _ => rfl
    jClosedImmersion := hclosed }, fun _ => rfl⟩

end HodgeAtoms.Stack
