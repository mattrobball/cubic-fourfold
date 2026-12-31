module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_scalar_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.translation_quotient_comparison.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.chosen_relative_cone_chart_quotient_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

/-- The chosen chart quotient of the target and atlas of a cotangent normal-sheaf model is the
normal-cone quotient substack of the model's own cotangent differential. -/
@[blueprint "chosen_chart_quotient_model_differential"]
theorem chosenRelativeConeChartQuotient_eq_modelNormalCone
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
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
      chosenRelativeConeChartQuotient model.targetAlgebraic model.targetAtlas c =
        normalConeQuotientSubstack J A B δ (yoneda.obj (Over.mk c.i.normalConeToBase)) j := by
  intro Ic J Aval Bval
  let := c.isClosedImmersion
  let P0 := chosenRelativeConeChartQuotientPresentation model.targetAlgebraic
    model.targetAtlas c
  have hspec := (existsRelativeConeChartQuotient model.targetAlgebraic c
    model.targetAtlas).choose_spec.1.choose_spec
  have hcot0 : IsChartCotangentDifferential model.targetAlgebraic model.targetAtlas c
      P0.tangentDual.obj P0.differential := by
    have h := P0.cotangentModel
    rw [show P0.algebraicBase = model.targetAlgebraic from hspec.1,
      show P0.smoothAtlas = model.targetAtlas from hspec.2.1] at h
    exact h
  have hSig := Eq.trans (model.cotangentModel c).eq_model hcot0.eq_model.symm
  have hObj : (model.cotangent c).obj = P0.tangentDual.obj := congrArg Sigma.fst hSig
  have hTd : model.cotangent c = P0.tangentDual := by
    cases h1 : model.cotangent c with
    | mk o1 q1 =>
      cases h2 : P0.tangentDual with
      | mk o2 q2 =>
        rw [h1, h2] at hObj
        dsimp only at hObj
        subst hObj
        rfl
  have hA : Presheaf.IsSheaf J Aval := by
    change Presheaf.IsSheaf J ((linearFunctionalsPresheaf c.U).obj (op (model.cotangent c)))
    rw [hTd]
    exact P0.tangentSheaf
  have hB : Presheaf.IsSheaf J Bval := P0.conormalSheafCondition
  refine ⟨hA, hB, ?_⟩
  let P : RelativeConeChartQuotientPresentation c :=
    { algebraicBase := model.targetAlgebraic
      smoothAtlas := model.targetAtlas
      tangentDual := model.cotangent c
      conormalQuasicoherent := model.conormalQC c
      differential := model.differential c
      cotangentModel := model.cotangentModel c
      tangentSheaf := hA
      conormalSheafCondition := hB }
  intro A B δ j
  exact (chosenRelativeConeChartQuotient_unique model.targetAlgebraic model.targetAtlas c
    P rfl).2.symm.trans P.quotient_eq_normalConeQuotientSubstack

/-- For a cotangent normal-sheaf model with a scalar presentation on a chart, the model quotient
on that chart is the quotient of the abelian sheaves of linear functionals: the total categories
are equivalent over the chart, compatibly with the model atlas and the trivial torsors. -/
@[blueprint "model_quotient_abelian_comparison"]
theorem exists_modelQuotient_abelianComparison
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (quotientScalar : model.HasScalarPresentation c) :
    letI := c.isClosedImmersion
    let Ic : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
    let J := Scheme.fppfTopology.over c.U
    let Aval := (linearFunctionalsPresheaf c.U).obj (op (model.cotangent c))
    let Bval := (linearFunctionalsPresheaf c.U).obj (op Ic)
    ∀ (hA : Presheaf.IsSheaf J Aval) (hB : Presheaf.IsSheaf J Bval),
    let A : Sheaf J AddCommGrpCat.{0} := ⟨Aval, hA⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨Bval, hB⟩
    let δ : A ⟶ B := ⟨(linearFunctionalsPresheaf c.U).map
      (Quiver.Hom.op (⟨model.differential c⟩ : Ic ⟶ model.cotangent c))⟩
    let Bscheme := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op Ic)).X
    ∃ eG : (model.quotient c).X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack J A B δ).CoGrothendieck,
      (∀ x, (eG.functor.obj x).base =
        Over.mk ((((model.quotient c).toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
      (∀ {x y : (model.quotient c).X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
        Functor.IsHomLift (Over.forget c.U) m.base (eG.functor.map m).base) ∧
      ∀ (T : Over c.U) (t : T ⟶ Bscheme),
        let x := ((model.atlas c).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left))
        let tVal := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
          Ic.1 (𝟙_ T.left.Modules) (relativeSpecSymmetricAlgebraPullbackHomEquiv Ic T t)
        ∃ (q : sliceQuotientObjects J A B δ T)
          (e : eG.functor.obj ⟨T.left, x⟩ ≅
            (⟨T, q⟩ : (abelianQuotientStack J A B δ).CoGrothendieck)),
          Nonempty (QuotientObject.Trivialization J A B δ T q tVal) ∧
          Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) e.hom.base := by
  intro Ic J Aval Bval hA hB A B δ Bscheme
  let := c.isClosedImmersion
  have pres := quotientScalar.presentation
  dsimp only at pres
  obtain ⟨φ, action, transport, scale, atlasSection, α, hG, hatlas, -⟩ := pres
  obtain ⟨eG, hbase, hlift, hat⟩ :=
    conormalTranslationQuotient_abelianComparison
      (⟨model.differential c⟩ : Ic ⟶ model.cotangent c) hG hA hB
  have hφ : ∀ W, (φ.left.app W).toFunctor.IsEquivalence := fun W =>
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1
      hatlas.fiberwiseEquiv W.as.unop
  have := coGrothendieckMap_isEquivalence φ.left hφ
  let F := Pseudofunctor.CoGrothendieck.map φ.left
  refine ⟨F.asEquivalence.trans eG, fun x => ?_, fun {x y} m => hlift (F.map m), fun T t => ?_⟩
  · have hw := congrArg
      (fun f => ((f.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as) (Over.w φ)
    exact (hbase (F.obj x)).trans (congrArg Over.mk hw)
  · intro x tVal
    obtain ⟨trivial, e, hπ, -, heps, ⟨i⟩⟩ := hatlas.trivialTorsor T t
    obtain ⟨q, e', he', htriv⟩ := hat T trivial
    let m := (Pseudofunctor.CoGrothendieck.ι
      (conormalTranslationQuotient
        (⟨model.differential c⟩ : Ic ⟶ model.cotangent c)).X.toSchPseudofunctor T.left).mapIso i
    have ht : tVal = relativeSpecSymmetricAlgebraHomAddEquiv Ic T t := by
      change (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
        Ic.1 (𝟙_ T.left.Modules) (relativeSpecSymmetricAlgebraPullbackHomEquiv Ic T t) = _
      exact (congrArg _ (relativeSpecSymmetricAlgebraPullbackHomEquiv_apply Ic T t)).trans
        ((Equiv.apply_symm_apply _ _).trans
          (relativeSpecSymmetricAlgebraHomAddEquiv_apply Ic T t).symm)
    refine ⟨q, eG.functor.mapIso m ≪≫ e', ?_, ?_⟩
    · rw [ht]
      exact htriv t e hπ heps
    · have h1 : Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) (eG.functor.map m.hom).base :=
        hlift m.hom
      have key : ∀ {x y z : Over c.U} (f : x ⟶ y) (g : y ⟶ z),
          Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) f →
          Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) g →
          Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) (f ≫ g) := fun f g hf hg => by
        have h := IsHomLift.comp (Over.forget c.U) (𝟙 T.left) (𝟙 T.left) f g
        rwa [Category.comp_id] at h
      exact key _ _ h1 he'

end HodgeAtoms.Stack
