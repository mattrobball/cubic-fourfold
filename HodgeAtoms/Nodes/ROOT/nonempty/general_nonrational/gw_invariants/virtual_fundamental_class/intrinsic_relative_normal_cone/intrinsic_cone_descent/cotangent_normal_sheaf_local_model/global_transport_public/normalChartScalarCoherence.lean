module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientScalarModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalAtlasSectionAgrees
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.exports
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

universe u

namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false in
/-- The compatibility predicate on local quotient chart data requiring
global scalar coherence (zero-section compatibility and restriction naturality),
torsor-pushforward scalar section agreement, and canonical trivial-torsor atlas
section agreement on the chart. -/
def normalChartScalarCoherence
    {Base U : Scheme.{0}}
    (ground : U ⟶ Base)
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    (q : C)
    [(J.over q).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    {E H : QuasicoherentSheaf U} (dQC : E ⟶ H)
    (dualOn : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q))))
    (testChart : Over q ⥤ Over U) :
    let Oq := O.over q
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dualOn
    let Qchart := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Q := conormalTranslationQuotient dQC
    let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction dQC
    ∀ (localLinear : StructureSheafLinearPicardStack (J.over q) Oq Qchart)
      (quotientAction : HodgeAtoms.Cones.PointedContractingA1Action
        (schemeStack U) Q.X Q.toBase (schemeStackMap ground))
      (_quotientScale : conormalQuotientScalarModel dQC quotientAction)
      (geometricQuotient : Q.X.toSchPseudofunctor.CoGrothendieck ≌ Qchart.CoGrothendieck)
      (_pointModel : conormalQuotientPointModel dQC ad testChart geometricQuotient.functor)
      (picardScalar : ∀ z : Q.X.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
        Oq.obj.obj (op (geometricQuotient.functor.obj z).base))
      (_quotientScalarCmp : ∀ (z : Q.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        let x := geometricQuotient.functor.obj z
        geometricQuotient.functor.obj ⟨z.base, (quotientAction.m z.base s).obj z.fiber⟩ ≅
          ⟨x.base, (localLinear.scalar x.base (picardScalar z s)).obj x.fiber⟩)
      (_quotientZeroCmp : ∀ z : Q.X.toSchPseudofunctor.CoGrothendieck,
        let x := geometricQuotient.functor.obj z
        geometricQuotient.functor.obj ⟨z.base, (quotientAction.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((Q.toBase.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
          ⟨x.base, @MonoidalCategoryStruct.tensorUnit (Qchart.obj ⟨op x.base⟩) _
            (localLinear.monoidal x.base).toMonoidalCategoryStruct⟩)
      (atlas : (schemeStack cone.left).toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
      (_atlasSection : ∀ (T : Over U) (c : T ⟶ cone),
        let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
        T ⟶ ((conormalQuotientTotal dQC).obj ⟨T.left, atlasT⟩).fiber.E), Prop := by
  intro Oq ad Qchart Q cone localLinear quotientAction quotientScale
    geometricQuotient pointModel picardScalar quotientScalarCmp quotientZeroCmp atlas atlasSection
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction dQC
  let tangent := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  letI : IsAffineHom tangent.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  exact
    normalGlobalScalarCoherence quotientAction localLinear geometricQuotient.functor
      picardScalar quotientScalarCmp quotientZeroCmp ∧
    (∀ (z : Q.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let zScalar : Q.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨z.base, (quotientAction.m z.base s).obj z.fiber⟩
      let x := geometricQuotient.functor.obj z
      let σ := picardScalar z s
      let s₀ := _root_.SheafOfModules.sliceSMul dualOn.left x.base σ
      let s₁ := _root_.SheafOfModules.sliceSMul dualOn.right x.base σ
      let sd := ((J.over q).overPullback AddCommGrpCat.{1} x.base).map ad.hom
      ∃ (hcomm : sd ≫ s₁ = s₀ ≫ sd)
        (hPush : (localLinear.scalar x.base σ).obj x.fiber =
          (QuotientObject.pushforward (J := (J.over q).over x.base) (d := sd) (d' := sd)
            s₀ s₁ hcomm).obj x.fiber),
        let pushed := (QuotientObject.pushforward (J := (J.over q).over x.base) (d := sd) (d' := sd)
          s₀ s₁ hcomm).obj x.fiber
        let cell : (⟨x.base, pushed⟩ : Qchart.CoGrothendieck) ⟶
            geometricQuotient.functor.obj zScalar :=
          eqToHom (congrArg (fun a => (⟨x.base, a⟩ : Qchart.CoGrothendieck)) hPush.symm) ≫
            (quotientScalarCmp z s).inv
        let mapUnit := x.fiber.torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over q).over x.base)).map s₀)
        normalQuotientUnitOnSections pointModel z zScalar (quotientScale.unit z s) cell
          (fun W ζ => mapUnit.hom.app (op W) ζ)) ∧
    (∀ (T : Over U) (c : T ⟶ cone),
      let point : (schemeStack cone.left).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨c.left⟩⟩
      ∃ (trivial : QuotientStackObj tangent cone T)
        (trivialization : trivial.E ≅ tangent ⊗ T)
        (e : (atlas.app ⟨op T.left⟩).toFunctor.obj point ≅
          HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk T.hom trivial),
        trivial.π = trivialization.hom ≫ CartesianMonoidalCategory.snd tangent T ∧
        γ[tangent, trivial.E] ≫ trivialization.hom =
          MonoidalCategory.tensorHom (𝟙 tangent) trivialization.hom ≫ (α_ tangent tangent T).inv ≫
            MonoidalCategory.tensorHom μ[tangent] (𝟙 T) ∧
        trivial.eps = trivialization.hom ≫ MonoidalCategory.tensorHom (𝟙 tangent) c ≫ γ[tangent, cone] ∧
        normalAtlasSectionAgrees atlas T c trivial trivialization e (atlasSection T c))

end HodgeAtoms.Stack
