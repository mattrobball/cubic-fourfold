module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOverSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartQuotientFields

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

universe uL

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A geometric quotient with a point model, whose chart map followed by a functor is the
quotient followed by a comparison of slices, gives the atlas, the point model, the matching
comparison and the chart map in terms of a quotient equal to the translation quotient. The
conditions on the point model and on the comparison are arbitrary. -/
theorem exists_coneChartQuotient {U : Scheme.{0}} {C : Type 1} [Category.{1} C]
    {J : GrothendieckTopology C} {q : C} {M G : QuasicoherentSheaf U} (d : M ⟶ G)
    {Q₀ : StackOver U}
    (atlas₀ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj
      (op M)).X.left).toSchPseudofunctor ⟶ Q₀.X.toSchPseudofunctor)
    {N : StackInGroupoids.{0}} (f₀ : Q₀.X.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    {Rep Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}} (repMap : Rep ⟶ Pflat)
    (nc : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})) (tests : Over q ⥤ Over U)
    {Lin : Type*}
    (matching : Lin → (abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp Rep) → Prop)
    (good : ∀ G' : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck,
      conormalQuotientPointModel d ad tests G'.functor → Prop)
    (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) (qEq : Q₀ = conormalTranslationQuotient d)
    (ha : HEq atlas₀ (conormalTranslationQuotient_chartAtlas d hG).choose)
    {F₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (φ : (conormalTranslationQuotient d).X.toSchPseudofunctor ⟶ F₂)
    (fst₁ : F₂ ⟶ N.toSchPseudofunctor) (hf : HEq f₀ (φ ≫ fst₁))
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck) (g' : Q ⟶ Rep)
    (hn : nc = n ⋙ map g' ⋙ map repMap)
    (G' : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck)
    (pm : conormalQuotientPointModel d ad tests G'.functor)
    (s : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
      (Over.forget q).op.toPseudofunctor.comp Q)
    (cmp : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
      (Over.forget q).op.toPseudofunctor.comp Rep) (lin : Lin) (hpm : good G' pm)
    (α : Nonempty (map φ ⋙ map fst₁ ⋙ n ≅ (G'.functor ⋙ map s ⋙ sliceTotalComparison Q q) ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Q) q))
    (β : Nonempty (cmp ≅ s ≫ (Over.forget q).op.toPseudofunctor.whiskerLeft g'))
    (hm : matching lin cmp) :
    ∃ (qEq : Q₀ = conormalTranslationQuotient d) (lin : Lin)
      (cmp : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp Rep)
      (G' : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck),
      isConormalQuotientAtlasAlong d (conormalTranslationQuotient d) (qEq ▸ atlas₀)
        (𝟙 (StackOver.toOver (conormalTranslationQuotient d))) ∧
      (∃ pm : conormalQuotientPointModel d ad tests G'.functor, good G' pm) ∧
      matching lin cmp ∧
      Nonempty (map f₀ ⋙ nc ≅
        (qEq ▸ G'.functor : Q₀.X.toSchPseudofunctor.CoGrothendieck ⥤
          (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck) ⋙
          map cmp ⋙ (sliceTotalComparison Rep q ⋙
            CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Rep) q) ⋙ map repMap) := by
  obtain ⟨α⟩ := α
  obtain ⟨β⟩ := β
  obtain ⟨hat, hiso⟩ := chartQuotient_fields d hG atlas₀ qEq ha G' f₀ (φ ≫ fst₁) hf nc _
    (eqToIso (by rw [hn]) ≪≫ forwardPicard_last_iso q φ fst₁ G'.functor n s cmp g' repMap α β)
  exact ⟨qEq, lin, cmp, G', hat, ⟨pm, hpm⟩, hm, hiso⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The same, with the object of the site, the dual arrow, the tests and the two conditions of
the conclusion given only up to equality. -/
theorem exists_coneChartQuotient_of_eq {U : Scheme.{0}} {C : Type 1} [Category.{1} C]
    {J : GrothendieckTopology C} {q : C} {M G : QuasicoherentSheaf U} (d : M ⟶ G)
    {Q₀ : StackOver U}
    (atlas₀ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj
      (op M)).X.left).toSchPseudofunctor ⟶ Q₀.X.toSchPseudofunctor)
    {N : StackInGroupoids.{0}} (f₀ : Q₀.X.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    {Rep Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}} (repMap : Rep ⟶ Pflat)
    (nc : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})) (tests : Over q ⥤ Over U)
    {Lin : Type uL}
    (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) (qEq : Q₀ = conormalTranslationQuotient d)
    (ha : HEq atlas₀ (conormalTranslationQuotient_chartAtlas d hG).choose)
    {F₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (φ : (conormalTranslationQuotient d).X.toSchPseudofunctor ⟶ F₂)
    (fst₁ : F₂ ⟶ N.toSchPseudofunctor) (hf : HEq f₀ (φ ≫ fst₁))
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck) (g' : Q ⟶ Rep)
    (hn : nc = n ⋙ map g' ⋙ map repMap)
    (G' : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck)
    (pm : conormalQuotientPointModel d ad tests G'.functor)
    (s : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
      (Over.forget q).op.toPseudofunctor.comp Q)
    (cmp : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
      (Over.forget q).op.toPseudofunctor.comp Rep) (lin : Lin)
    (α : Nonempty (map φ ⋙ map fst₁ ⋙ n ≅ (G'.functor ⋙ map s ⋙ sliceTotalComparison Q q) ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Q) q))
    (β : Nonempty (cmp ≅ s ≫ (Over.forget q).op.toPseudofunctor.whiskerLeft g'))
    {q' : C} (hq : q = q') {M' G₁ : QuasicoherentSheaf U} (hM : M = M') (hG₁ : G = G₁)
    {d' : M' ⟶ G₁} (hd : HEq d d')
    {atlas₁ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj
      (op M')).X.left).toSchPseudofunctor ⟶ Q₀.X.toSchPseudofunctor} (hatlas : HEq atlas₀ atlas₁)
    {ad' : Arrow (Sheaf (J.over q') AddCommGrpCat.{1})} (had : HEq ad ad')
    {tests' : Over q' ⥤ Over U} (htests : HEq tests tests')
    {Lin' : Type uL} (hLin : Lin = Lin')
    {matching' : Lin' → (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom ⟶
        (Over.forget q').op.toPseudofunctor.comp Rep) → Prop}
    (hm : ∀ lin' cmp', HEq lin lin' → HEq cmp cmp' → matching' lin' cmp')
    {good' : ∀ G' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom).CoGrothendieck,
      conormalQuotientPointModel d' ad' tests' G'.functor → Prop}
    (hpm : ∀ G'' pm', HEq G' G'' → HEq pm pm' → good' G'' pm') :
    ∃ (qEq : Q₀ = conormalTranslationQuotient d') (lin : Lin')
      (cmp : abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom ⟶
        (Over.forget q').op.toPseudofunctor.comp Rep)
      (G' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom).CoGrothendieck),
      isConormalQuotientAtlasAlong d' (conormalTranslationQuotient d') (qEq ▸ atlas₁)
        (𝟙 (StackOver.toOver (conormalTranslationQuotient d'))) ∧
      (∃ pm : conormalQuotientPointModel d' ad' tests' G'.functor, good' G' pm) ∧
      matching' lin cmp ∧
      Nonempty (map f₀ ⋙ nc ≅
        (qEq ▸ G'.functor : Q₀.X.toSchPseudofunctor.CoGrothendieck ⥤
          (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom).CoGrothendieck) ⋙
          map cmp ⋙ (sliceTotalComparison Rep q' ⋙
            CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Rep) q') ⋙ map repMap) := by
  subst hq
  subst hM
  subst hG₁
  cases hd
  cases hatlas
  cases had
  cases htests
  subst hLin
  exact exists_coneChartQuotient d atlas₀ f₀ repMap nc ad tests matching' good' hG qEq ha φ fst₁ hf n
    g' hn G' pm s cmp lin (hpm G' pm HEq.rfl HEq.rfl) α β (hm lin cmp HEq.rfl HEq.rfl)

end HodgeAtoms.Stack.CotangentLocal
