module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_quotient
public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
namespace CotangentLocal
set_option backward.isDefEq.respectTransparency false in
/-- Keep the geometric quotient and point model when a global quotient
has already been identified with the dual arrow on all chart fibres. -/
theorem chartQuotientWithFibres {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (dQC : E ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
      let O := site.structureSheafAsSmall.{0,1,1}
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      let Oq := O.over q
      let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
      let toFlat : QuasicoherentSheaf U ⥤ Flq :=
        sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
      let dFlat := toFlat.map dQC
      let dualOn := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map dFlat.op)
      let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dualOn
      ∀ g : Arrow (Sheaf J AddCommGrpCat.{1}),
      let P (a : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})) :=
        ∀ Z : Over q, Nonempty (CategoryTheory.Equivalence
          ((abelianQuotientStack J g.left g.right g.hom).obj ⟨op Z.left⟩)
          ((abelianQuotientStack (J.over q) a.left a.right a.hom).obj ⟨op Z⟩))
      P ad →
      ∃ (a : Arrow (Sheaf (J.over q) AddCommGrpCat.{1}))
        (e : (conormalTranslationQuotient dQC).X.toSchPseudofunctor.CoGrothendieck ≌
          (abelianQuotientStack (J.over q) a.left a.right a.hom).CoGrothendieck),
        Scheme.Modules.isFiniteLocallyFree U H.obj ∧
        Nonempty (conormalQuotientPointModel dQC a (normalSheafChartTests F q sameScheme) e.functor) ∧
        P a := by
  refine fun g hf => ?_
  refine (cotangentNormalChartQuotient F site q sameScheme dQC hH).elim fun e he => ?_
  refine he.elim fun model _ => ?_
  exact ⟨_, e, hH, ⟨model⟩, hf⟩
end CotangentLocal
end HodgeAtoms.Stack
