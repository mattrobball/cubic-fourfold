module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.test_sections
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Express chart evaluation using the functor of tests itself, including
the identity postcomposition present in that functor. -/
theorem markedTestEvaluation {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (N : QuasicoherentSheaf (AsSmall.down.obj q).base.left) (V : Over q) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let p := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let test := normalSheafChartTests F q rfl
    let real := flatSlice_vectorModuleRealization F site q
    let M := real.choose_spec.choose.obj N
    let R := site.structureSheafAsSmall.{0,1,1}.over q
    ∀ (x : test.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op N)).X)
      (ξ : (SheafOfModules.dual M).val.obj (op V)),
    isChartFlatDualPoint F site q rfl N V x ξ →
    ∀ (W : Over q) (f : W ⟶ V) (s : M.val.obj (op W)),
      let m := (((real.choose_spec.choose_spec.2.choose.hom.app N).app (op W)) s).down
      let i : test.obj W ⟶ p.obj W := (Over.mapId _).hom.app (p.obj W)
      (real.choose.hom.app (op W) (evaluateSheafDualSection R M W s
        ((SheafOfModules.dual M).val.map f.op ξ))).down =
        (relativeSpecSymmetricAlgebraPullbackHomEquiv N (test.obj W) (test.map f ≫ x)).app ⊤
          (Scheme.Modules.bigSectionsRestrict N.obj i m) := by
  intro down p test real M R x ξ hx W f s m i
  let k : p.obj W ⟶ test.obj V := Over.homMk (p.map f).left (by
    change (p.map f).left ≫ ((p.obj V).hom ≫ 𝟙 _) = _
    rw [Category.comp_id, Over.w])
  have hk : i ≫ k = test.map f := by
    apply Over.OverMorphism.ext
    exact Category.id_comp (p.map f).left
  have he := markedFunctionalRestrict N i (k ≫ x) m
  rw [← Category.assoc, hk] at he
  refine (chartFlatPointEvaluation F site q N V x ξ hx W f s k rfl).trans (Eq.trans ?_ he.symm)
  change _ = (𝟙 (p.obj W).left : (p.obj W).left ⟶ (p.obj W).left).appTop.hom _
  rw [Scheme.Hom.id_appTop]
  rfl

end HodgeAtoms.Stack
