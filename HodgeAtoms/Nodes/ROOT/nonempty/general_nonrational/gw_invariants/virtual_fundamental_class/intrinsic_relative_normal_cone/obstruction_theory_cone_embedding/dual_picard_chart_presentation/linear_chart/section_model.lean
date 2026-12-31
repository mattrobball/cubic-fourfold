module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.quotient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.sections_package
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.chart_point_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.h_j

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [hF : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F)
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)

/-- The actual chart point functor is an equivalence of sites with the specified
comparison back to the scheme site. -/
theorem chartPointFunctor_skel :
    let U := chartPointUpObj F cW yW
    let θ := chartPointFunctor F cW yW
    θ.IsEquivalence ∧ θ.inducedTopology
        (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).over U) = Scheme.fppfTopology.over W ∧
      Nonempty (θ ⋙ skelP F U ≅ 𝟭 _) := by
  intro U θ
  have hb : ((θ ⋙ Over.forget U) ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) =
      Over.map cW := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro t t' f
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact chartPointHomLift_base F cW yW f
  have hf : ∀ t : Over W,
      ∃ e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op
            (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW) :=
    fun _ => ⟨rfl, ⟨Iso.refl _⟩⟩
  have hm : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW) := by
    intro t e
    exact (Category.id_comp (chartPointMap cW t)).symm
  let ν := skel_nu cW yW θ hb hf hm
  exact ⟨skel_theta F U θ (skelP_facts F site U).1 ν,
    skel_hJ F cW yW site θ hb hf hm, ⟨ν⟩⟩

/-- The quotient of the big section sheaves identifies over the scheme site with
the chart restriction of the module quotient, marked at the canonical image of the section. -/
theorem chartSectionMarkedModel (G₀ G₁ : QuasicoherentSheaf W) (d : G₀ ⟶ G₁)
    (t : Over W) (s : ((csaSec W G₁).over t).obj.obj (op (Over.mk (𝟙 t)))) :
    let U := chartPointUpObj F cW yW
    let θ := chartPointFunctor F cW yW
    let r := flatSlice_vectorModuleRealizationBundle F site U
    let R := ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over U)
    let J := ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).over U
    let K := Scheme.fppfTopology.over W
    let T := SheafOfModules.toSheaf R
    let m := T.map (r.functor.map d)
    let Q := θ.op.toPseudofunctor.comp (abelianQuotientStack J (T.obj _) (T.obj _) m)
    let Q' := abelianQuotientStack K (csaSec W G₀) (csaSec W G₁) (csaSecMap W d)
    let y : Q'.CoGrothendieck :=
      ⟨t, trivialQuotientObject K (csaSec W G₀) (csaSec W G₁) (csaSecMap W d) t s⟩
    ∃ ν : θ ⋙ skelP F U ≅ 𝟭 _,
    let b : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} K).obj (csaSec W G₁)).obj ≅
      θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₁)).obj :=
      Functor.isoWhiskerRight (NatIso.op ν) ((csaSec W G₁).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
        Functor.isoWhiskerLeft θ.op (r.comparison.app G₁).symm
    let x : Q.CoGrothendieck :=
      ⟨t, trivialQuotientObject J (T.obj _) (T.obj _) m (θ.obj t) (b.hom.app (op t) (ULift.up s))⟩
    ∃ (g : Q'.CoGrothendieck ≌ Q.CoGrothendieck)
      (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅ Pseudofunctor.CoGrothendieck.forget Q')
      (i : g.functor.obj y ≅ x), i.hom.base = v.hom.app y := by
  intro U θ r R J K T m Q Q' y
  obtain ⟨he, hj, ⟨ν⟩⟩ := chartPointFunctor_skel F site cW yW
  have h := csa_sections_bridge_canonical F site cW yW θ ν G₀ G₁ d
  exact ⟨ν, chartMarkedQuotientChange θ hj m (csaSecMap W d) _ _ h t s⟩
end HodgeAtoms.Stack
