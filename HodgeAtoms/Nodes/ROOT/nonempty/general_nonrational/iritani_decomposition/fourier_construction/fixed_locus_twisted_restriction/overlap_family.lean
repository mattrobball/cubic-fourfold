module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Overlap transport factors through a single arrow to the common base. -/
theorem bigJFixed_overlap_family {n : ℕ} {T₁ T₂ S U : Scheme.{0}} {D : StackInGroupoids.{0}}
    (d₁ : St[schemeStack T₁] ⟶ St[D]) (d₂ : St[schemeStack T₂] ⟶ St[D])
    (f₁ : S ⟶ T₁) (f₂ : S ⟶ T₂) (r : U ⟶ S)
    (δ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St[schemeStack S]) (G := St[D]))
      ((schemeStackMap f₁).vcomp d₁) ((schemeStackMap f₂).vcomp d₂))
    (M : St[D] ⟶ markedCurveStack n) :
    let d := (schemeStackMap f₁).vcomp d₁
    let l := (CoGrothendieck.map d₁).map (nodeChartArrow (𝟙 S ≫ f₁))
    let m := (CoGrothendieck.ι D.toSchPseudofunctor S).map
        ((δ.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨𝟙 S⟩⟩) ≫
      (CoGrothendieck.map d₂).map (nodeChartArrow (𝟙 S ≫ f₂))
    let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk S ⟨⟨𝟙 S⟩⟩)
    let Y := (CoGrothendieck.map d).obj (CoGrothendieck.mk U ⟨⟨r⟩⟩)
    let P := CoGrothendieck.map M
    ∀ F : yoneda.obj U ⟶ (familyOf (P.obj Y).fiber).space.left.obj,
    F ≫ (familyOf (P.obj Y).fiber).space.hom.hom = 𝟙 _ →
    ∃ G : yoneda.obj U ⟶ (familyOf (P.obj Z).fiber).space.left.obj,
      G ≫ (familyOf (P.obj Z).fiber).space.hom.hom = yoneda.map r ∧
      F ≫ HodgeAtoms.markedCurveTotalMap (P.map ((CoGrothendieck.map d₁).map (nodeChartArrow (r ≫ f₁)))) =
        G ≫ HodgeAtoms.markedCurveTotalMap (P.map l) ∧
      F ≫ HodgeAtoms.markedCurveTotalMap (P.map
        ((CoGrothendieck.ι D.toSchPseudofunctor U).map ((δ.hom.as.app ⟨op U⟩).toNatTrans.app ⟨⟨r⟩⟩) ≫
          (CoGrothendieck.map d₂).map (nodeChartArrow (r ≫ f₂)))) =
        G ≫ HodgeAtoms.markedCurveTotalMap (P.map m) := by
  intro d l m Z Y P F hF
  let k := (CoGrothendieck.map d).map (nodeChartArrow r)
  refine ⟨F ≫ HodgeAtoms.markedCurveTotalMap (P.map k),?_,?_,?_⟩
  · have hw := (HodgeAtoms.markedCurveTotalMap_cartesian (P.map k)).1.w
    have hb : (P.map k).base = r := nodeChartArrow_base r
    erw [Category.assoc,hw,← Category.assoc F,hF,Category.id_comp,hb]
  · erw [bigJFixed_chart_composite d₁ f₁ r, CategoryTheory.Functor.map_comp P,
      HodgeAtoms.markedCurveTotalMap_comp, Category.assoc F]
  · erw [bigJFixed_overlap_arrows d₁ d₂ f₁ f₂ r δ, CategoryTheory.Functor.map_comp P,
      HodgeAtoms.markedCurveTotalMap_comp, Category.assoc F]
end HodgeAtoms.Stack
