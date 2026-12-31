module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_lift_unique.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_chart_cone.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.Stack
/-- Projected comparisons on a chart, including uniqueness on ordered fibres. -/
theorem bigJFixed_ordered_cone {S U : Scheme.{0}} {B Z : SchPseudofunctor.{0}}
    {X M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ M)
    (q : B ⟶ Z) (p : (schemeStack U).toSchPseudofunctor ⟶ Z)
    (j : B ⟶ sliceExtension X) (i : Z ⟶ sliceExtension M)
    [∀ V, (j.app V).toFunctor.Full] [∀ V, (j.app V).toFunctor.Faithful]
    [∀ V, (i.app V).toFunctor.Faithful]
    (e : j ≫ sliceExtensionMap α ≅ q ≫ i) :
    let G := map α
    ∀ P : ∀ x y, (G.obj x ⟶ G.obj y) → Prop,
    (∀ (U : Over S) (x y : X.obj ⟨op U⟩),
      let F := (α.app ⟨op U⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      P ((ι X U).obj x) ((ι X U).obj y) ((ι M U).map l) → ∃! h : x ⟶ y, F.map h = l) →
    let W := twoFiberProduct q p
    let J := twoFiberProduct.fst q p ≫ j
    let z := twoFiberProduct.snd q p
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let t := (map (p ≫ i)).obj o
    let R := map J ⋙ sliceExtensionTotalComparison X
    ∃ a : ∀ x, G.obj (R.obj x) ⟶ t.fiber.1,
      (∀ x, eqToHom ((map J).obj x).fiber.2.symm ≫ (a x).base.left ≫ eqToHom t.fiber.2 =
        ((map z).obj x).fiber.down.as) ∧
      (∀ {x y} (f : x ⟶ y), G.map (R.map f) ≫ a y = a x) ∧
      ((∀ V, (i.app V).toFunctor.Full) → IsGroupoidValued Z →
        ∀ (x : B.obj ⟨op U⟩),
        let y := (j.app ⟨op U⟩).toFunctor.obj x
        ∀ l : G.obj y.1 ⟶ t.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom t.fiber.2 = 𝟙 U →
        ∃ f : (q.app ⟨op U⟩).toFunctor.obj x ≅ (p.app ⟨op U⟩).toFunctor.obj o.fiber,
          a ⟨U,⟨x,o.fiber,f⟩⟩ = l) ∧
      ∀ (V : Scheme.{0}) (x y : W.obj ⟨op V⟩) (_ : x.snd ⟶ y.snd),
        ∃ l : G.obj (R.obj ⟨V,x⟩) ⟶ G.obj (R.obj ⟨V,y⟩),
          l ≫ a ⟨V,y⟩ = a ⟨V,x⟩ ∧
          eqToHom ((map J).obj ⟨V,x⟩).fiber.2.symm ≫ l.base.left ≫
            eqToHom ((map J).obj ⟨V,y⟩).fiber.2 = 𝟙 V ∧
          (P _ _ l → Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y)) := by
  intro G P lift W J z o t R
  obtain ⟨d,hd⟩ := bigJFixed_chart_square q p j i (sliceExtensionMap α) e
  obtain ⟨a,ha,hn,hv⟩ := bigJFixed_slice_chart_cone α z (p ≫ i) J d
  refine ⟨a,ha,hn,?_,?_⟩
  · intro hi hZ x y l hl
    let c : ((sliceExtensionMap α).app ⟨op U⟩).toFunctor.obj y ⟶ t.fiber :=
      ⟨l, IsHomLift.of_fac (totalProj M) (𝟙 U) _ y.2 t.fiber.2 hl.symm⟩
    obtain ⟨f,hf⟩ := bigJFixed_cone_realization α q p j i e hZ d hd a ha hv x c
    exact ⟨f,eq_of_heq hf⟩
  intro V x y r
  let b : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op V⟩
  let g := ((sliceExtensionMap α).app b).toFunctor
  let E : (j.app b).toFunctor ⋙ g ≅ (q.app b).toFunctor ⋙ (i.app b).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)
  let : Quiver.IsThin ((schemeStack U).toSchPseudofunctor.obj b) :=
    fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  obtain ⟨l,hl,hu⟩ := bigJFixed_chart_vertical (q.app b).toFunctor (p.app b).toFunctor
    (j.app b).toFunctor (i.app b).toFunctor g E x y r
  obtain ⟨l',he,hs⟩ := bigJFixed_extension_lift_unique α P lift V _ _ l
  refine ⟨l',hv V x y r l ?_ l' he,?_,fun h => hu (hs h)⟩
  · rw [hd,hd,Category.assoc]
    have heq (u : B.obj b) : E.hom.app u = (e.hom.as.app b).toNatTrans.app u := by
      change ((Pseudofunctor.StrongTrans.isoApp e b).hom.toNatTrans.app u) = _
      rw [Pseudofunctor.StrongTrans.isoApp_hom]
    rw [heq,heq] at hl
    exact hl
  · have h : (totalProj M).IsHomLift (𝟙 V) l.1 := l.2
    have eq : l' = l.1 := eq_of_heq he
    rw [eq]
    exact (IsHomLift.fac (totalProj M) (𝟙 V) l.1).symm
end HodgeAtoms
