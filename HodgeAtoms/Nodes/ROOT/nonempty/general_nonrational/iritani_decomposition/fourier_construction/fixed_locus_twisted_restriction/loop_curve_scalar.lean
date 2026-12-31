module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_component_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "tot" => HodgeAtoms.markedCurveTotalMap
variable {n : ℕ} {x y : CoGrothendieck (markedCurveStack.{0} n)}

/-- Recognize the isomorphism of marked objects with a prescribed total-space map. -/
theorem bigJFixed_loop_curve_iso (e : x.base ≅ y.base)
    (d : (familyOf x.fiber).space.left.obj ≅ (familyOf y.fiber).space.left.obj)
    (hb : d.hom ≫ (familyOf y.fiber).space.hom.hom = (familyOf x.fiber).space.hom.hom ≫ yoneda.map e.hom)
    (hm : ∀ j, ((familyOf x.fiber).marking j).hom ≫ d.hom =
      yoneda.map e.hom ≫ ((familyOf y.fiber).marking j).hom) :
    ∃ i : x ≅ y, i.hom.base = e.hom ∧ tot i.hom = d.hom := by
  have eh : IsIso (yoneda.map e.hom) := (yoneda.mapIso e).isIso_hom
  have ei : IsIso (yoneda.map e.inv) := (yoneda.mapIso e).isIso_inv
  obtain ⟨f,⟨hf,ht⟩,_⟩ := markedCurveTotalMap_existsUnique (a := x) (b := y) e.hom d.hom
    (@IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ d.isIso_hom eh ⟨hb⟩) hm
  obtain ⟨g,⟨hg,hu⟩,_⟩ := markedCurveTotalMap_existsUnique (a := y) (b := x) e.inv d.inv
    (@IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ d.isIso_inv ei ⟨by
      apply (cancel_epi d.hom).mp
      erw [d.hom_inv_id_assoc,← Category.assoc,hb,Category.assoc,← yoneda.map_comp,
        e.hom_inv_id,yoneda.map_id,Category.comp_id]⟩)
    (fun j => by
      apply (cancel_mono d.hom).mp
      erw [Category.assoc,d.inv_hom_id,Category.comp_id,Category.assoc,hm,
        ← Category.assoc,← yoneda.map_comp,e.inv_hom_id,yoneda.map_id,Category.id_comp])
  refine ⟨⟨f,g,markedCurveArrow_ext ?_ ?_,markedCurveArrow_ext ?_ ?_⟩,hf,ht⟩
  · rw [CoGrothendieck.categoryStruct_comp_base,CoGrothendieck.categoryStruct_id_base,hf,hg,e.hom_inv_id]
  · rw [HodgeAtoms.markedCurveTotalMap_comp,HodgeAtoms.markedCurveTotalMap_id,ht,hu,d.hom_inv_id]
  · rw [CoGrothendieck.categoryStruct_comp_base,CoGrothendieck.categoryStruct_id_base,hf,hg,e.inv_hom_id]
  · rw [HodgeAtoms.markedCurveTotalMap_comp,HodgeAtoms.markedCurveTotalMap_id,ht,hu,d.inv_hom_id]

/-- A section scalar can be read after conjugation on total spaces of marked families. -/
theorem bigJFixed_loop_curve_scalar (e : x.base ≅ y.base)
    (d : (familyOf x.fiber).space.left.obj ≅ (familyOf y.fiber).space.left.obj)
    (hb : d.hom ≫ (familyOf y.fiber).space.hom.hom = (familyOf x.fiber).space.hom.hom ≫ yoneda.map e.hom)
    (hm : ∀ j, ((familyOf x.fiber).marking j).hom ≫ d.hom =
      yoneda.map e.hom ≫ ((familyOf y.fiber).marking j).hom)
    (a : x ⟶ x) (b : y ⟶ y) (ha : a.base = 𝟙 _) (hc : b.base = 𝟙 _)
    (ht : tot a ≫ d.hom = d.hom ≫ tot b)
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (r : Γ(y.base,⊤)) (hs : ∀ t, L.carrier.val.map b.op t = gammaSmul' L r t) :
    ∀ t, L.carrier.val.map a.op t = gammaSmul' L (e.hom.appTop.hom r) t := by
  obtain ⟨i,hi,hd⟩ := bigJFixed_loop_curve_iso e d hb hm
  refine bigJFixed_loop_smul L i a b (markedCurveArrow_ext ?_ ?_) r _ ?_ hs
  · rw [CoGrothendieck.categoryStruct_comp_base,CoGrothendieck.categoryStruct_comp_base,
      ha,hc,Category.id_comp,Category.comp_id]
  · rw [HodgeAtoms.markedCurveTotalMap_comp,HodgeAtoms.markedCurveTotalMap_comp,hd,ht]
  · rw [hi]
end HodgeAtoms.Stack
