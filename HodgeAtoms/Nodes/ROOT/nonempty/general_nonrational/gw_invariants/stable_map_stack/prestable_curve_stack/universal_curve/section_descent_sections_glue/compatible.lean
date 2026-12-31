module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_descent_sections_glue.overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_descent_sections_glue.yoneda_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_descent_sections_glue.lift
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.InducedCategory

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Extra sections glue along an fppf covering sieve with prescribed compatible
identifications of the underlying families. The descended isomorphism lifts them. -/
@[blueprint "section_descent_sections_of_compatible"]
theorem sectionDescentSections_ofCompatible (n : ℕ) {S : Scheme.{u}} (R : Sieve S)
    (hR : R ∈ Scheme.fppfTopology S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData
      (fun i : R.arrows.category => i.obj.hom))
    (X : MarkedCurveSections.Family n S)
    (φ : ∀ i, (D.obj i).obj ≅ ((markedCurveStack n).map i.obj.hom.op.toLoc).toFunctor.obj X)
    (hφ : ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : R.arrows.category⦄
      (f : T ⟶ i.obj.left) (g : T ⟶ j.obj.left)
      (hf : f ≫ i.obj.hom = q) (hg : g ≫ j.obj.hom = q),
      ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom ≫
          (((markedCurveStack n).toDescentData
            (fun i : R.arrows.category => i.obj.hom)).obj X).hom q f g hf hg =
        ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor.map (D.hom q f g hf hg) ≫
          ((markedCurveStack n).map g.op.toLoc).toFunctor.map (φ j).hom) :
    ∃ (s : SplitEpi (MarkedCurveSections.familyOf X).space.hom)
      (ψ : D ≅ ((markedCurveSectionData n).curve.toDescentData
        (fun i : R.arrows.category => i.obj.hom)).obj ⟨s⟩),
      ∀ i : R.arrows.category, ((markedCurveSectionData n).projection.app ⟨op i.obj.left⟩).toFunctor.map
        (ψ.hom.hom i) = (φ i).hom := by
  obtain ⟨a, ha_eq, ha_over, hmatch⟩ :=
    sectionDescentSections_overlap n (fun i : R.arrows.category => i.obj.hom) D X φ hφ
  have hP : Presieve.IsSheafFor (MarkedCurveSections.familyOf X).space.left.obj R.arrows :=
    ((CategoryTheory.isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).mp
      (MarkedCurveSections.familyOf X).space.left.property.isSheaf) R hR
  have hY : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hSsep : Presieve.IsSeparatedFor (yoneda.obj S) R.arrows :=
    (hY R hR).isSeparatedFor
  obtain ⟨σ, hσsplit, hσ⟩ := yoneda_glue_over_representable R.arrows _
    (MarkedCurveSections.familyOf X).space.hom.hom a ha_over hmatch hP hSsep
  let sect : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S ⟶
      (MarkedCurveSections.familyOf X).space.left :=
    InducedCategory.homMk σ
  have hsect : sect ≫ (MarkedCurveSections.familyOf X).space.hom = 𝟙 _ := by
    apply InducedCategory.hom_ext
    exact hσsplit
  let s : SplitEpi (MarkedCurveSections.familyOf X).space.hom :=
    { section_ := sect
      id := hsect }
  have hs : ∀ i : R.arrows.category, yoneda.map i.obj.hom ≫ s.section_.hom =
      ((MarkedCurveSections.sections n i.obj.left).map (φ i).hom (D.obj i).val).section_.hom ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
          (yoneda.map i.obj.hom) := by
    intro i
    show yoneda.map i.obj.hom ≫ σ = _
    exact (hσ i).trans (ha_eq i)
  obtain ⟨ψ, hψ⟩ :=
    sectionDescentSections_lift n (fun i : R.arrows.category => i.obj.hom) D X φ hφ s hs
  exact ⟨s, ψ, hψ⟩

end HodgeAtoms.Stack
