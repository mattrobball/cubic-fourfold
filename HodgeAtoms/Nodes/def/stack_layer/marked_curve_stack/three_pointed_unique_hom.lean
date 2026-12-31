module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
public import Mathlib.Analysis.CStarAlgebra.Classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.standard_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.family_coordinate_to_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

/-!
# Three-marked smooth genus-zero curves have unique identifications
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack



/-- Between two smooth genus-zero curves with three disjoint markings over a complex scheme there
is an isomorphism of total spaces over the base respecting the markings, and it is unique. -/
theorem existsUnique_iso_three_pointed {V : Scheme.{0}} (q : V ⟶ Spec (.of ℂ))
    (C C' : PointedPrestableFamily V 3) (hG : GenusZero C.toBase) (hG' : GenusZero C'.toBase)
    [Smooth C.toBase] [Smooth C'.toBase] :
    ∃! e : C.total ≅ C'.total, e.hom ≫ C'.toBase = C.toBase ∧
      ∀ i, C.marking i ≫ e.hom = C'.marking i := by
  obtain ⟨φ, hφ, h0, h1, h2⟩ := exists_iso_projectiveLine (A := ℂ) C hG q
  obtain ⟨ψ, hψ, k0, k1, k2⟩ := exists_iso_projectiveLine (A := ℂ) C' hG' q
  have hm : ∀ i, C.marking i ≫ φ.hom = C'.marking i ≫ ψ.hom := by
    intro i
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc]
      fin_cases i
      · exact h0.trans k0.symm
      · exact h1.trans k1.symm
      · exact h2.trans k2.symm
    · rw [Category.assoc, Category.assoc, hφ, hψ, C.marking_comp_toBase, C'.marking_comp_toBase]
  have hb : (φ ≪≫ ψ.symm).hom ≫ C'.toBase = C.toBase := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hψ, Iso.inv_hom_id_assoc, hφ]
  refine ⟨φ ≪≫ ψ.symm, ⟨hb, fun i => ?_⟩, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · rintro t ⟨tb, tm⟩
    have pb : (t ≪≫ ψ).hom ≫ pullback.snd _ _ = C.toBase := by
      rw [Iso.trans_hom, Category.assoc, hψ, tb]
    have pm (i : Fin 3) : C.marking i ≫ (t ≪≫ ψ).hom ≫ pullback.fst _ _ =
        C'.marking i ≫ ψ.hom ≫ pullback.fst _ _ := by
      rw [Iso.trans_hom, Category.assoc, reassoc_of% (tm i)]
    have key := iso_projectiveLine_unique C q (t ≪≫ ψ) φ pb ((pm 0).trans k0) ((pm 1).trans k1)
      ((pm 2).trans k2) hφ h0 h1 h2
    rw [← key, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The functors of points of two smooth genus-zero curves with three disjoint markings over a
complex scheme have exactly one isomorphism as marked curves. -/
theorem nonempty_unique_ofPointed_iso {V : Scheme.{0}} (q : V ⟶ Spec (.of ℂ))
    (C C' : PointedPrestableFamily V 3) (hG : GenusZero C.toBase) (hG' : GenusZero C'.toBase)
    [Smooth C.toBase] [Smooth C'.toBase] :
    Nonempty (Unique (MarkedCurveFamily.ofPointed C ≅ MarkedCurveFamily.ofPointed C')) := by
  obtain ⟨e, ⟨he, hm⟩, hu⟩ := existsUnique_iso_three_pointed q C C' hG hG'
  refine ⟨⟨⟨(MarkedCurveFamily.ofPointedFunctor V 3).mapIso
    (PointedPrestableFamily.isoMk e he hm)⟩, fun f => ?_⟩⟩
  let g : C.total ≅ C'.total := Yoneda.fullyFaithful.preimageIso
    { hom := f.hom.1.left.hom
      inv := f.inv.1.left.hom
      hom_inv_id := congrArg (fun h : MarkedCurveFamily.ofPointed C ⟶ _ => h.1.left.hom)
        f.hom_inv_id
      inv_hom_id := congrArg (fun h : MarkedCurveFamily.ofPointed C' ⟶ _ => h.1.left.hom)
        f.inv_hom_id }
  have hg : yoneda.map g.hom = f.hom.1.left.hom := Yoneda.fullyFaithful.map_preimage _
  have h : g = e := by
    refine hu g ⟨yoneda.map_injective ?_, fun i => yoneda.map_injective ?_⟩
    · rw [Functor.map_comp, hg]
      exact (congrArg InducedCategory.Hom.hom (Over.w f.hom.1) :)
    · rw [Functor.map_comp, hg]
      exact (congrArg InducedCategory.Hom.hom (f.hom.2 i) :)
  refine Iso.ext (MarkedCurveFamily.hom_ext ?_)
  refine hg.symm.trans ?_
  rw [h]
  exact congrArg yoneda.map (PointedPrestableFamily.isoMk_hom_hom e he hm).symm

/-- In a full subcategory of the maximal groupoid of a category, with its arrows shrunk, two
objects have exactly one arrow if objects isomorphic to them have exactly one isomorphism. -/
theorem nonempty_unique_shrinkHoms_core_hom {D : Type 1} [Category.{1} D] (P : ObjectProperty (Core D))
    [hs : LocallySmall.{0} P.FullSubcategory] (z z' : ShrinkHoms P.FullSubcategory) {c c' : D}
    (a : (ShrinkHoms.fromShrinkHoms z).obj.of ≅ c) (a' : (ShrinkHoms.fromShrinkHoms z').obj.of ≅ c')
    (u : Unique (c ≅ c')) : Nonempty (Unique (z ⟶ z')) := by
  refine ⟨⟨⟨(ShrinkHoms.functor P.FullSubcategory).map
    (X := ShrinkHoms.fromShrinkHoms z) (Y := ShrinkHoms.fromShrinkHoms z')
    (ObjectProperty.homMk (CoreHom.mk (a ≪≫ u.default ≪≫ a'.symm)))⟩, fun f => ?_⟩⟩
  refine (ShrinkHoms.inverse P.FullSubcategory).map_injective
    (ObjectProperty.hom_ext _ (Core.hom_ext ?_))
  have key (g : (ShrinkHoms.fromShrinkHoms z).obj.of ≅ (ShrinkHoms.fromShrinkHoms z').obj.of) :
      g.hom = (a ≪≫ u.default ≪≫ a'.symm).hom := by
    have h := congrArg Iso.hom (u.uniq (a.symm ≪≫ g ≪≫ a'))
    simp only [Iso.trans_hom, Iso.symm_hom] at h ⊢
    rw [← h]
    simp
  exact (key ((ShrinkHoms.inverse P.FullSubcategory).map f).hom.iso).trans
    (key ((ShrinkHoms.inverse P.FullSubcategory).map _).hom.iso).symm

set_option quotPrecheck false in
/-- The object `z` of the stack of three-marked curves is represented by a smooth scheme family. -/
local notation "Line[" z "]" => ∃ C : PointedPrestableFamily _ 3,
  GenusZero C.toBase ∧ Smooth C.toBase ∧
    Nonempty ((ShrinkHoms.fromShrinkHoms z).obj.of ≅ MarkedCurveFamily.ofPointed C)

/-- Two three-marked curves represented by smooth scheme families over a complex scheme have
exactly one arrow between them in the stack of marked curves. -/
theorem nonempty_unique_markedCurveStack_hom {V : Scheme.{0}} (q : V ⟶ Spec (.of ℂ))
    (z z' : (markedCurveStack.{0} 3).obj ⟨op V⟩) (hz : Line[z]) (hz' : Line[z']) :
    Nonempty (Unique (z ⟶ z')) := by
  obtain ⟨C, hG, hC, ⟨a⟩⟩ := hz
  obtain ⟨C', hG', hC', ⟨a'⟩⟩ := hz'
  obtain ⟨u⟩ := nonempty_unique_ofPointed_iso q C C' hG hG'
  exact nonempty_unique_shrinkHoms_core_hom
    (hs := markedCurveFamilies.locallySmall 3 ⟨op V⟩) _ z z' a a' u

/-- Pulling back a three-marked curve represented by a smooth scheme family gives another. -/
theorem markedCurveStack_map_smooth {V W : Scheme.{0}} (f : W ⟶ V)
    (z : (markedCurveStack.{0} 3).obj ⟨op V⟩) (hz : Line[z]) :
    Line[(((markedCurveStack.{0} 3).map f.op.toLoc).toFunctor.obj z)] := by
  obtain ⟨C, hG, hC, ⟨a⟩⟩ := hz
  refine ⟨C.pullback f, GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hG,
    inferInstanceAs (Smooth (pullback.snd C.toBase f)),
    ⟨(MarkedCurveFamily.pullbackFunctor f 3).mapIso a ≪≫
      (MarkedCurveFamily.ofPointedPullbackIso f C).symm⟩⟩

/-- Being represented by a smooth scheme family only depends on the isomorphism class. -/
theorem markedCurveStack_smooth_of_iso {V : Scheme.{0}}
    {z z' : (markedCurveStack.{0} 3).obj ⟨op V⟩} (e : z ≅ z') (hz : Line[z]) : Line[z'] := by
  obtain ⟨C, hG, hC, ⟨a⟩⟩ := hz
  exact ⟨C, hG, hC, ⟨((ShrinkHoms.inverse ((markedCurveFamilies.{0} 3).obj ⟨op V⟩)).map
    e.inv).hom.iso ≪≫ a⟩⟩

/-- There is a smooth genus-zero curve with three disjoint markings over the complex numbers. -/
theorem exists_smooth_three_pointed_complex :
    ∃ z : (markedCurveStack.{0} 3).obj ⟨op (Spec (.of ℂ))⟩, Line[z] := by
  let : IsProjective (𝟙 (Spec (.of ℂ))) := complexSpecIdentity_isProjective
  let Y : SmoothProjectiveComplexVariety :=
    { scheme := Spec (.of ℂ)
      structureMap := 𝟙 _ }
  obtain ⟨constant, -, -, hFam⟩ := degreeZero_threePoint_constantFamily Y
  let T : Over (Spec (.of ℂ)) := Over.mk (𝟙 _)
  obtain ⟨ξ, -⟩ := hFam T (Over.homMk T.hom (Category.comp_id _))
  let := degreeStableMapProperty_isClosed Y 3 0
  have hs := smooth_curve_of_degree_zero_three_pointed Y T ξ
  exact ⟨ShrinkHoms.toShrinkHoms ⟨⟨MarkedCurveFamily.ofPointed ξ.obj.of.obj.curve⟩,
    MarkedCurveFamily.ofPointed_genusZero ξ.obj.of.property⟩,
    ξ.obj.of.obj.curve, ξ.obj.of.property, hs, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
