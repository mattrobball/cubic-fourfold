module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.relativeCechDegreeAugmentation_ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.chart_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import Mathlib.CategoryTheory.Sites.Sheafification

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

set_option quotPrecheck false in
local notation "D" => strictifyRepresentedDiagram
  (relativeCechDiagram f a.map)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)

/-- Evaluation at a lift of a section of the right-adjoint image of a
pulled-back sheaf of types, through the lift identification and the
geometric adjunction. Transparent abbreviation so that the evaluation
unfolds definitionally where used. -/
noncomputable abbrev relativeCechChartEv
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {C : SimplicialSpaceEtaleSite D}
    (p : relativeCechEtaleLift hS f hf a C W)
    (z : ((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
      ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F)).obj.obj (op W)) :
    ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.obj (op C) :=
  let h1 := (relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv
    ((yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj W)
    ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F)
  let h2 := ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
      (Type (u + 1))).homEquiv (yoneda.obj W)
    ((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
      ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F)))
  let tr := (h1.trans (h2.trans yonedaEquiv)).symm z
  (((relativeCechLiftIdentification hS f hf a hX W).inv ≫ tr.hom).app (op C) p)

/-- Evaluation at a lift of a unit section is the germ at the lift pair. -/
theorem rcspbEv_unit
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    {C : SimplicialSpaceEtaleSite D}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a C W) (x : F.obj.obj (op W)) :
    relativeCechChartEv hS f hf a hX F p
        (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app
          F).hom.app (op W) x) =
      (((relativeCechLiftIdentification hS f hf a hX W).inv ≫
        ((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
          (rcspbYonedaMap x)).hom).app (op C)) p := by
  simp only [relativeCechChartEv, Equiv.symm_trans_apply]
  rw [← rcspbYonedaMap_eq]
  rw [Adjunction.homEquiv_symm_apply, rcspbYonedaMap_app_comp,
    CategoryTheory.Functor.map_comp]
  rw [CategoryTheory.Category.assoc
      ((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
        (rcspbYonedaMap x)) _ _,
    show ((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
        ((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app F)) ≫
      ((relativeCotangentAugmentation hS f hf a hX).geometric.adj.counit.app
        ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F)) = 𝟙 _ from
      (relativeCotangentAugmentation hS f hf a hX).geometric.adj.left_triangle_components F]
  simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Category.comp_id]

/-- Degreewise sections of the restriction of a sheaf on the total site to a
level are its sections at the included charts, naturally. -/
private theorem rcspbDegreeSections (E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ) :
    ∃ e : ∀ (G : Sheaf (SimplicialSpaceEtaleSite.topology E) (Type (u + 1)))
        (c : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj n)).toSchPseudofunctor),
        ((simplicialDegreeRingedRestriction E n).geometric.L.obj G).obj.obj (op c) ≃
          G.obj.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion E n).obj c)),
      (∀ G (c c' : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj n)).toSchPseudofunctor)
          (d : c' ⟶ c) y,
        e G c' (((simplicialDegreeRingedRestriction E n).geometric.L.obj G).obj.map d.op y) =
          G.obj.map ((SimplicialSpaceEtaleSite.degreeInclusion E n).map d).op (e G c y)) ∧
      (∀ (G H : Sheaf (SimplicialSpaceEtaleSite.topology E) (Type (u + 1))) (φ : G ⟶ H) c y,
        e H c (((simplicialDegreeRingedRestriction E n).geometric.L.map φ).hom.app (op c) y) =
          φ.hom.app _ (e G c y)) ∧
      (∀ G c z, HEq (e G c z) z) := by
  rw [simplicialDegreeRingedRestriction_eq]
  exact ⟨fun G c => Equiv.refl _, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ => HEq.rfl⟩

/-- Level sections: the sections of the total pullback at degree charts are the
sections of the level pullback, naturally in the chart, and carry the value of a
unit section at a lift to the germ at the lift pair. -/
theorem rcspbExistsLevelSec
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (n : SemiSimplexCategoryᵒᵖ) :
    ∃ v : ∀ c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor,
      (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.obj
          (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))) →
        (((inducedEtaleGeometricMorphism (relativeCechSourceAugmentation hS f hf a n) hX
          (algebraicSpace_isDeligneMumford ((D).obj n))).L.obj F).obj.obj (op c)),
      (∀ c, Function.Bijective (v c)) ∧
      (∀ (c c' : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
          (d : c' ⟶ c) y,
        v c' (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
            ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op y) =
          ((inducedEtaleGeometricMorphism (relativeCechSourceAugmentation hS f hf a n) hX
            (algebraicSpace_isDeligneMumford ((D).obj n))).L.obj F).obj.map d.op (v c y)) ∧
      (∀ (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
          (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (p : relativeCechEtaleLift hS f hf a
            ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W)
          (x : F.obj.obj (op W)),
        v c (relativeCechChartEv hS f hf a hX F p
            (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app
              F).hom.app (op W) x)) =
          rcspbGerm (relativeCechSourceAugmentation hS f hf a n) hX
            (algebraicSpace_isDeligneMumford ((D).obj n))
            (relativeCechDegreeLiftPair hX hS f hf a n W c p) x) := by
  obtain ⟨e, hnat, hsh, hheq⟩ := rcspbDegreeSections D n
  let α := (relativeCechDegreeAugmentationIso hX hS f hf a n).toGeometricIso.alpha
  refine ⟨fun c y => (α.inv.app F).hom.app (op c) ((e _ c).symm y), ?_, ?_, ?_⟩
  · intro c
    have h1 : Function.Bijective ((α.inv.app F).hom.app (op c)) := by
      refine Function.bijective_iff_has_inverse.2
        ⟨(α.hom.app F).hom.app (op c), fun z => ?_, fun z => ?_⟩
      · exact congrArg (fun φ => φ.hom.app (op c) z) (α.inv_hom_id_app F)
      · exact congrArg (fun φ => φ.hom.app (op c) z) (α.hom_inv_id_app F)
    exact h1.comp (e _ c).symm.bijective
  · intro c c' d y
    have h1 : (e _ c').symm (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
          F).obj.map ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op y) =
        ((simplicialDegreeRingedRestriction D n).geometric.L.obj
          ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F)).obj.map d.op
            ((e _ c).symm y) := by
      apply (e _ c').injective
      rw [Equiv.apply_symm_apply, hnat, Equiv.apply_symm_apply]
    exact (congrArg ((α.inv.app F).hom.app (op c')) h1).trans
      ((α.inv.app F).hom.naturality_apply d.op _)
  · intro c W p x
    have hev := rcspbEv_unit hS f hf a hX F p x
    have hpoint := relativeCechDegreeLiftPair_point hX hS f hf a n W c p
    let q := relativeCechDegreeLiftPair hX hS f hf a n W c p
    let sp := (sectionPairsToEtaleInverseImage hX (algebraicSpace_isDeligneMumford ((D).obj n))
      (relativeCechSourceAugmentation hS f hf a n) W).hom.app (op c) q
    let ι := ((relativeCechLiftIdentification hS f hf a hX W).inv.app
      (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))) p
    have hι : (e _ c) ((α.hom.app ((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj W))).hom.app (op c) sp) = ι :=
      eq_of_heq ((hheq _ _ _).trans hpoint)
    have h2 : (e _ c).symm (relativeCechChartEv hS f hf a hX F p
          (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app
            F).hom.app (op W) x)) =
        ((simplicialDegreeRingedRestriction D n).geometric.L.map
          ((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
            (rcspbYonedaMap x))).hom.app (op c)
          ((α.hom.app _).hom.app (op c) sp) := by
      apply (e _ c).injective
      rw [Equiv.apply_symm_apply]
      exact hev.trans ((congrArg (fun z => ((relativeCotangentAugmentation hS f hf a
        hX).geometric.L.map (rcspbYonedaMap x)).hom.app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) z) hι.symm).trans
        (hsh _ _ _ _ _).symm)
    have h3 : (α.inv.app F).hom.app (op c)
          (((simplicialDegreeRingedRestriction D n).geometric.L.map
            ((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
              (rcspbYonedaMap x))).hom.app (op c) ((α.hom.app _).hom.app (op c) sp)) =
        ((inducedEtaleGeometricMorphism (relativeCechSourceAugmentation hS f hf a n) hX
          (algebraicSpace_isDeligneMumford ((D).obj n))).L.map
            (rcspbYonedaMap x)).hom.app (op c) sp := by
      have hn := congrArg (fun φ => φ.hom.app (op c) ((α.hom.app _).hom.app (op c) sp))
        (α.inv.naturality (rcspbYonedaMap x))
      refine hn.trans (congrArg (((inducedEtaleGeometricMorphism
        (relativeCechSourceAugmentation hS f hf a n) hX
        (algebraicSpace_isDeligneMumford ((D).obj n))).L.map
          (rcspbYonedaMap x)).hom.app (op c)) ?_)
      exact congrArg (fun φ => φ.hom.app (op c) sp)
        (α.hom_inv_id_app ((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj W)))
    refine (congrArg ((α.inv.app F).hom.app (op c)) h2).trans (h3.trans ?_)
    have hinv := rcspbInvImage_inv_eq (relativeCechSourceAugmentation hS f hf a n) hX
      (algebraicSpace_isDeligneMumford ((D).obj n)) W
    have hg : rcspbGerm (relativeCechSourceAugmentation hS f hf a n) hX
        (algebraicSpace_isDeligneMumford ((D).obj n)) q (rcspbUnitSection W) = sp :=
      (rcspbGerm_unit _ hX _ q).trans (congrArg (fun ψ => ψ.hom.app (op c) q) hinv)
    refine (congrArg (fun z => ((inducedEtaleGeometricMorphism
      (relativeCechSourceAugmentation hS f hf a n) hX
      (algebraicSpace_isDeligneMumford ((D).obj n))).L.map
        (rcspbYonedaMap x)).hom.app (op c) z) hg.symm).trans ?_
    refine (rcspbGerm_sheafMap _ hX _ q (rcspbYonedaMap x) (rcspbUnitSection W)).trans ?_
    exact congrArg (rcspbGerm _ hX _ q) (rcspbYonedaMap_unitSection x)

/-- Transport of the evaluation at a lift along an equality of total charts. -/
private theorem rcspbEvTransport
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {C C₁ : SimplicialSpaceEtaleSite D} (h : C₁ = C)
    (p : relativeCechEtaleLift hS f hf a C W)
    (z : ((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
      ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F)).obj.obj (op W)) :
    ∃ p₁ : relativeCechEtaleLift hS f hf a C₁ W,
      ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map (eqToHom h).op
          (relativeCechChartEv hS f hf a hX F p z) =
        relativeCechChartEv hS f hf a hX F p₁ z ∧
      HEq p₁.liftedMap p.liftedMap ∧ HEq p₁.comparison.symm p.comparison.symm := by
  subst h
  refine ⟨p, ?_, HEq.rfl, HEq.rfl⟩
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- In a functor image of a thin source, a section of one image arrow composes
with any other image arrow to the image of the direct arrow. -/
private theorem rcspbDiscreteCell {P Q : Type*} [Category P] [Category Q] [Quiver.IsThin P]
    (G : P ⥤ Q) {p q r : P} (s : G.obj p ⟶ G.obj q) (k1 : q ⟶ p)
    (h1 : s ≫ G.map k1 = 𝟙 _) (k : q ⟶ r) (m : p ⟶ r) : s ≫ G.map k = G.map m := by
  rw [Subsingleton.elim k (k1 ≫ m), CategoryTheory.Functor.map_comp, ← Category.assoc, h1,
    Category.id_comp]

/-- The semisimplex category has only identity endomorphisms. -/
private theorem rcspbSemiEndo (n : SemiSimplexCategoryᵒᵖ) (g : n ⟶ n) : g = 𝟙 n := by
  apply Quiver.Hom.unop_inj
  apply SemiSimplexCategory.homEquiv.injective
  rw [unop_id, SemiSimplexCategory.homEquiv_id]
  have hs := Finite.surjective_of_injective (SemiSimplexCategory.homEquiv g.unop).injective
  have h : (SemiSimplexCategory.homEquiv g.unop).strictMono.orderIsoOfSurjective _ hs =
      OrderIso.refl _ := Subsingleton.elim _ _
  ext i
  exact congrArg (fun φ : _ ≃o _ => (φ i).val) h

set_option quotPrecheck false in
local notation:max "chartOf " C:arg =>
  (⟨(ObjectProperty.FullSubcategory.obj C).left,
    ofPresheafHom (ObjectProperty.FullSubcategory.obj C).hom.hom,
    (isEtaleSpaceHom_iff _).1 (ObjectProperty.FullSubcategory.property C)⟩ :
    AlgebraicSpaceEtaleObject
      (ofAlgSpace ((D).obj (ObjectProperty.FullSubcategory.obj C).right)).toSchPseudofunctor)

/-- Chart sections: the total sections at a chart are the sections of the chart
augmentation pullback at its identity chart. They carry the value of a unit
section at a lift to the pullback along the lift, and restriction along an arrow
of equal degree to pullback along the arrow. -/
theorem rcspbExistsChartSec
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    ∃ s : ∀ C : SimplicialSpaceEtaleSite D,
      (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.obj (op C)) →
        (((inducedEtaleGeometricMorphism (relativeCechEtaleObjectAugmentation hS f hf a C) hX
          (algebraicSpace_isDeligneMumford C.obj.left)).L.obj F).obj.obj
            (op (identityChart C.obj.left))),
      (∀ C, Function.Bijective (s C)) ∧
      (∀ (C : SimplicialSpaceEtaleSite D)
          (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (p : relativeCechEtaleLift hS f hf a C W) (x : F.obj.obj (op W)),
        s C (relativeCechChartEv hS f hf a hX F p
            (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app
              F).hom.app (op W) x)) =
          rcspbPB hX p.liftedMap p.comparison.symm F (rcspbGermIdEquiv hX W F x)) ∧
      (∀ (C C' : SimplicialSpaceEtaleSite D) (d : C' ⟶ C), C'.obj.right = C.obj.right →
        ∀ y, s C' (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
            d.op y) =
          rcspbPB hX d.hom.left (rcspbAlphaSite hS f hf a d) F (s C y)) := by
  choose v hbij hnat hunit using fun n => rcspbExistsLevelSec hS f hf a hX F n
  let s : ∀ C : SimplicialSpaceEtaleSite D,
      (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.obj (op C)) →
        (((inducedEtaleGeometricMorphism (relativeCechEtaleObjectAugmentation hS f hf a C) hX
          (algebraicSpace_isDeligneMumford C.obj.left)).L.obj F).obj.obj
            (op (identityChart C.obj.left))) := fun C y =>
    ((@rcspbCompIso X (ofAlgSpace ((D).obj C.obj.right)) (ofAlgSpace C.obj.left) hX
      (algebraicSpace_isDeligneMumford ((D).obj C.obj.right))
      (algebraicSpace_isDeligneMumford C.obj.left)
      (relativeCechSourceAugmentation hS f hf a C.obj.right)
      (chartOf C).v).inv.app F).hom.app (op (identityChart C.obj.left))
      (rcspbGermIdEquiv (algebraicSpace_isDeligneMumford ((D).obj C.obj.right)) (chartOf C)
        ((inducedEtaleGeometricMorphism (relativeCechSourceAugmentation hS f hf a C.obj.right)
          hX (algebraicSpace_isDeligneMumford ((D).obj C.obj.right))).L.obj F)
        (v C.obj.right (chartOf C)
          (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
            (eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C)).op y)))
  refine ⟨s, ?_, ?_, ?_⟩
  · intro C
    have h1 : Function.Bijective (fun y => ((relativeCotangentAugmentation hS f hf a
        hX).geometric.L.obj F).obj.map
          (eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C)).op y) := by
      refine (isIso_iff_bijective _).1 ?_
      infer_instance
    have h2 : Function.Bijective (((@rcspbCompIso X (ofAlgSpace ((D).obj C.obj.right))
        (ofAlgSpace C.obj.left) hX
        (algebraicSpace_isDeligneMumford ((D).obj C.obj.right))
        (algebraicSpace_isDeligneMumford C.obj.left)
        (relativeCechSourceAugmentation hS f hf a C.obj.right)
        (chartOf C).v).inv.app F).hom.app (op (identityChart C.obj.left))) :=
      (((sheafToPresheaf _ _).mapIso ((@rcspbCompIso X (ofAlgSpace ((D).obj C.obj.right))
        (ofAlgSpace C.obj.left) hX
        (algebraicSpace_isDeligneMumford ((D).obj C.obj.right))
        (algebraicSpace_isDeligneMumford C.obj.left)
        (relativeCechSourceAugmentation hS f hf a C.obj.right)
        (chartOf C).v).symm.app F)).app (op (identityChart C.obj.left))).toEquiv.bijective
    exact h2.comp ((rcspbGermIdEquiv _ (chartOf C) _).bijective.comp
      ((hbij C.obj.right (chartOf C)).comp h1))
  · intro C W p x
    obtain ⟨p₁, hp, hl, hc⟩ := rcspbEvTransport hS f hf a hX F
      (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C) p
      (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app F).hom.app (op W) x)
    have hu := hunit C.obj.right (chartOf C) W p₁ x
    have hov := rcspbGermId_overChart hX
      (algebraicSpace_isDeligneMumford ((D).obj C.obj.right))
      (relativeCechSourceAugmentation hS f hf a C.obj.right) (chartOf C) W
      (relativeCechDegreeLiftPair hX hS f hf a C.obj.right W (chartOf C) p₁) F x
    have e1 := relativeCechDegreeLiftPair_fst hX hS f hf a C.obj.right W (chartOf C) p₁
    have e2 := relativeCechDegreeLiftPair_snd hX hS f hf a C.obj.right W (chartOf C) p₁
    simp only [s]
    rw [hp, hu]
    refine hov.trans ?_
    exact rcspbPB_heq hX (e1.trans (eq_of_heq hl)) _ _ (e2.trans hc) F _
  · intro C C' d hr y
    rcases C with ⟨⟨left, right, hom⟩, prop⟩
    rcases C' with ⟨⟨left', right', hom'⟩, prop'⟩
    dsimp only at hr
    subst hr
    rcases d with ⟨⟨dl, dr, dw⟩⟩
    obtain rfl : dr = 𝟙 _ := rcspbSemiEndo _ dr
    let C : SimplicialSpaceEtaleSite D := ⟨⟨left, right', hom⟩, prop⟩
    let C' : SimplicialSpaceEtaleSite D := ⟨⟨left', right', hom'⟩, prop'⟩
    let d : C' ⟶ C := ⟨⟨dl, 𝟙 right', dw⟩⟩
    have hw : dl ≫ hom = hom' := by
      refine dw.trans ?_
      show hom' ≫ (D).map (𝟙 right') = hom'
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    have hv : ofPresheafHom hom'.hom = ofPresheafHom dl.hom ≫ ofPresheafHom hom.hom := by
      exact (congrArg (fun k => ofPresheafHom (InducedCategory.Hom.hom k)) hw.symm).trans
        (ofPresheafHom_comp_algSpace dl.hom hom.hom)
    let d0 : (chartOf C') ⟶ (chartOf C) := ⟨dl, eqToIso hv⟩
    have harrow : eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C') ≫ d =
        (SimplicialSpaceEtaleSite.degreeInclusion D right').map d0 ≫
          eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C) := by
      apply ObjectProperty.hom_ext
      apply CommaMorphism.ext
      · simp only [ObjectProperty.FullSubcategory.comp_hom, Comma.comp_left,
          ObjectProperty.eqToHom_hom, Comma.eqToHom_left]
        apply InducedCategory.hom_ext
        ext T t
        rfl
      · exact (rcspbSemiEndo _ _).trans (rcspbSemiEndo _ _).symm
    have hz : ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
          (eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C')).op
            (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map d.op y) =
        ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
          ((SimplicialSpaceEtaleSite.degreeInclusion D right').map d0).op
            (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
              (eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C)).op y) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp,
        ← op_comp, harrow]
    have hn := hnat right' (chartOf C) (chartOf C') d0
      (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
        (eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C)).op y)
    have hm := rcspbGermId_map (algebraicSpace_isDeligneMumford ((D).obj right'))
      ((inducedEtaleGeometricMorphism (relativeCechSourceAugmentation hS f hf a right') hX
        (algebraicSpace_isDeligneMumford ((D).obj right'))).L.obj F) d0
      (v right' (chartOf C) (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
        F).obj.map (eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C)).op y))
    have ho := rcspbPB_overSpace hX (algebraicSpace_isDeligneMumford ((D).obj right'))
      (relativeCechSourceAugmentation hS f hf a right') (chartOf C).v (chartOf C').v
      d0.φ d0.iso.symm F
      (rcspbGermIdEquiv (algebraicSpace_isDeligneMumford ((D).obj right')) (chartOf C)
        ((inducedEtaleGeometricMorphism (relativeCechSourceAugmentation hS f hf a right') hX
          (algebraicSpace_isDeligneMumford ((D).obj right'))).L.obj F)
        (v right' (chartOf C) (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
          F).obj.map (eqToHom (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C)).op y)))
    have hcell : (Bicategory.associator (ofPresheafHom d0.φ.hom) (chartOf C).v
          (relativeCechSourceAugmentation hS f hf a right')).symm ≪≫
        Bicategory.whiskerRightIso d0.iso.symm
          (relativeCechSourceAugmentation hS f hf a right') =
        rcspbAlphaSite hS f hf a d := by
      rw [rcspbAlphaSite_eq]
      apply Iso.ext
      refine (Iso.comp_hom_eq_id (relativeCechEtaleAugmentationNaturality hS f hf a d)).1 ?_
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      ext ⟨⟨t⟩⟩
      obtain ⟨k, hk⟩ := relativeCechEtaleAugmentationNaturality_app hS f hf a d T t
      obtain ⟨k1, hk1⟩ := relativeCechEtaleAugmentationNaturality_app hS f hf a (𝟙 C') T t
      have hc := relativeCechEtaleAugmentationNaturality_comp_app hS f hf a (𝟙 C') (𝟙 C') T
        (ULift.up (Discrete.mk t))
      have he := congr_arg_heq (fun e : C' ⟶ C' =>
        ((relativeCechEtaleAugmentationNaturality hS f hf a e).hom.as.app
          T).toNatTrans.app (ULift.up (Discrete.mk t))) (Category.id_comp (𝟙 C'))
      replace hc := (eq_of_heq he).symm.trans hc
      have hid : ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 C')).hom.as.app
          T).toNatTrans.app (ULift.up (Discrete.mk t)) = 𝟙 _ :=
        ((cancel_epi _).1 ((Category.comp_id _).trans hc)).symm
      have h := rcspbDiscreteCell
        ((relativeCechSourceAugmentation hS f hf a right').app T).toFunctor _ k1
        (hk1.symm.trans hid) k ((d0.iso.hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk t)))
      change (𝟙 _ ≫ ((relativeCechSourceAugmentation hS f hf a right').app T).toFunctor.map
          ((d0.iso.inv.as.app T).toNatTrans.app (ULift.up (Discrete.mk t)))) ≫
        ((relativeCechEtaleAugmentationNaturality hS f hf a d).hom.as.app T).toNatTrans.app
          (ULift.up (Discrete.mk t)) = 𝟙 _
      rw [Category.id_comp]
      refine (congrArg (fun z => ((relativeCechSourceAugmentation hS f hf a right').app
        T).toFunctor.map ((d0.iso.inv.as.app T).toNatTrans.app (ULift.up (Discrete.mk t))) ≫ z)
        (hk.trans h)).trans ?_
      refine (CategoryTheory.Functor.map_comp _ _ _).symm.trans ?_
      exact (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans (CategoryTheory.Functor.map_id _ _)
    refine (congrArg (fun z => ((rcspbCompIso hX
      (algebraicSpace_isDeligneMumford ((D).obj right'))
      (algebraicSpace_isDeligneMumford left')
      (relativeCechSourceAugmentation hS f hf a right') (chartOf C').v).inv.app F).hom.app
        (op (identityChart left'))
        (rcspbGermIdEquiv (algebraicSpace_isDeligneMumford ((D).obj right')) (chartOf C')
          ((inducedEtaleGeometricMorphism (relativeCechSourceAugmentation hS f hf a right') hX
            (algebraicSpace_isDeligneMumford ((D).obj right'))).L.obj F) z))
      ((congrArg (v right' (chartOf C')) hz).trans hn)).trans ?_
    refine (congrArg (((rcspbCompIso hX
      (algebraicSpace_isDeligneMumford ((D).obj right'))
      (algebraicSpace_isDeligneMumford left')
      (relativeCechSourceAugmentation hS f hf a right') (chartOf C').v).inv.app F).hom.app
        (op (identityChart left'))) hm).trans (ho.symm.trans ?_)
    exact rcspbPB_heq hX rfl _ _ (heq_of_eq hcell) F _

end HodgeAtoms.Stack
