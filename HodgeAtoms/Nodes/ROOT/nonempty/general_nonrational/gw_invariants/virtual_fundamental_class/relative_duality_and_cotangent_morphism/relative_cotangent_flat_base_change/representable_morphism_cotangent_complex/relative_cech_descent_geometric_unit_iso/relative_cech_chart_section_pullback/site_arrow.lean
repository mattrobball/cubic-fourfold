module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.chart_comparison
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.chart_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_lift_sections_local_representatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous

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

set_option quotPrecheck false in
local notation "Tot" => SimplicialSpaceEtaleSite D

set_option quotPrecheck false in
local notation "K" =>
  (SimplicialSpaceEtaleSite.topology D : GrothendieckTopology (SimplicialSpaceEtaleSite D))

/-- A morphism of discrete fibres is absorbed by a functor in a cancellation of two
inverse pairs. -/
private theorem rcspbCancelTwo {C E : Type*} [Category C] [IsDiscrete C] [Category E]
    (F : C ⥤ E) {p q : C} (e : p ⟶ q) {b c : E} (si : F.obj q ⟶ b) (ri : b ⟶ c)
    (r : c ⟶ b) (s : b ⟶ F.obj p) (hr : ri ≫ r = 𝟙 _)
    (hs : ∀ h : p = q, si ≫ s = eqToHom (congrArg F.obj h.symm)) :
    (F.map e ≫ 𝟙 _ ≫ si ≫ ri) ≫ r ≫ s = 𝟙 _ := by
  obtain rfl := IsDiscrete.eq_of_hom e
  rw [Subsingleton.elim e (𝟙 _), F.map_id, Category.id_comp, Category.id_comp,
    Category.assoc, reassoc_of% hr, hs rfl]
  rfl

/-- The augmentation 2-cell of a composite site arrow is the composite of the 2-cells. -/
private theorem rcspbSiteCell {U W Z : Tot} (r : U ⟶ W) (s : W ⟶ Z) :
    rcspbAlphaSite hS f hf a (r ≫ s) =
      rcspbAlphaCompGen hX s.hom.left r.hom.left (rcspbAlphaSite hS f hf a s)
        (rcspbAlphaSite hS f hf a r) := by
  apply Iso.ext
  rw [rcspbAlphaSite_eq hS f hf a (r ≫ s), rcspbAlphaCompGen_eq, rcspbAlphaSite_eq hS f hf a s,
    rcspbAlphaSite_eq hS f hf a r]
  simp only [Iso.symm_hom]
  refine Eq.symm ((Iso.comp_hom_eq_id (relativeCechEtaleAugmentationNaturality hS f hf a
    (r ≫ s))).1 ?_)
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext ⟨⟨t⟩⟩
  have hc := relativeCechEtaleAugmentationNaturality_comp_app hS f hf a r s T
    (ULift.up (Discrete.mk t))
  refine (congrArg (fun z => _ ≫ z) hc).trans ?_
  refine rcspbCancelTwo ((relativeCechEtaleObjectAugmentation hS f hf a Z).app T).toFunctor
    _ _ _ _ _ ?_ (fun _ => ?_)
  · exact congrArg (fun m => (m.as.app T).toNatTrans.app (ULift.up (Discrete.mk t)))
      (relativeCechEtaleAugmentationNaturality hS f hf a r).inv_hom_id
  · exact congrArg (fun m => (m.as.app T).toNatTrans.app
        (((ofPresheafHom r.hom.left.hom).app T).toFunctor.obj (ULift.up (Discrete.mk t))))
      (relativeCechEtaleAugmentationNaturality hS f hf a s).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- The comparison 2-cell of a restricted lift is the canonical composite. -/
private theorem rcspbRestrictCell {E E' : Tot}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (q : relativeCechEtaleLift hS f hf a E W) (r : E' ⟶ E) :
    ((relativeCechEtalePullbackRepresentable hS f hf a W).map r.op q).comparison.symm =
      rcspbAlphaCompGen hX q.liftedMap r.hom.left q.comparison.symm
        (rcspbAlphaSite hS f hf a r) := by
  rw [relativeCechEtalePullbackRepresentable_map_comparison, rcspbAlphaCompGen_eq,
    rcspbAlphaSite_eq]
  apply Iso.ext
  simp only [Iso.trans_symm, Iso.symm_hom, Iso.trans_hom, Category.assoc]
  refine congrArg (fun z => Bicategory.whiskerRight z _ ≫ _) ?_
  exact rcspbAlgSpaceThin _ _

/-- The pullback of sections along a composite site arrow. -/
private theorem rcspbSiteComp (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    {U W Z : Tot} (r : U ⟶ W) (s : W ⟶ Z)
    (z : ((inducedEtaleGeometricMorphism (relativeCechEtaleObjectAugmentation hS f hf a Z) hX
      (algebraicSpace_isDeligneMumford Z.obj.left)).L.obj F).obj.obj
        (op (identityChart Z.obj.left))) :
    rcspbPB hX (r ≫ s).hom.left (rcspbAlphaSite hS f hf a (r ≫ s)) F z =
      rcspbPB hX r.hom.left (rcspbAlphaSite hS f hf a r) F
        (rcspbPB hX s.hom.left (rcspbAlphaSite hS f hf a s) F z) :=
  (rcspbPB_heq hX (h := (r ≫ s).hom.left) (h' := r.hom.left ≫ s.hom.left) rfl _ _
    (heq_of_eq (rcspbSiteCell hS f hf a hX r s)) F z).trans
    (rcspbPB_comp hX s.hom.left r.hom.left _ _ F z)

/-- Below a covering sieve of the total site, the arrows from objects of the same degree
form a cover. -/
private theorem rcspbSameDegreeCover (C : Tot) (T : Sieve C) (hT : T ∈ K C) :
    ∃ R : Sieve C, R ∈ K C ∧ ∀ ⦃E : Tot⦄ (c : E ⟶ C), R c →
      ∃ (E₀ : Tot) (c₀ : E₀ ⟶ C) (t : E ⟶ E₀), c = t ≫ c₀ ∧ T c₀ ∧
        E₀.obj.right = C.obj.right := by
  let n := C.obj.right
  let V : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor :=
    ⟨C.obj.left, ofPresheafHom C.obj.hom.hom, (isEtaleSpaceHom_iff _).1 C.property⟩
  let I := SimplicialSpaceEtaleSite.degreeInclusion D n
  have hI : I.obj V = C := SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C
  let Jn := etaleTopology (ofAlgSpace ((D).obj n)).toSchPseudofunctor
  have : I.IsContinuous Jn K :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
  have : I.IsCocontinuous Jn K := degreeInclusion_isCocontinuous D n
  let S₁ : Sieve (I.obj V) := T.pullback (eqToHom hI)
  have hS₁ : S₁ ∈ K (I.obj V) := GrothendieckTopology.pullback_stable K (eqToHom hI) hT
  have hS₂ : (S₁.functorPullback I).functorPushforward I ∈ K (I.obj V) :=
    (CoverPreserving.of_isContinuous I Jn K).cover_preserve (I.cover_lift Jn K hS₁)
  refine ⟨((S₁.functorPullback I).functorPushforward I).pullback (eqToHom hI.symm),
    GrothendieckTopology.pullback_stable K (eqToHom hI.symm) hS₂, fun E c hc => ?_⟩
  obtain ⟨V₀, g, t, hg, hfac⟩ := hc
  refine ⟨I.obj V₀, I.map g ≫ eqToHom hI, t, ?_, hg, rfl⟩
  rw [← Category.assoc, ← hfac, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- A family of maps from the sections of the total module to the sections over the
identity charts which has the unit property and commutes with restriction along arrows
of one degree commutes with restriction along every arrow. -/
theorem rcspbSectionRestrict
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (s : ∀ C : Tot,
      (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.obj (op C)) →
        (((inducedEtaleGeometricMorphism (relativeCechEtaleObjectAugmentation hS f hf a C) hX
          (algebraicSpace_isDeligneMumford C.obj.left)).L.obj F).obj.obj
            (op (identityChart C.obj.left))))
    (hbij : ∀ C, Function.Bijective (s C))
    (hunit : ∀ (C : Tot) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (p : relativeCechEtaleLift hS f hf a C W) (x : F.obj.obj (op W)),
      s C (relativeCechChartEv hS f hf a hX F p
          (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app
            F).hom.app (op W) x)) =
        rcspbPB hX p.liftedMap p.comparison.symm F (rcspbGermIdEquiv hX W F x))
    (hsame : ∀ (C C' : Tot) (d : C' ⟶ C), C'.obj.right = C.obj.right →
      ∀ y, s C' (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
          d.op y) =
        rcspbPB hX d.hom.left (rcspbAlphaSite hS f hf a d) F (s C y))
    (C C' : Tot) (d : C' ⟶ C)
    (y : ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.obj (op C)) :
    s C' (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map d.op y) =
      rcspbPB hX d.hom.left (rcspbAlphaSite hS f hf a d) F (s C y) := by
  obtain ⟨T, hT, hrep⟩ := relativeCechLiftSectionsLocalRepresentatives hS f hf a hX F C y
  obtain ⟨R₀, hR₀, h₀⟩ := rcspbSameDegreeCover hS f hf a C T hT
  obtain ⟨R, hR, h₁⟩ := rcspbSameDegreeCover hS f hf a C' (R₀.pullback d)
    (GrothendieckTopology.pullback_stable K d hR₀)
  obtain ⟨z, hz⟩ := (hbij C').2
    (rcspbPB hX d.hom.left (rcspbAlphaSite hS f hf a d) F (s C y))
  rw [← hz]
  refine congrArg (s C') ?_
  refine (((isSheaf_iff_isSheaf_of_type _ _).1
    ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).property R
      hR).isSeparatedFor).ext (fun E c hc => ?_)
  obtain ⟨E₀, c₀, t, rfl, hc₀, hdeg⟩ := h₁ c hc
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  refine congrArg (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
    F).obj.map t.op) ?_
  apply (hbij E₀).1
  obtain ⟨E₁, b, v, hfac, hTb, hdegb⟩ := h₀ (c₀ ≫ d) hc₀
  obtain ⟨W, t', q, hq⟩ := hrep b hTb
  let x : F.obj.obj (op W) := t'.hom.app (op W) (rcspbUnitSection W)
  have hx : rcspbYonedaMap x = t' :=
    rcspbYonedaMap_eq_of_unitSection (rcspbYonedaMap_unitSection _)
  let η := (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.unit.app
    F).hom.app (op W) x)
  have hb : ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map b.op y =
      relativeCechChartEv hS f hf a hX F q η := by
    refine Eq.trans ?_ (rcspbEv_unit hS f hf a hX F q x).symm
    rw [hx]
    exact hq
  have hres : relativeCechChartEv hS f hf a hX F
        ((relativeCechEtalePullbackRepresentable hS f hf a W).map v.op q) η =
      ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map v.op
        (relativeCechChartEv hS f hf a hX F q η) := by
    rw [rcspbEv_unit, rcspbEv_unit]
    exact NatTrans.naturality_apply ((relativeCechLiftIdentification hS f hf a hX W).inv ≫
      ((relativeCotangentAugmentation hS f hf a hX).geometric.L.map
        (rcspbYonedaMap x)).hom) v.op q
  have hsq : ((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map c₀.op
        (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map d.op y) =
      relativeCechChartEv hS f hf a hX F
        ((relativeCechEtalePullbackRepresentable hS f hf a W).map v.op q) η := by
    rw [hres, ← hb, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      ← op_comp, hfac]
  have hrestr : rcspbPB hX
        ((relativeCechEtalePullbackRepresentable hS f hf a W).map v.op q).liftedMap
        ((relativeCechEtalePullbackRepresentable hS f hf a W).map v.op q).comparison.symm F
        (rcspbGermIdEquiv hX W F x) =
      rcspbPB hX v.hom.left (rcspbAlphaSite hS f hf a v) F
        (rcspbPB hX q.liftedMap q.comparison.symm F (rcspbGermIdEquiv hX W F x)) :=
    (rcspbPB_heq hX
      (h := ((relativeCechEtalePullbackRepresentable hS f hf a W).map v.op q).liftedMap)
      (h' := v.hom.left ≫ q.liftedMap) rfl _ _
      (heq_of_eq (rcspbRestrictCell hS f hf a hX q v)) F _).trans
      (rcspbPB_comp hX q.liftedMap v.hom.left _ _ F _)
  have hRHS : s E₀ (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj F).obj.map
        c₀.op z) =
      rcspbPB hX (c₀ ≫ d).hom.left (rcspbAlphaSite hS f hf a (c₀ ≫ d)) F (s C y) := by
    rw [hsame C' E₀ c₀ hdeg, hz]
    exact (rcspbSiteComp hS f hf a hX F c₀ d (s C y)).symm
  have harr : rcspbPB hX (c₀ ≫ d).hom.left (rcspbAlphaSite hS f hf a (c₀ ≫ d)) F (s C y) =
      rcspbPB hX (v ≫ b).hom.left (rcspbAlphaSite hS f hf a (v ≫ b)) F (s C y) :=
    congrArg (fun k : E₀ ⟶ C =>
      rcspbPB hX k.hom.left (rcspbAlphaSite hS f hf a k) F (s C y)) hfac
  rw [hRHS, harr, rcspbSiteComp hS f hf a hX F v b, ← hsame C E₁ b hdegb, hb, hunit, hsq,
    hunit, hrestr]

end HodgeAtoms.Stack
