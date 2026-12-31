module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.id_eval

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {B : Sheaf J CommRingCat.{u + 1}} {R : Sheaf K CommRingCat.{u + 1}}

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})] [HasSheafify J AddCommGrpCat.{u + 1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- The map out of a representable sheaf classifying a section commutes with sheaf maps. -/
private theorem sheafLv_naturality {F G : Sheaf J (Type (u + 1))} (f : F ⟶ G) {V : C}
    (x : F.obj.obj (op V)) :
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V) G).symm
        (yonedaEquiv.symm (f.hom.app (op V) x)) =
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj V) F).symm
        (yonedaEquiv.symm x) ≫ f := by
  rw [← Adjunction.homEquiv_naturality_right_symm]
  exact congrArg _ (yonedaEquiv_symm_naturality_right V f.hom x).symm

/-- The pullback comparison of the identity morphism sends a pulled back section at a point to
the value of the section at that point. -/
private theorem modulePullbackIdIso_pointValue
    (M : SheafOfModules.{u + 1} (ringCatSheaf B)) {V U : C}
    (w : ((RingedToposMorphism.id B).geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (m : M.val.obj (op V)) :
    (((modulePullbackIdIso B).hom.app M).val.app (op U)).hom
        (modulePullbackPointValue (RingedToposMorphism.id B) M w m) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M)
        (RingedToposMorphism.id B).geometric w m := by
  refine (modulePullbackPointValue_app _ M M _ w m).trans ?_
  refine congrArg _ ?_
  refine (modulePullbackMateOnTypes_homEquiv_section _ M M _ V m).trans ?_
  have h := congrArg (fun z : M ⟶ M => (z.val.app (op V)).hom m)
    (modulePullbackIdIso_unit_pub B M)
  have h1 := congrArg (fun z => ((z : M ⟶ (moduleDirectImage (RingedToposMorphism.id B)).obj M).val.app
      (op V)).hom m)
    ((modulePullbackDirectImageAdjunction B B (RingedToposMorphism.id B)).homEquiv_unit M M
      ((modulePullbackIdIso B).hom.app M))
  refine h1.trans ?_
  exact (moduleDirectImageIdIso_hom_app_apply B M (op V) _).symm.trans h

/-- The inverse identity comparison sends a section to its point value
at the unit section of the sheafified representable. -/
theorem modulePullbackIdIso_inv_pointValue {C : Type (u+1)} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (R : Sheaf J CommRingCat.{u+1}) (M : SheafOfModules.{u+1} (ringCatSheaf R))
    (V : C) (m : M.val.obj (op V)) :
    ((modulePullbackIdIso R).inv.app M).val.app (op V) m =
      modulePullbackPointValue (RingedToposMorphism.id R) M
        (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) m := by
  let I := RingedToposMorphism.id R
  let i := modulePullbackIdIso R
  let w := ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
  have he := (modulePullbackIdIso_pointValue (B := R) M w m).trans
    (evaluateDirectImageSection_id_self R
      ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u+1})).obj M) V m)
  have h₂ := congrArg (fun z : (modulePullback R R I).obj M ⟶ (modulePullback R R I).obj M =>
    (z.val.app (op V)).hom (modulePullbackPointValue I M w m)) (i.hom_inv_id_app M)
  exact (congrArg (fun z => ((i.inv.app M).val.app (op V)).hom z) he.symm).trans h₂

/-- For a ringed retraction, the composition, two morphism and identity comparisons take a
section pulled back twice at a nested point to the value of the section there. -/
theorem ringedRetraction_modulePullback_pointValue
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    (M : SheafOfModules.{u + 1} (ringCatSheaf B)) {V : C} {U : D} {X : C}
    (a : (p.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (a' : (d.geometric.L.obj
      ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op X))
    (m : M.val.obj (op V)) :
    ((((modulePullbackCompIso p d).inv.app M ≫ (modulePullbackTwoIso e).hom.app M ≫
          (modulePullbackIdIso B).hom.app M).val.app (op X)).hom
        (modulePullbackPointValue d ((modulePullback B R p).obj M) a'
          (modulePullbackPointValue p M a m))) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M)
        (RingedToposMorphism.id B).geometric
        ((e.toGeometricIso.alpha.hom.app
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op X)
          (show ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
              (yoneda.obj V))).obj.obj (op X) from
            (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
              (yonedaEquiv.symm a))).hom.app (op X) a')) m := by
  let n : ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op X) :=
    (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm a))).hom.app (op X) a'
  have h1 := modulePullbackPointValue_compIso p d M a a' m
  have hci : ∀ x, (((modulePullbackCompIso p d).inv.app M).val.app (op X)).hom
      ((((modulePullbackCompIso p d).hom.app M).val.app (op X)).hom x) = x := fun x =>
    congrArg (fun z : (modulePullback B B (p.comp d)).obj M ⟶
        (modulePullback B B (p.comp d)).obj M => (z.val.app (op X)).hom x)
      ((modulePullbackCompIso p d).hom_inv_id_app M)
  have h2 : (((modulePullbackCompIso p d).inv.app M).val.app (op X)).hom
      (modulePullbackPointValue d ((modulePullback B R p).obj M) a'
        (modulePullbackPointValue p M a m)) = modulePullbackPointValue (p.comp d) M n m :=
    (congrArg _ h1.symm).trans (hci _)
  change (((modulePullbackIdIso B).hom.app M).val.app (op X)).hom
      ((((modulePullbackTwoIso e).hom.app M).val.app (op X)).hom
        ((((modulePullbackCompIso p d).inv.app M).val.app (op X)).hom
          (modulePullbackPointValue d ((modulePullback B R p).obj M) a'
            (modulePullbackPointValue p M a m)))) = _
  rw [h2, modulePullbackPointValue_twoIso]
  exact modulePullbackIdIso_pointValue M _ m

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})] [HasSheafify J AddCommGrpCat.{u + 1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})] [HasSheafify K AddCommGrpCat.{u + 1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- The section of a ringed retraction takes the value of a ring section at a nested point to the
section pulled back twice. -/
theorem ringedRetraction_ringSection_pointValue
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    {V : C} {U : D} {X : C}
    (a : (p.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (a' : (d.geometric.L.obj
      ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op X))
    (b : B.obj.obj (op V)) :
    (structureSheafSectionOfRingedRetraction p d e).1.hom.app (op X)
        (evaluateDirectImageSection
          (F := (sheafCompose J (forget CommRingCat.{u + 1})).obj B)
          (RingedToposMorphism.id B).geometric
          ((e.toGeometricIso.alpha.hom.app
            ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op X)
            (show ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
                (yoneda.obj V))).obj.obj (op X) from
              (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
                (yonedaEquiv.symm a))).hom.app (op X) a')) b) =
      cotangentPulledBackRingSections d.geometric (𝟙 _) a'
        (cotangentPulledBackRingSections p.geometric p.structureMap a b) := by
  let H := sheafCompose J (forget CommRingCat.{u + 1})
  let HK := sheafCompose K (forget CommRingCat.{u + 1})
  let α := e.toGeometricIso.alpha
  let unit := RingedToposMorphism.inverseImageIdentityComparison J
  let k := RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso
  let c := RingedToposMorphism.inverseImageCompositionComparison p.geometric d.geometric
  let lvb : (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V) ⟶ H.obj B :=
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm b)
  let lva : (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U) ⟶
      p.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) :=
    ((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm a)
  let n : ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op X) := (d.geometric.L.map lva).hom.app (op X) a'
  have hU : H.map (unit.hom.app B) = 𝟙 (H.obj B) := by
    dsimp only [unit]
    rw [RingedToposMorphism.inverseImageIdentityComparison_hom_app]
    rfl
  have hUi : H.map (unit.inv.app B) = 𝟙 (H.obj B) := by
    have h := congrArg H.map (unit.inv_hom_id_app B)
    rw [H.map_comp, H.map_id, hU] at h
    exact (Category.comp_id _).symm.trans h
  have hk : H.map (k.hom.app B) = α.hom.app (H.obj B) := by rfl
  have hki : H.map (k.hom.app B) ≫ H.map (k.inv.app B) = 𝟙 _ := by
    rw [← H.map_comp, k.hom_inv_id_app]
    exact H.map_id _
  have hC : H.map (c.hom.app B) = 𝟙 (d.geometric.L.obj (p.geometric.L.obj (H.obj B))) := by
    have h := ringedComposite_underlyingStructureMap
      (⟨p.geometric, 𝟙 _⟩ : RingedToposMorphism B ((ringedInverseImage p.geometric).obj B))
      (⟨d.geometric, 𝟙 _⟩ : RingedToposMorphism ((ringedInverseImage p.geometric).obj B)
        ((ringedInverseImage d.geometric).obj ((ringedInverseImage p.geometric).obj B)))
    rw [RingedToposMorphism.comp_structureMap] at h
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  have key : α.hom.app (H.obj B) ≫ H.map (structureSheafSectionOfRingedRetraction p d e).1 =
      d.geometric.L.map (HK.map p.structureMap) := by
    rw [structureSheafSectionOfRingedRetraction_fst]
    change α.hom.app (H.obj B) ≫ (H.map (unit.inv.app B) ≫ H.map (k.inv.app B) ≫
      H.map (c.hom.app B) ≫ H.map ((ringedInverseImage d.geometric).map p.structureMap)) = _
    erw [hUi, hC, Category.id_comp, Category.id_comp, ← hk, ← Category.assoc, hki]
    exact Category.id_comp _
  have hnat : lvb.hom.app (op X) ((α.hom.app ((presheafToSheaf J (Type (u + 1))).obj
        (yoneda.obj V))).hom.app (op X) n) =
      (α.hom.app (H.obj B)).hom.app (op X) ((d.geometric.L.map (p.geometric.L.map lvb)).hom.app
        (op X) n) :=
    (congrArg (fun f => f.hom.app (op X) n) (α.hom.naturality lvb)).symm
  have hz : ((sheafificationAdjunction K (Type (u + 1))).homEquiv (yoneda.obj U) (HK.obj R)).symm
        (yonedaEquiv.symm (show (HK.obj R).obj.obj (op U) from
          cotangentPulledBackRingSections p.geometric p.structureMap a b)) =
      lva ≫ p.geometric.L.map lvb ≫ HK.map p.structureMap := by
    rw [← pulledBackRingSections_eval p.geometric p.structureMap a b]
    exact sheafLv_naturality _ a
  change (H.map (structureSheafSectionOfRingedRetraction p d e).1).hom.app (op X)
      (lvb.hom.app (op X) ((α.hom.app ((presheafToSheaf J (Type (u + 1))).obj
        (yoneda.obj V))).hom.app (op X) n)) = _
  rw [hnat]
  refine (congrArg (fun f => f.hom.app (op X) ((d.geometric.L.map (p.geometric.L.map lvb)).hom.app
    (op X) n)) key).trans ?_
  rw [← pulledBackRingSections_eval d.geometric (𝟙 _) a', hz]
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  exact (congrArg (fun m => m.hom.app (op X) n)
    (d.geometric.L.map_comp (p.geometric.L.map lvb) (HK.map p.structureMap))).symm

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})] [HasSheafify J AddCommGrpCat.{u + 1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})] [HasSheafify K AddCommGrpCat.{u + 1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- Maps out of the underlying sheaf of the structure sheaf of a ringed retraction agree when
they agree on the values of all ring sections at nested points. -/
theorem ringedRetraction_hom_ext_nestedPoints
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    {Y : Sheaf J (Type (u + 1))}
    (f₁ f₂ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶ Y)
    (h : ∀ (V : C) (U : D) (X : C)
      (a : (p.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (a' : (d.geometric.L.obj
        ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op X))
      (b : B.obj.obj (op V)),
      f₁.hom.app (op X) (evaluateDirectImageSection
          (F := (sheafCompose J (forget CommRingCat.{u + 1})).obj B)
          (RingedToposMorphism.id B).geometric
          ((e.toGeometricIso.alpha.hom.app
            ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op X)
            (show ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
                (yoneda.obj V))).obj.obj (op X) from
              (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
                (yonedaEquiv.symm a))).hom.app (op X) a')) b) =
        f₂.hom.app (op X) (evaluateDirectImageSection
          (F := (sheafCompose J (forget CommRingCat.{u + 1})).obj B)
          (RingedToposMorphism.id B).geometric
          ((e.toGeometricIso.alpha.hom.app
            ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op X)
            (show ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
                (yoneda.obj V))).obj.obj (op X) from
              (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
                (yonedaEquiv.symm a))).hom.app (op X) a')) b)) :
    f₁ = f₂ := by
  let H := sheafCompose J (forget CommRingCat.{u + 1})
  let α := e.toGeometricIso.alpha
  have hg : (show d.geometric.L.obj (p.geometric.L.obj (H.obj B)) ⟶ Y from
      α.hom.app (H.obj B) ≫ f₁) = α.hom.app (H.obj B) ≫ f₂ := by
    apply (d.geometric.adj.homEquiv _ _).injective
    apply (p.geometric.adj.homEquiv _ _).injective
    refine Sheaf.hom_ext (NatTrans.ext (funext fun V => ?_))
    refine ConcreteCategory.hom_ext _ _ fun b => ?_
    refine evaluateDirectImageSection_ext p.geometric fun U a => ?_
    refine evaluateDirectImageSection_ext d.geometric fun X a' => ?_
    let lvb : (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop) ⟶ H.obj B :=
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm b)
    let lva : (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U) ⟶
        p.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop)) :=
      ((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm a)
    let n : ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
        (yoneda.obj V.unop))).obj.obj (op X) := (d.geometric.L.map lva).hom.app (op X) a'
    have hlv : ((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm ((p.geometric.L.map lvb).hom.app (op U) a)) =
        lva ≫ p.geometric.L.map lvb := sheafLv_naturality _ a
    have key : ∀ f : H.obj B ⟶ Y,
        evaluateDirectImageSection d.geometric a'
          (evaluateDirectImageSection p.geometric a
            (((p.geometric.adj.homEquiv _ _) ((d.geometric.adj.homEquiv _ _)
              (show d.geometric.L.obj (p.geometric.L.obj (H.obj B)) ⟶ Y from
                α.hom.app (H.obj B) ≫ f))).hom.app V b)) =
          f.hom.app (op X) (evaluateDirectImageSection (F := H.obj B)
            (RingedToposMorphism.id B).geometric
            ((α.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop))).hom.app
              (op X) n) b) := by
      intro f
      refine (congrArg (evaluateDirectImageSection d.geometric a')
        (evaluateDirectImageSection_transpose p.geometric _ a b)).trans ?_
      refine (evaluateDirectImageSection_transpose d.geometric _ a'
        ((p.geometric.L.map lvb).hom.app (op U) a)).trans ?_
      rw [hlv, d.geometric.L.map_comp]
      change f.hom.app (op X) ((α.hom.app (H.obj B)).hom.app (op X)
          ((d.geometric.L.map (p.geometric.L.map lvb)).hom.app (op X) n)) =
        f.hom.app (op X) (lvb.hom.app (op X)
          ((α.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V.unop))).hom.app
            (op X) n))
      exact congrArg _ (congrArg (fun g => g.hom.app (op X) n) (α.hom.naturality lvb))
    exact (key f₁).trans ((h V.unop U X a a' b).trans (key f₂).symm)
  exact (cancel_epi (α.hom.app (H.obj B))).1 hg

end HodgeAtoms.Stack
