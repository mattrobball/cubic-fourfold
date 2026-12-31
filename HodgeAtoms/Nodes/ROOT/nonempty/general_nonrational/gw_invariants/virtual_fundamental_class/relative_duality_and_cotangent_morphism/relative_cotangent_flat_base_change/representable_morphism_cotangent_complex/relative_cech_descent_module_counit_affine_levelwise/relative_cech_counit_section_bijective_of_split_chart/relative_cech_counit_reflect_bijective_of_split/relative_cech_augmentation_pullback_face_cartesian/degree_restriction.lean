module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_local_unit_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open SimplicialSpaceEtaleSite

universe u

section General

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A section of the sheafification of a representable over an image object is locally an arrow. -/
theorem sheafifiedRepresentable_locally_arrow (F : D ⥤ C) [F.IsContinuous K J]
    [F.IsCocontinuous K J] (Z : C) (W : D)
    (q : ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj Z)).obj.obj (op (F.obj W))) :
    ∃ S ∈ K W, ∀ ⦃W' : D⦄ (v : W' ⟶ W), S v → ∃ g : F.obj W' ⟶ Z,
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj Z)).obj.map (F.map v).op q =
        ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app
          (op (F.obj W')) g := by
  have h1 := Presheaf.imageSieve_mem J (toSheafify J (yoneda.obj Z)) q
  refine ⟨(Presheaf.imageSieve (toSheafify J (yoneda.obj Z)) q).functorPullback F,
    F.cover_lift K J h1, fun W' v hv => ?_⟩
  obtain ⟨g, hg⟩ := hv
  exact ⟨g, hg.symm⟩

/-- The map from a sheafified representable classifying a section sends an arrow to the
restriction of the section. -/
theorem sheafifiedRepresentable_map_arrow (G : Sheaf J (Type (u + 1))) (Z V : C)
    (x : G.obj.obj (op Z)) (g : V ⟶ Z) :
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm x)).hom.app (op V)
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app (op V) g) =
      G.obj.map g.op x := by
  have h : (sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z) ≫
      (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm x)).hom = yonedaEquiv.symm x :=
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) g
  exact h'.trans (yonedaEquiv_symm_app_apply x (op V) g)

/-- Applying the map of sheafified representables induced by `g` to the image of `h` is the
image of `h ≫ g`. -/
theorem sheafifiedRepresentable_unit_map (Z V W : C) (g : V ⟶ Z) (h : W ⟶ V) :
    ((presheafToSheaf J (Type (u + 1))).map (yoneda.map g)).hom.app (op W)
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj V)).app (op W) h) =
      ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app (op W) (h ≫ g) := by
  have hnat := (sheafificationAdjunction J (Type (u + 1))).unit_naturality (yoneda.map g)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op W)) h
  refine h'.trans ?_
  change ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app (op W)
    (h ≫ g) = _
  rfl

/-- Restricting the image of `g` along `h` is the image of `h ≫ g`. -/
theorem sheafifiedRepresentable_unit_restrict (Z V W : C) (g : V ⟶ Z) (h : W ⟶ V) :
    ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj Z)).obj.map h.op
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app (op V) g) =
      ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app (op W) (h ≫ g) := by
  have hnat := ConcreteCategory.congr_hom
    (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).naturality h.op) g
  refine hnat.symm.trans ?_
  change ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app (op W)
    (h ≫ g) = _
  rfl

end General

/-- Module pullback along the degree restriction morphism is degree restriction, and the value of
a pulled back section at the identity point of a degree chart is that section. -/
theorem exists_simplicialDegreeRestrictionPullbackIso
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (j : SemiSimplexCategoryᵒᵖ) :
    ∃ e : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor,
        ((simplicialDegreeRingedRestriction D j).geometric.L.obj
          ((presheafToSheaf (topology D) (Type (u + 1))).obj
            (yoneda.obj ((degreeInclusion D j).obj W)))).obj.obj (op W),
      (∀ (G : Sheaf (topology D) (Type (u + 1)))
          (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
          (x : G.obj.obj (op ((degreeInclusion D j).obj W))),
        HEq (((simplicialDegreeRingedRestriction D j).geometric.L.map
          (((sheafificationAdjunction (topology D) (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm x))).hom.app (op W) (e W)) x) ∧
      ∀ N : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        ∃ θ : (modulePullback (SimplicialSpaceEtaleSite.structureSheaf D)
            (structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor)
            (simplicialDegreeRingedRestriction D j)).obj N ≅ (degreeModuleRestriction D j).obj N,
          ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
            (y : N.val.obj (op ((degreeInclusion D j).obj W))),
            (θ.hom.val.app (op W)).hom
                (modulePullbackPointValue (simplicialDegreeRingedRestriction D j) N (e W) y) =
              (((eqToIso (degreeModuleRestriction_eq D j)).app N).inv.val.app (op W)).hom y := by
  generalize hp : simplicialDegreeRingedRestriction D j = p
  rw [simplicialDegreeRingedRestriction_eq D j] at hp
  subst hp
  let J := topology D
  let K := etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor
  let F := degreeInclusion D j
  letI _i1 : F.IsContinuous K J :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D j H)⟩
  letI _i2 : F.IsCocontinuous K J := simplicial_degreeInclusion_isCocontinuous_aux D j
  let geo : GeometricMorphism J K :=
    { L := F.sheafPushforwardContinuous (Type (u + 1)) K J
      R := F.sheafPushforwardCocontinuous (Type (u + 1)) K J
      adj := F.sheafAdjunctionCocontinuous (Type (u + 1)) K J
      preservesFiniteLimits := inferInstance }
  let B := SimplicialSpaceEtaleSite.structureSheaf D
  let Bn := structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor
  let β : Bn ≅ (F.sheafPushforwardContinuous CommRingCat.{u + 1} K J).obj B :=
    ObjectProperty.isoMk _ (simplicialDegreeStructureSheafIso (X := D) j)
  let α := ringedInverseImageIsoOfIso geo F B (Iso.refl _)
  let p : RingedToposMorphism B Bn := ⟨geo, (α ≪≫ β.symm).hom⟩
  let h : ∀ Z : SimplicialSpaceEtaleSite D, Sheaf J (Type (u + 1)) :=
    fun Z => (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj Z)
  let ι : ∀ (Z V : SimplicialSpaceEtaleSite D), (V ⟶ Z) → (h Z).obj.obj (op V) :=
    fun Z V g => ((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj Z)).app (op V) g
  let e : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor,
      (p.geometric.L.obj (h (F.obj W))).obj.obj (op W) :=
    fun W => ι (F.obj W) (F.obj W) (𝟙 _)
  have he : ∀ (G : Sheaf J (Type (u + 1)))
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (x : G.obj.obj (op (F.obj W))),
      (p.geometric.L.map (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm x))).hom.app (op W) (e W) = x := by
    intro G W x
    refine (sheafifiedRepresentable_map_arrow (J := J) G (F.obj W) (F.obj W) x (𝟙 _)).trans ?_
    exact ConcreteCategory.congr_hom (G.obj.map_id _) x
  refine ⟨e, fun G W x => heq_of_eq (he G W x), fun N => ?_⟩
  let φ : ringCatSheaf Bn ⟶
      (F.sheafPushforwardContinuous RingCat.{u + 1} K J).obj (ringCatSheaf B) :=
    (sheafCompose K (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map β.hom
  let T : SheafOfModules.{u + 1} (ringCatSheaf Bn) := (SheafOfModules.pushforward.{u + 1} φ).obj N
  let UN := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose J (forget AddCommGrpCat.{u + 1})).obj N
  -- the value of the classifying map of a section of N at a point
  let c : ∀ V : SimplicialSpaceEtaleSite D, N.val.obj (op V) → (h V ⟶ UN) := fun V m =>
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (show UN.obj.obj (op V) from m))
  let ev : ∀ (V : SimplicialSpaceEtaleSite D) (m : N.val.obj (op V))
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor),
      (h V).obj.obj (op (F.obj W)) → N.val.obj (op (F.obj W)) :=
    fun V m W q => (c V m).hom.app (op (F.obj W)) q
  have hres : ∀ (V : SimplicialSpaceEtaleSite D) (m : N.val.obj (op V))
      (W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor) (v : W' ⟶ W)
      (q : (h V).obj.obj (op (F.obj W))) (g : F.obj W' ⟶ V),
      (h V).obj.map (F.map v).op q = ι V (F.obj W') g →
      N.val.map (F.map v).op (ev V m W q) = N.val.map g.op m := by
    intro V m W W' v q g hg
    have h1 := (NatTrans.naturality_apply (c V m).hom (F.map v).op q).symm
    refine h1.trans ?_
    rw [hg]
    exact sheafifiedRepresentable_map_arrow (J := J) UN V (F.obj W') m g
  have hsep : ∀ (Q : SheafOfModules.{u + 1} (ringCatSheaf Bn))
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (S : Sieve W), S ∈ K W → ∀ a b : Q.val.obj (op W),
      (∀ ⦃W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor⦄
        (v : W' ⟶ W), S v → Q.val.map v.op a = Q.val.map v.op b) → a = b := by
    intro Q W S hS a b hab
    have hs := (isSheaf_iff_isSheaf_of_type K _).1
      ((sheafCompose K (forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf (ringCatSheaf Bn)).obj Q)).property S hS
    exact hs.isSeparatedFor.ext (fun W' v hv => hab v hv)
  have hsepN : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (S : Sieve W), S ∈ K W → ∀ a b : N.val.obj (op (F.obj W)),
      (∀ ⦃W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor⦄
        (v : W' ⟶ W), S v → N.val.map (F.map v).op a = N.val.map (F.map v).op b) → a = b :=
    fun W S hS a b hab => hsep T W S hS a b hab
  have hloc := fun (V : SimplicialSpaceEtaleSite D)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (q : (h V).obj.obj (op (F.obj W))) =>
    sheafifiedRepresentable_locally_arrow (J := J) (K := K) F V W q
  have hadd : ∀ (V : SimplicialSpaceEtaleSite D) (m m' : N.val.obj (op V))
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (q : (h V).obj.obj (op (F.obj W))),
      ev V (m + m') W q = ev V m W q + ev V m' W q := by
    intro V m m' W q
    obtain ⟨S, hS, hg⟩ := hloc V W q
    refine hsepN W S hS _ _ (fun W' v hv => ?_)
    obtain ⟨g, hg⟩ := hg v hv
    refine (hres V (m + m') W W' v q g hg).trans ?_
    refine (map_add (N.val.map g.op).hom m m').trans ?_
    refine Eq.trans ?_ (map_add (N.val.map (F.map v).op).hom _ _).symm
    exact congrArg₂ (· + ·) (hres V m W W' v q g hg).symm (hres V m' W W' v q g hg).symm
  -- the ring values
  let ψ : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor,
      Bn.obj.obj (op W) ⟶ B.obj.obj (op (F.obj W)) :=
    fun W => (simplicialDegreeStructureSheafIso (X := D) j).hom.app (op W)
  let UB := (sheafCompose J (forget CommRingCat.{u + 1})).obj B
  let cb : ∀ V : SimplicialSpaceEtaleSite D, B.obj.obj (op V) → (h V ⟶ UB) := fun V b =>
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (show UB.obj.obj (op V) from b))
  have hpb : ∀ (V : SimplicialSpaceEtaleSite D) (b : B.obj.obj (op V))
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (q : (h V).obj.obj (op (F.obj W))),
      ψ W (show Bn.obj.obj (op W) from
          cotangentPulledBackRingSections p.geometric p.structureMap q b) =
        (show B.obj.obj (op (F.obj W)) from (cb V b).hom.app (op (F.obj W)) q) := by
    intro V b W q
    have h1 : (show Bn.obj.obj (op W) from
          cotangentPulledBackRingSections p.geometric p.structureMap q b) =
        (simplicialDegreeStructureSheafIso (X := D) j).inv.app (op W)
          (show B.obj.obj (op (F.obj W)) from (cb V b).hom.app (op (F.obj W)) q) := by
      have h2 := evaluateDirectImageSection_ring geo p.structureMap q b
      refine h2.symm.trans ?_
      have h3 := congrArg (fun m => m.hom.app (op V) b)
        (RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget geo B Bn
          p.structureMap)
      refine (congrArg (evaluateDirectImageSection
        (F := (sheafCompose K (forget CommRingCat.{u + 1})).obj Bn) geo q) h3).trans ?_
      refine (evaluateDirectImageSection_transpose geo _ q _).trans ?_
      exact congrArg ((simplicialDegreeStructureSheafIso (X := D) j).inv.app (op W))
        (ringedInverseImageIsoOfIso_hom_app geo F B (Iso.refl _) (op W)
          ((geo.L.map (cb V b)).hom.app (op W) q))
    rw [h1]
    exact ConcreteCategory.congr_hom
      ((simplicialDegreeStructureSheafIso (X := D) j).inv_hom_id_app (op W)) _
  have hsmul : ∀ (V : SimplicialSpaceEtaleSite D)
      (b : (ringCatSheaf B).obj.obj (op V)) (m : N.val.obj (op V))
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (q : (h V).obj.obj (op (F.obj W))),
      ev V (b • m) W q =
        (show (ringCatSheaf B).obj.obj (op (F.obj W)) from
          (cb V b).hom.app (op (F.obj W)) q) • ev V m W q := by
    intro V b m W q
    obtain ⟨S, hS, hg⟩ := hloc V W q
    refine hsepN W S hS _ _ (fun W' v hv => ?_)
    obtain ⟨g, hg⟩ := hg v hv
    have hb : (ringCatSheaf B).obj.map (F.map v).op
          (show (ringCatSheaf B).obj.obj (op (F.obj W)) from
            (cb V b).hom.app (op (F.obj W)) q) =
        (ringCatSheaf B).obj.map g.op b := by
      have h1 := (NatTrans.naturality_apply (cb V b).hom (F.map v).op q).symm
      refine h1.trans ?_
      rw [hg]
      exact sheafifiedRepresentable_map_arrow (J := J) UB V (F.obj W') b g
    rw [hres V (b • m) W W' v q g hg]
    refine (N.val.map_smul g.op b m).trans ?_
    refine Eq.trans ?_ (N.val.map_smul (F.map v).op _ _).symm
    rw [hres V m W W' v q g hg, hb]
    rfl
  -- the module map into the direct image
  let s : ∀ V : SimplicialSpaceEtaleSite D, N.val.obj (op V) →
      ((moduleDirectImage p).obj T).val.obj (op V) := fun V m =>
    (geo.adj.unit.app UN).hom.app (op V) m
  have hev : ∀ (V : SimplicialSpaceEtaleSite D) (m : N.val.obj (op V))
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (q : (h V).obj.obj (op (F.obj W))),
      evaluateDirectImageSection (F := geo.L.obj UN) geo q
        ((geo.adj.unit.app UN).hom.app (op V) m) = ev V m W q := by
    intro V m W q
    have h1 : (geo.adj.unit.app UN).hom.app (op V) m =
        ((geo.adj.homEquiv UN (geo.L.obj UN) (𝟙 _)).hom.app (op V)) m := by
      rw [Adjunction.homEquiv_id]
    rw [h1]
    refine (evaluateDirectImageSection_transpose geo (𝟙 (geo.L.obj UN)) q m).trans ?_
    rw [Category.comp_id]
    rfl
  have sadd : ∀ (V : SimplicialSpaceEtaleSite D) (m m' : N.val.obj (op V)),
      s V (m + m') = s V m + s V m' := by
    intro V m m'
    refine evaluateDirectImageSection_ext (g := geo) (fun W q => ?_)
    have hl := (evaluateDirectImageSection_linear p T q).1 (s V m) (s V m')
    refine (hev V (m + m') W q).trans ((hadd V m m' W q).trans ?_)
    exact (congrArg₂ (fun (x y : N.val.obj (op (F.obj W))) => x + y) (hev V m W q)
      (hev V m' W q)).symm.trans hl.symm
  have ssmul : ∀ (V : SimplicialSpaceEtaleSite D) (b : (ringCatSheaf B).obj.obj (op V))
      (m : N.val.obj (op V)), s V (b • m) = b • s V m := by
    intro V b m
    refine evaluateDirectImageSection_ext (g := geo) (fun W q => ?_)
    have hl := (evaluateDirectImageSection_linear p T q).2 b (s V m)
    refine (hev V (b • m) W q).trans ((hsmul V b m W q).trans ?_)
    refine Eq.trans ?_ hl.symm
    exact congrArg₂ (fun (r : (ringCatSheaf B).obj.obj (op (F.obj W)))
      (x : N.val.obj (op (F.obj W))) => r • x) (hpb V b W q).symm (hev V m W q).symm
  let τ : N.val.presheaf ⟶ ((moduleDirectImage p).obj T).val.presheaf :=
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk' (s V.unop) (sadd V.unop))
      naturality := fun V V' f => by
        ext m
        exact NatTrans.naturality_apply (geo.adj.unit.app UN).hom f m }
  let t : N ⟶ (moduleDirectImage p).obj T :=
    ⟨PresheafOfModules.homMk τ (fun V b m => ssmul V.unop b m)⟩
  let a := ((modulePullbackDirectImageAdjunction B Bn p).homEquiv N T).symm t
  let P := (modulePullback B Bn p).obj N
  have hval : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (y : N.val.obj (op (F.obj W))),
      (a.val.app (op W)).hom (modulePullbackPointValue p N (e W) y) = y := by
    intro W y
    refine (modulePullbackPointValue_app p N T a (e W) y).trans ?_
    have hm : (modulePullbackMateOnTypes p N T a).hom.app (op (F.obj W)) y = s (F.obj W) y := by
      refine (modulePullbackMateOnTypes_homEquiv_section p N T a (F.obj W) y).trans ?_
      have hat : (modulePullbackDirectImageAdjunction B Bn p).homEquiv N T a = t :=
        Equiv.apply_symm_apply _ _
      exact congrArg (fun z : N ⟶ (moduleDirectImage p).obj T => (z.val.app (op (F.obj W))).hom y)
        hat
    rw [hm]
    refine (hev (F.obj W) y W (e W)).trans ?_
    exact he UN W y
  -- the values of pulled back sections at identity points
  have badd : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (y y' : N.val.obj (op (F.obj W))),
      modulePullbackPointValue p N (e W) (y + y') =
        modulePullbackPointValue p N (e W) y + modulePullbackPointValue p N (e W) y' :=
    fun W y y' => (modulePullbackPointValue_linear p N (e W)).1 y y'
  have bsmul : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (b : (ringCatSheaf Bn).obj.obj (op W)) (y : N.val.obj (op (F.obj W))),
      b • modulePullbackPointValue p N (e W) y =
        modulePullbackPointValue p N (e W)
          ((show (ringCatSheaf B).obj.obj (op (F.obj W)) from ψ W b) • y) := by
    intro W b y
    have h1 := (modulePullbackPointValue_linear p N (e W)).2 (ψ W b) y
    have h2 : (show Bn.obj.obj (op W) from
        cotangentPulledBackRingSections p.geometric p.structureMap (e W) (ψ W b)) = b := by
      have h3 : ψ W (show Bn.obj.obj (op W) from
          cotangentPulledBackRingSections p.geometric p.structureMap (e W) (ψ W b)) =
          ψ W b :=
        (hpb (F.obj W) (ψ W b) W (e W)).trans (he UB W (ψ W b))
      have h4 := congrArg ((simplicialDegreeStructureSheafIso (X := D) j).inv.app (op W)) h3
      have h5 : ∀ z : Bn.obj.obj (op W),
          (simplicialDegreeStructureSheafIso (X := D) j).inv.app (op W) (ψ W z) = z := fun z =>
        ConcreteCategory.congr_hom
          ((simplicialDegreeStructureSheafIso (X := D) j).hom_inv_id_app (op W)) z
      exact (h5 _).symm.trans (h4.trans (h5 b))
    refine Eq.trans ?_ h1.symm
    exact congrArg (fun r : (ringCatSheaf Bn).obj.obj (op W) =>
      r • modulePullbackPointValue p N (e W) y) h2.symm
  have bres : ∀ (W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (v : W' ⟶ W) (y : N.val.obj (op (F.obj W))),
      P.val.map v.op (modulePullbackPointValue p N (e W) y) =
        modulePullbackPointValue p N (e W') (N.val.map (F.map v).op y) := by
    intro W W' v y
    refine (modulePullbackPointValue_restrict p N v (e W) y).symm.trans ?_
    refine Eq.trans ?_ (modulePullbackPointValue_map p N (F.map v) (e W') y).symm
    refine congrArg (fun q : (p.geometric.L.obj (h (F.obj W))).obj.obj (op W') =>
      modulePullbackPointValue p N q y) ?_
    have hr := sheafifiedRepresentable_unit_restrict (J := J) (F.obj W) (F.obj W) (F.obj W')
      (𝟙 (F.obj W)) (F.map v)
    rw [Category.comp_id] at hr
    have hm := sheafifiedRepresentable_unit_map (J := J) (F.obj W) (F.obj W') (F.obj W')
      (F.map v) (𝟙 (F.obj W'))
    rw [Category.id_comp] at hm
    exact hr.trans hm.symm
  -- every section of the pullback is locally such a value
  let Good : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor,
      P.val.obj (op W) → Prop := fun W z =>
    ∃ S ∈ K W, ∀ ⦃W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor⦄
      (v : W' ⟶ W), S v → ∃ y : N.val.obj (op (F.obj W')),
        P.val.map v.op z = modulePullbackPointValue p N (e W') y
  have gres : ∀ (W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (v : W' ⟶ W) (z : P.val.obj (op W)), Good W z → Good W' (P.val.map v.op z) := by
    rintro W W' v z ⟨S, hS, hz⟩
    refine ⟨S.pullback v, K.pullback_stable v hS, fun W'' v' hv' => ?_⟩
    obtain ⟨y, hy⟩ := hz (v' ≫ v) hv'
    refine ⟨y, Eq.trans ?_ hy⟩
    rw [op_comp]
    exact (PresheafOfModules.map_comp_apply P.val v.op v'.op z).symm
  have gval : ∀ (V : SimplicialSpaceEtaleSite D)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (q : (p.geometric.L.obj (h V)).obj.obj (op W)) (m : N.val.obj (op V)),
      Good W (modulePullbackPointValue p N q m) := by
    intro V W q m
    obtain ⟨S, hS, hg⟩ := hloc V W q
    refine ⟨S, hS, fun W' v hv => ?_⟩
    obtain ⟨g, hg⟩ := hg v hv
    refine ⟨N.val.map g.op m, ?_⟩
    refine (modulePullbackPointValue_restrict p N v q m).symm.trans ?_
    refine Eq.trans ?_ (modulePullbackPointValue_map p N g (e W') m).symm
    refine congrArg (fun r : (p.geometric.L.obj (h V)).obj.obj (op W') =>
      modulePullbackPointValue p N r m) ?_
    have hm := sheafifiedRepresentable_unit_map (J := J) V (F.obj W') (F.obj W') g
      (𝟙 (F.obj W'))
    rw [Category.id_comp] at hm
    exact hg.trans hm.symm
  have gzero : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor,
      Good W 0 := by
    intro W
    refine ⟨⊤, K.top_mem _, fun W' v _ => ⟨0, ?_⟩⟩
    have h0 : modulePullbackPointValue p N (e W') 0 = 0 := by
      have h1 := badd W' 0 0
      rw [add_zero] at h1
      exact left_eq_add.1 h1
    exact (map_zero (P.val.map v.op).hom).trans h0.symm
  have gadd : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (z z' : P.val.obj (op W)), Good W z → Good W z' → Good W (z + z') := by
    rintro W z z' ⟨S, hS, hz⟩ ⟨S', hS', hz'⟩
    refine ⟨S ⊓ S', K.intersection_covering hS hS', fun W' v hv => ?_⟩
    obtain ⟨y, hy⟩ := hz v hv.1
    obtain ⟨y', hy'⟩ := hz' v hv.2
    exact ⟨y + y', (map_add (P.val.map v.op).hom z z').trans
      ((congrArg₂ (· + ·) hy hy').trans (badd W' y y').symm)⟩
  have gsmul : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (b : (ringCatSheaf Bn).obj.obj (op W)) (z : P.val.obj (op W)),
      Good W z → Good W (b • z) := by
    rintro W b z ⟨S, hS, hz⟩
    refine ⟨S, hS, fun W' v hv => ?_⟩
    obtain ⟨y, hy⟩ := hz v hv
    refine ⟨(show (ringCatSheaf B).obj.obj (op (F.obj W')) from
      ψ W' ((ringCatSheaf Bn).obj.map v.op b)) • y, ?_⟩
    refine (P.val.map_smul v.op b z).trans ?_
    exact (congrArg (fun w => (ringCatSheaf Bn).obj.map v.op b • w) hy).trans (bsmul W' _ y)
  have gall : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (z : P.val.obj (op W)), Good W z := by
    intro W z
    let Vals : ∀ X : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)ᵒᵖ,
        Set (P.val.obj X) := fun X =>
      {w | ∃ (V : SimplicialSpaceEtaleSite D)
        (q : (p.geometric.L.obj (h V)).obj.obj (op X.unop)) (m : N.val.obj (op V)),
        w = evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf Bn) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj P) p.geometric q
            ((modulePullbackUnitOnTypes p N).hom.app (op V) m)}
    have hz : z ∈ (Stacks.SheafOfModules.localSpan P Vals).obj (op W) :=
      modulePullback_mem_localSpan_unit p N (op W) z
    have step : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
        (y : P.val.obj (op V)),
        y ∈ (Stacks.SheafOfModules.spanSubmodule P Vals).obj (op V) → Good V y := by
      intro V y hy
      change y ∈ Submodule.span ((ringCatSheaf Bn).obj.obj (op V))
        {y : P.val.obj (op V) | ∃ (Z : (AlgebraicSpaceEtaleObject
          (ofAlgSpace (D.obj j)).toSchPseudofunctor)ᵒᵖ) (k : Z ⟶ op V) (t : P.val.obj Z),
          t ∈ Vals Z ∧ P.val.map k t = y} at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨Z, k, t, ⟨V0, q, m, rfl⟩, rfl⟩ := hy
        refine gres Z.unop V k.unop _ ?_
        have hgv := gval V0 Z.unop q m
        exact Eq.subst (motive := fun z => Good Z.unop z)
          (modulePullbackPointValue_eq p N q m) hgv
      | zero => exact gzero V
      | add x y _ _ hx hy => exact gadd V x y hx hy
      | smul c x _ hx => exact gsmul V c x hx
    have hcov := (Stacks.SheafOfModules.mem_localSpan_iff z).1 hz
    have h' := fun ⦃V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor⦄
        (f : V ⟶ W) (hf : Stacks.SheafOfModules.spanSieve P Vals z f) =>
      step V (P.val.map f.op z) hf
    choose T' hT' h'' using h'
    refine ⟨Sieve.bind (Stacks.SheafOfModules.spanSieve P Vals z).arrows (fun V f hf => T' f hf),
      K.bind_covering hcov (fun V f hf => hT' f hf), ?_⟩
    rintro V' k ⟨V, k', f, hf, hk, rfl⟩
    obtain ⟨y, hy⟩ := h'' f hf k' hk
    refine ⟨y, Eq.trans ?_ hy⟩
    rw [op_comp]
    exact PresheafOfModules.map_comp_apply P.val f.op k'.op z
  have hbij : ∀ W : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)ᵒᵖ,
      Function.Bijective (a.val.app W).hom := by
    rintro ⟨W⟩
    refine ⟨fun z z' hzz => ?_, fun y => ⟨_, hval W y⟩⟩
    obtain ⟨S, hS, hz⟩ := gall W z
    obtain ⟨S', hS', hz'⟩ := gall W z'
    refine hsep P W (S ⊓ S') (K.intersection_covering hS hS') z z' (fun W' v hv => ?_)
    obtain ⟨y, hy⟩ := hz v hv.1
    obtain ⟨y', hy'⟩ := hz' v hv.2
    have h1 : ∀ (x : P.val.obj (op W)) (w : N.val.obj (op (F.obj W'))),
        P.val.map v.op x = modulePullbackPointValue p N (e W') w →
        (show N.val.obj (op (F.obj W')) from T.val.map v.op ((a.val.app (op W)).hom x)) = w := by
      intro x w hx
      refine (PresheafOfModules.naturality_apply a.val v.op x).symm.trans ?_
      rw [hx]
      exact hval W' w
    have hyy : y = y' := (h1 z y hy).symm.trans
      ((congrArg (fun r => T.val.map v.op r) hzz).trans (h1 z' y' hy'))
    rw [hy, hy', hyy]
  let i : P.val ≅ T.val :=
    PresheafOfModules.isoMk (fun W => (LinearEquiv.ofBijective (a.val.app W).hom
      (hbij W)).toModuleIso) (fun _ _ f => a.val.naturality f)
  let θ0 : P ≅ T := (SheafOfModules.fullyFaithfulForget _).preimageIso i
  refine ⟨θ0 ≪≫ ((eqToIso (degreeModuleRestriction_eq D j)).app N).symm, fun W y => ?_⟩
  change (((eqToIso (degreeModuleRestriction_eq D j)).app N).inv.val.app (op W)).hom
    ((a.val.app (op W)).hom (modulePullbackPointValue p N (e W) y)) = _
  rw [hval]

end HodgeAtoms.Stack
