module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_glue_strong_trans
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.pullback_square
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public section
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
variable {B : Scheme.{0}} {N C : StackInGroupoids.{0}}

/-- A scheme with maps to the source and to the base atlas factors through
a scheme étale cover of their fibre product. -/
def MixedEtaleChart (f : StackInGroupoids.Hom N (schemeStack B))
    (V : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {U : Scheme.{0}} (x : StackInGroupoids.Hom (schemeStack U) N) (k : U ⟶ V.U) : Prop :=
  ∃ (W : Scheme.{0}) (r : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack f V.map))
    (l : U ⟶ W),
    IsRepresentableWith (HoldsViaSome @Etale) r ∧
    IsRepresentableWith (HoldsViaSome @Surjective) r ∧
    Nonempty ((SM l ≫ r) ≫ TauCeti.Stack.twoFiberProduct.fst f V.map ≅ x) ∧
    Nonempty ((SM l ≫ r) ≫ TauCeti.Stack.twoFiberProduct.snd f V.map ≅ SM k)

/-- A source chart included in an absolute presentation over a specified atlas. -/
def MixedChartInclusion {f : StackInGroupoids.Hom N (schemeStack B)}
    (P : RelativeDmCotangentPresentation f)
    (V : SmoothAtlas (schemeStack B).toSchPseudofunctor) (h : P.base = V)
    {U : Scheme.{0}} (x : StackInGroupoids.Hom (schemeStack U) N) (k : U ⟶ V.U) : Prop :=
  ∃ l : U ⟶ P.source.U, Nonempty (SM l ≫ P.source.map ≅ x) ∧
    l ≫ P.chartMap ≫ eqToHom (congrArg SmoothAtlas.U h) = k

/-- Transport a relative étale chart across an equivalence of its base with a scheme. -/
theorem mixedEquivalenceChart (_hC : IsAlgebraicStack C)
    (f : StackInGroupoids.Hom N (schemeStack B)) (g : StackInGroupoids.Hom N C)
    (e : StackInGroupoids.Hom C (schemeStack B))
    (heq : ∀ V, (e.app V).toFunctor.IsEquivalence) (hf : f = g.vcomp e)
    (A : RelativeDmCotangentPresentation g) :
    ∃ (V : SmoothAtlas (schemeStack B).toSchPseudofunctor) (k : A.base.U ⟶ V.U)
      (c : SM k ≫ V.map ≅ A.base.map ≫ e),
      IsSmoothAtlasLift e V A.base k c ∧ MixedEtaleChart f V A.source.map (A.chartMap ≫ k) := by
  let V : SmoothAtlas (schemeStack B).toSchPseudofunctor :=
    ⟨A.base.U, A.base.map.vcomp e,
      (isRepresentableWith_vcomp_equivalence_hom_iff _ e.equivalenceOfIsEquivalence
        A.base.map).mp A.base.isSmooth,
      (isRepresentableWith_vcomp_equivalence_hom_iff _ e.equivalenceOfIsEquivalence
        A.base.map).mp A.base.isSurjective⟩
  let i : StackInGroupoids.Hom (schemeStack V.U) (schemeStack V.U) :=
    𝟙 (schemeStack V.U).toSchPseudofunctor
  have hi : i.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff i).2 fun U =>
    inferInstanceAs ((𝟭 ((schemeStack V.U).toSchPseudofunctor.obj ⟨Opposite.op U⟩)).IsEquivalence)
  have hie : e.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2
    fun U => heq ⟨Opposite.op U⟩
  have sq : IsTwoCartesian (A := schemeStack V.U) (B := schemeStack V.U) (C := C)
      (D := schemeStack B) i A.base.map V.map e := by
    let c := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (A.base.map.vcomp e)
    refine isTwoCartesian_of_isFiberwiseEquiv hi hie c.hom.as fun U => ?_
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  obtain ⟨cell, hcell⟩ := (isTwoCartesian_swap sq).exists_lift_isEquivalence
  let L : StackInGroupoids.Hom (schemeStack V.U) (twoFibreProductStack e V.map) :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} e V.map A.base.map i cell
  let lp := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} e V.map A.base.map i cell
  have hid {D : Scheme.{0}} : (𝟙 (schemeStack D).toSchPseudofunctor) ≅ SM (𝟙 D) :=
    eqToIso Stack.schemeStackMap_id_eq.symm
  let ls := TauCeti.Stack.twoFiberProduct.liftCompSnd.{1,0} e V.map A.base.map i cell ≪≫
    hid (D := V.U)
  refine ⟨V, 𝟙 A.base.U, smoothAtlasLiftCell e V A.base _ L lp ls, ?_, ?_⟩
  · refine (isSmoothAtlasLift_iff _ _ _ _ _).mpr ⟨L, lp, ls, rfl, ?_, ?_⟩
    · exact isRepresentableWith_holdsViaSome_of_app_isEquivalence (schemeStack V.U).isGroupoid
        (twoFibreProductStack e V.map).isGroupoid L hcell @Smooth (fun _ => inferInstance)
    · exact isRepresentableWith_holdsViaSome_of_app_isEquivalence (schemeStack V.U).isGroupoid
        (twoFibreProductStack e V.map).isGroupoid L hcell @Surjective (fun _ => inferInstance)
  · rw [Category.comp_id]
    let p := TauCeti.Stack.twoFiberProduct.fst.{1,0} g A.base.map
    let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} g A.base.map
    have outer : IsTwoCartesian (A := twoFibreProductStack g A.base.map)
        (B := schemeStack V.U) (C := N) (D := schemeStack B) s p V.map f :=
      isTwoCartesian_paste_left sq (isTwoCartesian_snd_fst g A.base.map)
        (hom_schemeStack_eq_of_iso (X := twoFibreProductStack g A.base.map) (S := A.base.U)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) s).symm) hf
    obtain ⟨θ, hθ⟩ := (isTwoCartesian_swap outer).exists_lift_isEquivalence
    let η := TauCeti.Stack.twoFiberProduct.lift.{1,0} f V.map p s θ
    have : ∀ T, (η.app T).toFunctor.IsEquivalence := fun T => hθ T.as
    obtain ⟨r, ex, es, _, hr, hs⟩ := A.etaleCover
    let w := r ≫ η
    let ew : SM (𝟙 A.source.U) ≫ w ≅ w :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hid.symm w ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) w
    refine ⟨A.source.U, w, 𝟙 _, (isRepresentableWith_vcomp_equivalence_hom_iff _
      η.equivalenceOfIsEquivalence r).mp hr, (isRepresentableWith_vcomp_equivalence_hom_iff _
      η.equivalenceOfIsEquivalence r).mp hs, ⟨?_⟩, ⟨?_⟩⟩
    · let p' := TauCeti.Stack.twoFiberProduct.fst.{1,0} f V.map
      exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ew p' ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) r η p' ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} f V.map p s θ) ≪≫ ex
    · let s' := TauCeti.Stack.twoFiberProduct.snd.{1,0} f V.map
      exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ew s' ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) r η s' ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{1,0} f V.map p s θ) ≪≫ es

/-- A smooth atlas can be lifted over a scheme without assuming the stack representable. -/
theorem mixedSmoothAtlasLift (hC : IsAlgebraicStack C)
    (b : StackInGroupoids.Hom C (schemeStack B))
    (V : SmoothAtlas (schemeStack B).toSchPseudofunctor) :
    ∃ (a : SmoothAtlas C.toSchPseudofunctor) (k : a.U ⟶ V.U)
      (c : SM k ≫ V.map ≅ a.map ≫ b), IsSmoothAtlasLift b V a k c := by
  let p : StackInGroupoids.Hom (twoFibreProductStack b V.map) C :=
    TauCeti.Stack.twoFiberProduct.fst.{1,0} b V.map
  have hp : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    twoFiberProductFst_isRepresentableWith_gen b V.map C.isGroupoid
      (schemeStack V.U).isGroupoid V.isSmooth
  have hs : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    twoFiberProductFst_isRepresentableWith_gen b V.map C.isGroupoid
      (schemeStack V.U).isGroupoid V.isSurjective
  have hX := isAlgebraicStack_of_representable (X := twoFibreProductStack b V.map) p
    ⟨hp.1, hp.2.1, fun _ _ => ⟨(hp.2.2 _ _).choose, trivial⟩⟩ hC
  obtain ⟨r⟩ := hX.nonempty_smoothAtlas
  let a : SmoothAtlas C.toSchPseudofunctor :=
    ⟨r.U, r.map.vcomp p, compositionRepresentableSmooth r.map p r.isSmooth hp,
      compositionSurjectiveRepresentable r.map p r.isSurjective hs⟩
  obtain ⟨k, ⟨ek⟩⟩ := exists_schemeStackMap_iso (U := r.U) (S := V.U)
    (r.map ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} b V.map)
  refine ⟨a,k,smoothAtlasLiftCell b V a k r.map (Iso.refl _) ek, ?_⟩
  exact (isSmoothAtlasLift_iff _ _ _ _ _).mpr
    ⟨r.map, Iso.refl _, ek, rfl, r.isSmooth, r.isSurjective⟩

/-- Pull the specified global étale atlas back over the base scheme chart.
The given factorization on the source supplies a map into this pullback. -/
theorem mixedSchemeAtlas
    (f : StackInGroupoids.Hom N (schemeStack B)) (g : StackInGroupoids.Hom N C)
    (b : StackInGroupoids.Hom C (schemeStack B)) (hf : f = g.vcomp b)
    (G : RelativeDmCotangentPresentation g)
    (V : SmoothAtlas (schemeStack B).toSchPseudofunctor) (k : G.base.U ⟶ V.U)
    (c : SM k ≫ V.map ≅ G.base.map ≫ b)
    {U : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack U) N)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (l : G.source.U ⟶ U) (el : SM l ≫ v ≅ G.source.map) :
    MixedEtaleChart f V G.source.map (G.chartMap ≫ k) := by
  obtain ⟨a, ⟨ea⟩⟩ := exists_schemeStackMap_iso (U := U) (S := B) (v ≫ f)
  obtain ⟨d, ⟨ed⟩⟩ := exists_schemeStackMap_iso (U := V.U) (S := B) V.map
  have ha : v.vcomp f = schemeStackMap a := hom_schemeStack_eq_of_iso ea
  have hd : V.map = schemeStackMap d := hom_schemeStack_eq_of_iso ed
  let W := pullback d a
  let t : W ⟶ V.U := pullback.fst d a
  let z : W ⟶ U := pullback.snd d a
  have outer : IsTwoCartesian (A := schemeStack W) (B := schemeStack V.U)
      (C := schemeStack U) (D := schemeStack B) (schemeStackMap t) (schemeStackMap z)
      V.map (v.vcomp f) := by
    rw [ha, hd]
    obtain ⟨sq⟩ := nonempty_twoCartesianSquareAt_schemeStackMap (IsPullback.of_hasPullback d a)
    exact ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
  have hcone : ((schemeStackMap z).vcomp v).vcomp f = (schemeStackMap t).vcomp V.map := by
    rw [strongTrans_vcomp_assoc, ha, hd, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap (pullback.condition (f := d) (g := a)).symm
  let θ : (SM z ≫ v) ≫ f ≅ SM t ≫ V.map := eqToIso hcone
  let r : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack f V.map) :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} f V.map (SM z ≫ v) (SM t) θ
  let p := TauCeti.Stack.twoFiberProduct.fst.{1,0} f V.map
  let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} f V.map
  let ep : r ≫ p ≅ SM z ≫ v :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} f V.map _ _ θ
  let es : r ≫ s ≅ SM t :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1,0} f V.map _ _ θ
  have cart : IsTwoCartesian (A := schemeStack W) (B := twoFibreProductStack f V.map)
      (C := schemeStack U) (D := N) r (schemeStackMap z) p v :=
    isTwoCartesian_paste_cancel_scheme B (hom_schemeStack_eq_of_iso es.symm) rfl
      (isTwoCartesian_snd_fst f V.map) outer ep
  have hc : (schemeStackMap k).vcomp V.map = G.base.map.vcomp b :=
    hom_schemeStack_eq_of_iso c
  have hg : ((schemeStackMap G.chartMap).vcomp G.base.map).vcomp b =
      (G.source.map.vcomp g).vcomp b :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) G.chartComm b)
  have hl : ((schemeStackMap l).vcomp v).vcomp f = G.source.map.vcomp f :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) el f)
  have comm : (G.chartMap ≫ k) ≫ d = l ≫ a := by
    have heq : schemeStackMap ((G.chartMap ≫ k) ≫ d) = schemeStackMap (l ≫ a) := by
      rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq, schemeStackMap_comp_eq,
        ← hd, ← ha, strongTrans_vcomp_assoc, hc, ← strongTrans_vcomp_assoc, hg,
        ← strongTrans_vcomp_assoc, hl, strongTrans_vcomp_assoc, hf]
    have eu : SM ((G.chartMap ≫ k) ≫ d) ≅ SM (l ≫ a) := eqToIso heq
    have h := eu.hom.as.app ⟨Opposite.op G.source.U⟩ |>.toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 G.source.U)))
    have hh : 𝟙 G.source.U ≫ (G.chartMap ≫ k) ≫ d = 𝟙 G.source.U ≫ l ≫ a :=
      Discrete.eq_of_hom h
    simpa using hh
  let j : G.source.U ⟶ W := pullback.lift _ _ comm
  refine ⟨W, r, j, isRepresentableWith_fst_of_isTwoCartesian cart hv,
    isRepresentableWith_fst_of_isTwoCartesian cart hs, ⟨?_⟩, ⟨?_⟩⟩
  · exact Bicategory.associator (B := SchPseudofunctor.{0}) (SM j) r p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ ep ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (SM j) (SM z) v).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (schemeStackMapCompIso j z l (pullback.lift_snd _ _ _)) v ≪≫ el
  · exact Bicategory.associator (B := SchPseudofunctor.{0}) (SM j) r s ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ es ≪≫
      schemeStackMapCompIso j t _ (pullback.lift_fst _ _ _)

/-- Combine two étale covers of the same base change by taking their disjoint union. -/
theorem mixedJointAtlas
    (f : StackInGroupoids.Hom N (schemeStack B))
    (V : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {U W : Scheme.{0}} (x : StackInGroupoids.Hom (schemeStack U) N) (k : U ⟶ V.U)
    (y : StackInGroupoids.Hom (schemeStack W) N) (m : W ⟶ V.U)
    (hx : MixedEtaleChart f V x k) (hy : MixedEtaleChart f V y m) :
    ∃ (P : RelativeDmCotangentPresentation f) (h : P.base = V),
      MixedChartInclusion P V h x k ∧ MixedChartInclusion P V h y m := by
  classical
  obtain ⟨D, d, l, hd, hs, ⟨dx⟩, ⟨dk⟩⟩ := hx
  obtain ⟨E, e, t, he, _, ⟨ey⟩, ⟨em⟩⟩ := hy
  let Z := twoFibreProductStack f V.map
  let A : Bool → Scheme.{0} := fun b => if b then E else D
  let q : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) Z :=
    fun i => by cases i; exact d; exact e
  have hq : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i) := by
    intro i
    cases i
    · exact hd
    · exact he
  obtain ⟨r, hr⟩ := coproduct_glueStrongTrans_of_summands Z A q
  have hEt := coproduct_etaleRep_of_summands Z A q r hr hq
  have hSur : IsRepresentableWith (HoldsViaSome @Surjective) r := by
    apply coproduct_surjRep_of_summands Z A q r hr
    · intro i
      refine ⟨(hq i).1, (hq i).2.1, fun T a => ?_⟩
      obtain ⟨R, π, _⟩ := (hq i).2.2 T a
      exact ⟨R, π, trivial⟩
    · intro K hK hK' z
      exact ⟨false, exists_point_lift_of_smooth_surjective d (repEtale_to_repSmooth d hd) hs K z⟩
  let p := TauCeti.Stack.twoFiberProduct.fst.{1,0} f V.map
  let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} f V.map
  let a : SmoothAtlas N.toSchPseudofunctor :=
    ⟨∐ A, r.vcomp p, compositionRepresentableSmooth r p (repEtale_to_repSmooth r hEt)
      (twoFiberProductFst_isRepresentableWith_gen f V.map N.isGroupoid
        (schemeStack V.U).isGroupoid V.isSmooth),
      compositionSurjectiveRepresentable r p hSur
        (twoFiberProductFst_isRepresentableWith_gen f V.map N.isGroupoid
          (schemeStack V.U).isGroupoid V.isSurjective)⟩
  obtain ⟨b, ⟨eb⟩⟩ := exists_schemeStackMap_iso (U := ∐ A) (S := V.U) (r ≫ s)
  let P : RelativeDmCotangentPresentation f :=
    ⟨V, a, b, smoothAtlasLiftCell f V a b r (Iso.refl _) eb,
      r, Iso.refl _, eb, Iso.ext ((subsingleton_strongTrans_hom_schemeStack _ _).elim _ _),
      hEt, hSur⟩
  have inc (i : Bool) {T : Scheme.{0}} (w : StackInGroupoids.Hom (schemeStack T) N)
      (u : T ⟶ V.U) (j : T ⟶ A i) (h₁ : (SM j ≫ q i) ≫ p ≅ w)
      (h₂ : (SM j ≫ q i) ≫ s ≅ SM u) : MixedChartInclusion P V rfl w u := by
    let z := j ≫ Limits.Sigma.ι A i
    have ez : SM z ≫ r ≅ SM j ≫ q i :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (schemeStackMapCompIso j _ z rfl).symm r ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (hr i).some
    refine ⟨z, ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) (SM z) r p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ez p ≪≫ h₁⟩, ?_⟩
    have eu : SM (z ≫ b) ≅ SM u :=
      (schemeStackMapCompIso z b _ rfl).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (SM z) eb.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (SM z) r s).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ez s ≪≫ h₂
    have h := eu.hom.as.app ⟨Opposite.op T⟩ |>.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T)))
    have hh : 𝟙 T ≫ (z ≫ b) = 𝟙 T ≫ u := Discrete.eq_of_hom h
    change z ≫ b ≫ 𝟙 V.U = u
    simpa using hh
  exact ⟨P, rfl, inc false x k l dx dk, inc true y m t ey em⟩

end HodgeAtoms
