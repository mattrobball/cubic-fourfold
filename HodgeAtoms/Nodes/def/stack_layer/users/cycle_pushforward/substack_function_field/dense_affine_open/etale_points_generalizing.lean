module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.Topology.Basic
import Mathlib.Topology.Inseparable
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_affine_chart_point_fiber_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_pullback_point_of_same_image
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.points_saturated_closed_image_closed
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representable étale morphism of algebraic spaces induces a generalizing map on points. -/
@[blueprint "etale_points_generalizing"]
theorem etale_points_generalizing (M : AlgSpace.{u}) (hDecent : decentAlgebraicSpace M)
    (W : Scheme.{u}) (a : yoneda.obj W ⟶ M.obj) (ha : MorphismProperty.presheaf @Etale a) :
    GeneralizingMap (fun y : W => Points.map a (schemePoint W y)) := by
  intro x b hb
  change b ⤳ Points.map a (schemePoint W x) at hb
  -- Localise around x to an affine open U.
  classical
  let 𝒰 := W.affineOpenCover
  let i := 𝒰.openCover.idx x
  let U := 𝒰.openCover.X i
  let j := 𝒰.openCover.f i
  have hU_aff : IsAffine U := Scheme.isAffine_affineOpenCover W 𝒰 i
  have hj_open : IsOpenImmersion j := inferInstance
  obtain ⟨xU, hxU⟩ := 𝒰.openCover.covers x
  have hj_presheaf : MorphismProperty.presheaf @Etale (yoneda.map j) := by
    apply MorphismProperty.relative.of_exists
    intro T g
    obtain ⟨k, rfl⟩ := yoneda.map_surjective g
    refine ⟨Limits.pullback j k, yoneda.map (Limits.pullback.fst j k),
      Limits.pullback.snd j k, ?_, ?_⟩
    · exact (IsPullback.of_hasPullback j k).map yoneda
    · exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback j k) (by infer_instance)
  let aU := yoneda.map j ≫ a
  letI : MorphismProperty.IsMultiplicative (MorphismProperty.presheaf @Etale) :=
    MorphismProperty.relative_isMultiplicative (P := @Etale) (F := yoneda)
  have haU : MorphismProperty.presheaf @Etale aU :=
    MorphismProperty.comp_mem _ _ _ hj_presheaf ha
  have hEtale_le : @Etale ≤ (fun {_ _} _ => True) := by
    intro X Y f hf
    trivial
  have haURep : MorphismProperty.presheaf (fun {_ _} _ => True) aU :=
    MorphismProperty.relative_monotone hEtale_le aU haU
  letI : CompactSpace U := by infer_instance
  set f : U → Points M.obj := fun y => Points.map aU (schemePoint U y)
  have hschemePoint_map {V T : Scheme.{u}} (f_ : V ⟶ T) (v : V) :
      Points.map (yoneda.map f_) (schemePoint V v) = schemePoint T (f_ v) := by
    simp only [schemePoint_eq, Points.map_mk]
    refine Points.sound ⟨Spec (V.residueField v),
      ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f_.residueFieldMap v), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f_ v).symm
  have hfxU : f xU = Points.map a (schemePoint W x) := by
    change Points.map (yoneda.map j ≫ a) (schemePoint U xU) = _
    rw [pointsMap_comp, hschemePoint_map, hxU]
  have hbxU : b ⤳ f xU := hfxU.symm ▸ hb
  have hcontU : Continuous f := by
    rw [continuous_iff_coinduced_le]
    exact le_iSup_of_le U (le_iSup_of_le aU le_rfl)
  have hopenU : IsOpenMap f := etale_points_isOpenMap aU haU
  -- The image is open, so it contains every generalization of its points: b is hit, and the
  -- fiber over b is nonempty and (by decent-ness) finite.
  have hbmem : b ∈ Set.range f := by
    have himage_open : IsOpen (Set.range f) := by
      rw [← Set.image_univ]
      exact hopenU Set.univ isOpen_univ
    by_contra hnb
    have hclosed : IsClosed (Set.range f)ᶜ := himage_open.isClosed_compl
    have hcl : closure ({b} : Set (Points M.obj)) ⊆ (Set.range f)ᶜ :=
      hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hnb)
    exact hcl (specializes_iff_mem_closure.mp hbxU) ⟨xU, rfl⟩
  obtain ⟨u₀, hu₀⟩ := hbmem
  have hfin : {v : U | f v = b}.Finite := by
    simpa using decent_etale_affine_chart_point_fiber_finite M hDecent U aU haU U hU_aff
      (𝟙 U) (by infer_instance) b
  -- The fiber product R of the map along itself, with étale projections.
  let R := haU.rep.pullback aU
  let s : R ⟶ U := haU.rep.fst' aU
  let t : R ⟶ U := haU.rep.snd aU
  have hpb : IsPullback (yoneda.map s) (yoneda.map t) aU aU := haU.rep.isPullback' aU
  have hs : Etale s := MorphismProperty.relative.property haU aU (yoneda.map t) s hpb.flip
  have ht : Etale t := MorphismProperty.relative.property haU aU (yoneda.map s) t hpb
  haveI : Etale s := hs
  haveI : Etale t := ht
  set FR : Set R := {r : R | Points.map (yoneda.map s ≫ aU) (schemePoint R r) = b}
  set T : Set U := closure {v : U | f v = b}
  set TR : Set R := closure FR
  have hFs : ∀ r ∈ FR, f (s r) = b := by
    intro r hr
    have h1 : f (s r) = Points.map (yoneda.map s ≫ aU) (schemePoint R r) := by
      change Points.map aU (schemePoint U (s r)) = _
      rw [← hschemePoint_map s r, ← pointsMap_comp]
    rw [h1]
    exact hr
  have hFt : ∀ r ∈ FR, f (t r) = b := by
    intro r hr
    have h1 : f (t r) = Points.map (yoneda.map t ≫ aU) (schemePoint R r) := by
      change Points.map aU (schemePoint U (t r)) = _
      rw [← hschemePoint_map t r, ← pointsMap_comp]
    have h2 : Points.map (yoneda.map t ≫ aU) (schemePoint R r) =
        Points.map (yoneda.map s ≫ aU) (schemePoint R r) := by
      rw [hpb.w]
    rw [h1, h2]
    exact hr
  have hFR_of_t : ∀ r', f (t r') = b → r' ∈ FR := by
    intro r' hr'
    have h1 : Points.map (yoneda.map s ≫ aU) (schemePoint R r') = b := by
      have h2 : Points.map (yoneda.map s ≫ aU) (schemePoint R r') =
          Points.map (yoneda.map t ≫ aU) (schemePoint R r') := by
        rw [hpb.w]
      rw [h2]
      have h3 : Points.map (yoneda.map t ≫ aU) (schemePoint R r') =
          f (t r') := by
        change Points.map (yoneda.map t ≫ aU) (schemePoint R r') =
          Points.map aU (schemePoint U (t r'))
        rw [← hschemePoint_map t r', ← pointsMap_comp]
      rw [h3]
      exact hr'
    exact h1
  have hFR_of_s : ∀ r', f (s r') = b → r' ∈ FR := by
    intro r' hr'
    have h1 : Points.map (yoneda.map s ≫ aU) (schemePoint R r') = b := by
      have h3 : Points.map (yoneda.map s ≫ aU) (schemePoint R r') =
          f (s r') := by
        change Points.map (yoneda.map s ≫ aU) (schemePoint R r') =
          Points.map aU (schemePoint U (s r'))
        rw [← hschemePoint_map s r', ← pointsMap_comp]
      rw [h3]
      exact hr'
    exact h1
  -- Points of T are specializations of fiber points (the fiber is finite).
  have haux : ∀ {s : Set U}, s.Finite → s ⊆ {v : U | f v = b} →
      ∀ {w : U}, w ∈ closure s → ∃ v : U, f v = b ∧ v ⤳ w := by
    intro s hfin_s
    induction s, hfin_s using Set.Finite.induction_on with
    | empty =>
      intro _ w hw
      simp at hw
    | insert _ _ ih =>
      intro hs w hw
      rw [Set.insert_eq, closure_union] at hw
      rcases hw with hw | hw
      · have ha : f _ = b := hs (Set.mem_insert _ _)
        exact ⟨_, ha, specializes_iff_mem_closure.mpr hw⟩
      · obtain ⟨v, hv, hvw⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hs) hw
        exact ⟨v, hv, hvw⟩
  have hmemT : ∀ {w : U}, w ∈ T → ∃ v : U, f v = b ∧ v ⤳ w := by
    intro w hw
    have hw' : w ∈ closure ({v : U | f v = b} : Set U) := hw
    exact haux hfin (fun v hv => hv) hw'
  -- Generality lifts along s and t, so T equals the images of TR.
  have hTs : T ⊆ s '' TR := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hmemT hw
    obtain ⟨r, hrs, hrt⟩ := etalePullbackPoint_of_sameImage aU haURep (u := w) (v := w) rfl
    obtain ⟨r', hr'r, hr't⟩ := Flat.generalizingMap s (hrs.symm ▸ hvw)
    have hr'_mem : r' ∈ TR := by
      apply subset_closure
      apply hFR_of_s
      rw [hr't]
      exact hv
    have hr_mem : r ∈ TR := by
      have hcr : r ∈ closure ({r'} : Set R) :=
        specializes_iff_mem_closure.mp hr'r
      exact isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hr'_mem) hcr
    exact ⟨r, hr_mem, hrs⟩
  have hT's : s '' TR ⊆ T := by
    have hss : s '' FR ⊆ {v : U | f v = b} := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := hw
      exact Set.mem_ofPred_eq.mpr (hFs r hr)
    calc s '' TR ⊆ closure (s '' FR) := image_closure_subset_closure_image s.continuous
      _ ⊆ closure {v : U | f v = b} := closure_mono hss
  have hTt : T ⊆ t '' TR := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hmemT hw
    obtain ⟨r, hrs, hrt⟩ := etalePullbackPoint_of_sameImage aU haURep (u := w) (v := w) rfl
    obtain ⟨r', hr'r, hr't⟩ := Flat.generalizingMap t (hrt.symm ▸ hvw)
    have hr'_mem : r' ∈ TR := by
      apply subset_closure
      apply hFR_of_t
      rw [hr't]
      exact hv
    have hr_mem : r ∈ TR := by
      have hcr : r ∈ closure ({r'} : Set R) :=
        specializes_iff_mem_closure.mp hr'r
      exact isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hr'_mem) hcr
    exact ⟨r, hr_mem, hrt⟩
  have hT't : t '' TR ⊆ T := by
    have hss : t '' FR ⊆ {v : U | f v = b} := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := hw
      exact Set.mem_ofPred_eq.mpr (hFt r hr)
    calc t '' TR ⊆ closure (t '' FR) := image_closure_subset_closure_image t.continuous
      _ ⊆ closure {v : U | f v = b} := closure_mono hss
  -- Hence T is saturated under the fibers.
  have hsat : ∀ v w : U, f v = f w → (v ∈ T ↔ w ∈ T) := by
    intro v w hvw
    constructor
    · intro hv
      obtain ⟨u', hu', hu'v⟩ := hmemT hv
      obtain ⟨r, hrs, hrt⟩ := etalePullbackPoint_of_sameImage aU haURep hvw.symm
      obtain ⟨r', hr'r, hr't⟩ := Flat.generalizingMap t (hrt.symm ▸ hu'v)
      have hr_mem : r ∈ TR := by
        have hr'_mem : r' ∈ TR := by
          apply subset_closure
          apply hFR_of_t
          rw [hr't]
          exact hu'
        have hcr : r ∈ closure ({r'} : Set R) :=
          specializes_iff_mem_closure.mp hr'r
        exact isClosed_closure.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hr'_mem) hcr
      have hw : w = s r := hrs.symm
      rw [hw]
      exact hT's ⟨r, hr_mem, rfl⟩
    · intro hw
      obtain ⟨u', hu', hu'w⟩ := hmemT hw
      obtain ⟨r, hrs, hrt⟩ := etalePullbackPoint_of_sameImage aU haURep hvw
      obtain ⟨r', hr'r, hr't⟩ := Flat.generalizingMap t (hrt.symm ▸ hu'w)
      have hr_mem : r ∈ TR := by
        have hr'_mem : r' ∈ TR := by
          apply subset_closure
          apply hFR_of_t
          rw [hr't]
          exact hu'
        have hcr : r ∈ closure ({r'} : Set R) :=
          specializes_iff_mem_closure.mp hr'r
        exact isClosed_closure.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hr'_mem) hcr
      have hv : v = s r := hrs.symm
      rw [hv]
      exact hT's ⟨r, hr_mem, rfl⟩
  -- The image of T is closed in the range of f. Since f is an open map, its
  -- range factorization is a quotient map.
  let fRange := Set.rangeFactorization f
  have hcontRange : Continuous fRange := hcontU.rangeFactorization
  have hopenRange : IsOpenMap fRange := by
    intro s hs
    have himage : fRange '' s = Subtype.val ⁻¹' (f '' s) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
    rw [himage]
    exact (hopenU s hs).preimage continuous_subtypeVal
  have hsurjRange : Function.Surjective fRange := by
    intro y
    rcases y.property with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hquotRange : Topology.IsQuotientMap fRange :=
    hopenRange.isQuotientMap hcontRange hsurjRange
  have himgclosed : IsClosed (fRange '' T) :=
    closed_image_of_saturated aU isClosed_closure hsat hquotRange
  have hu₀T : u₀ ∈ T := subset_closure (Set.mem_ofPred_eq.mpr hu₀)
  let bRange : Set.range f := ⟨b, ⟨u₀, hu₀⟩⟩
  have hfT : fRange '' T = closure ({bRange} : Set (Set.range f)) := by
    apply le_antisymm
    · intro y hy
      obtain ⟨w, hwT, rfl⟩ := hy
      obtain ⟨u', hu', huw⟩ := hmemT hwT
      have h2 := specializes_iff_mem_closure.mp (huw.map hcontRange)
      have hu'Range : fRange u' = bRange := Subtype.ext hu'
      rw [hu'Range] at h2
      exact h2
    · apply closure_minimal _ himgclosed
      exact Set.singleton_subset_iff.mpr ⟨u₀, hu₀T, Subtype.ext hu₀⟩
  have hbxRange : bRange ⤳ fRange xU :=
    (subtype_specializes_iff bRange (fRange xU)).mpr hbxU
  have hfxT : fRange xU ∈ fRange '' T :=
    hfT.symm ▸ specializes_iff_mem_closure.mp hbxRange
  obtain ⟨u₁, hu₁T, hu₁Range⟩ := hfxT
  have hu₁f : f u₁ = f xU := congrArg Subtype.val hu₁Range
  obtain ⟨u', hu', hu'1⟩ := hmemT hu₁T
  obtain ⟨r, hrs, hrt⟩ := etalePullbackPoint_of_sameImage aU haURep (u := xU) (v := u₁) hu₁f.symm
  obtain ⟨r', hr'r, hr't⟩ := Flat.generalizingMap t (hrt.symm ▸ hu'1)
  have hfr' : f (s r') = b := by
    calc f (s r') = Points.map (yoneda.map s ≫ aU) (schemePoint R r') := by
          change Points.map aU (schemePoint U (s r')) = _
          rw [← hschemePoint_map s r', ← pointsMap_comp]
      _ = Points.map (yoneda.map t ≫ aU) (schemePoint R r') := by rw [hpb.w]
      _ = f (t r') := by
          symm
          change Points.map aU (schemePoint U (t r')) = _
          rw [← hschemePoint_map t r', ← pointsMap_comp]
      _ = b := by rw [hr't]; exact hu'
  refine ⟨j (s r'), ?_, ?_⟩
  · have h1 := (hr'r.map s.continuous).map j.continuous
    rwa [hrs, hxU] at h1
  · calc Points.map a (schemePoint W (j (s r')))
        = Points.map a (Points.map (yoneda.map j) (schemePoint U (s r'))) := by
            rw [hschemePoint_map]
      _ = Points.map (yoneda.map j ≫ a) (schemePoint U (s r')) := by
            rw [← pointsMap_comp]
      _ = b := by
            change Points.map aU (schemePoint U (s r')) = b
            exact hfr'

end HodgeAtoms.Stack
