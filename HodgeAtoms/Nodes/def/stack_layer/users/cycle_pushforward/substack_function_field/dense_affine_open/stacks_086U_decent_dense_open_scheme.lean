module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Irreducible
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_affine_chart_point_fiber_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

theorem isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion
    {F : SchemePresheaf.{u}} {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    (ha : MorphismProperty.presheaf @AlgebraicGeometry.IsOpenImmersion a) :
    Topology.IsOpenEmbedding (fun x : U => Points.map a (schemePoint U x)) := by
  have hcont : Continuous (fun x : U => Points.map a (schemePoint U x)) :=
    continuous_iff_coinduced_le.mpr
      (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ F) =>
        TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance) U a)
  have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Nonempty T := by
    intro T ⟨L, hL, ⟨e⟩⟩
    let : Field L := hL.toField
    exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec (.of L))))⟩
  have ha_mono : Mono a :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone (fun _ _ f hf => by
        have : IsOpenImmersion f := hf
        exact inferInstance) _ ha)
  have hinj : Function.Injective (fun x : U => Points.map a (schemePoint U x)) := by
    intro x₁ x₂ hx
    obtain ⟨L, hL, i₁, i₂, hcomm⟩ := points_mk_eq_iff.1 (by simpa [schemePoint, Points.map_mk] using hx)
    have hEq : a.app (op L) (i₁ ≫ U.fromSpecResidueField x₁) =
        a.app (op L) (i₂ ≫ U.fromSpecResidueField x₂) := by
      have h1 := a.naturality_apply i₁.op (U.fromSpecResidueField x₁)
      have h2 := a.naturality_apply i₂.op (U.fromSpecResidueField x₂)
      change F.map i₁.op (a.app (op (Spec (U.residueField x₁))) (U.fromSpecResidueField x₁)) =
        F.map i₂.op (a.app (op (Spec (U.residueField x₂))) (U.fromSpecResidueField x₂)) at hcomm
      simpa [← h1, ← h2] using hcomm
    have hmor : i₁ ≫ U.fromSpecResidueField x₁ = i₂ ≫ U.fromSpecResidueField x₂ :=
      (CategoryTheory.mono_iff_injective (a.app (op L))).1 inferInstance hEq
    obtain ⟨l⟩ := hfield hL
    have hpt := congrArg (fun m : L ⟶ U => m l) hmor
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at hpt
    exact hpt
  have hopen : IsOpenMap (fun x : U => Points.map a (schemePoint U x)) := by
    intro V hV
    rw [show Points.instTopologicalSpace F = ⨆ (T : Scheme.{u}) (u : yoneda.obj T ⟶ F),
      TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y)) inferInstance from rfl]
    rw [isOpen_iSup_iff]
    intro T
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced]
    let P := ha.rep.pullback u
    let p₁ : P ⟶ U := ha.rep.fst' u
    let p₂ : P ⟶ T := ha.rep.snd u
    have : IsOpenImmersion p₂ := ha.property_snd u
    have hset : (fun y : T => Points.map u (schemePoint T y)) ⁻¹'
        ((fun x : U => Points.map a (schemePoint U x)) '' V) = p₂ '' (p₁ ⁻¹' V) := by
      ext y
      constructor
      · rintro ⟨x, hxV, hx⟩
        obtain ⟨L, hL, i₁, i₂, hcomm⟩ :=
          points_mk_eq_iff.1 (by simpa [schemePoint, Points.map_mk] using hx.symm)
        have hEq : yoneda.map (i₂ ≫ U.fromSpecResidueField x) ≫ a =
            yoneda.map (i₁ ≫ T.fromSpecResidueField y) ≫ u := by
          apply yonedaEquiv.injective
          have h1 := u.naturality_apply i₁.op (T.fromSpecResidueField y)
          have h2 := a.naturality_apply i₂.op (U.fromSpecResidueField x)
          change F.map i₁.op (u.app (op (Spec (T.residueField y))) (T.fromSpecResidueField y)) =
            F.map i₂.op (a.app (op (Spec (U.residueField x))) (U.fromSpecResidueField x)) at hcomm
          simpa [yonedaEquiv, ← h1, ← h2] using hcomm.symm
        let m : L ⟶ P := ha.rep.lift' (i₂ ≫ U.fromSpecResidueField x)
          (i₁ ≫ T.fromSpecResidueField y) hEq
        obtain ⟨l⟩ := hfield hL
        refine ⟨m l, ?_, ?_⟩
        · change p₁ (m l) ∈ V
          have h1 := congrArg (fun k : L ⟶ U => k l)
            (ha.rep.lift'_fst (i₂ ≫ U.fromSpecResidueField x)
              (i₁ ≫ T.fromSpecResidueField y) hEq)
          simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h1
          rwa [h1]
        · have h2 := congrArg (fun k : L ⟶ T => k l)
            (ha.rep.lift'_snd (i₂ ≫ U.fromSpecResidueField x)
              (i₁ ≫ T.fromSpecResidueField y) hEq)
          simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h2
          exact h2
      · rintro ⟨z, hzV, rfl⟩
        refine ⟨p₁ z, hzV, ?_⟩
        calc Points.map a (schemePoint U (p₁ z))
            = Points.map (yoneda.map p₁ ≫ a) (schemePoint P z) := by
              rw [pointsMap_comp, schemePoint_map]
          _ = Points.map (yoneda.map p₂ ≫ u) (schemePoint P z) := by
              rw [(ha.rep.isPullback' u).w]
          _ = Points.map u (schemePoint T (p₂ z)) := by
              rw [pointsMap_comp, schemePoint_map]
    rw [hset]
    exact p₂.isOpenEmbedding.isOpenMap _ (p₁.continuous.isOpen_preimage V hV)
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

private theorem decent_relation_fiber_finite_of_v₀
    {M : AlgSpace.{u}} (hDecent : decentAlgebraicSpace M)
    {V : Scheme.{u}} [IsAffine V] (φ : yoneda.obj V ⟶ M.obj)
    (hφ : MorphismProperty.presheaf @Etale φ) (v₀ : V) :
    (hφ.rep.snd φ ⁻¹' {v₀}).Finite := by
  classical
  let s : hφ.rep.pullback φ ⟶ V := hφ.rep.snd φ
  have hsEtale : Etale s := hφ.property_snd φ
  let K : Type u := V.residueField v₀
  let ι : Spec (.of K) ⟶ V := V.fromSpecResidueField v₀
  let α : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (ofAlgSpace M) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι ≫ φ)
  have hqc : dmFiniteTypeProperStacks.IsQuasiCompactStackHom α :=
    hDecent _ K α ⟨schemePoint _ (Classical.choice inferInstance), rfl⟩
  have hcpt : CompactSpace (Points (Limits.pullback (yoneda.map ι ≫ φ) φ)) :=
    (qcqs_algebraic_space_agreement
      (X := AlgSpace.ofScheme.obj (Spec (.of K))) (Y := M) α).1.mp hqc V inferInstance φ
  let P := Limits.pullback s ι
  have sq₁ : IsPullback (yoneda.map (Limits.pullback.fst s ι))
      (yoneda.map (Limits.pullback.snd s ι)) (yoneda.map s) (yoneda.map ι) :=
    (IsPullback.of_hasPullback s ι).map yoneda
  have sq₂ : IsPullback (yoneda.map (hφ.rep.fst' φ)) (yoneda.map s) φ φ :=
    hφ.rep.isPullback' φ
  have sq : IsPullback (yoneda.map (Limits.pullback.snd s ι))
      (yoneda.map (Limits.pullback.fst s ι) ≫ yoneda.map (hφ.rep.fst' φ))
      (yoneda.map ι ≫ φ) φ :=
    (sq₁.paste_horiz sq₂).flip
  have hPointsP : CompactSpace (Points (yoneda.obj P)) := by
    let : CompactSpace (Points (Limits.pullback (yoneda.map ι ≫ φ) φ)) := hcpt
    exact (pointsMap_isHomeomorph sq.isoPullback.symm.hom).homeomorph.compactSpace
  have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Subsingleton T ∧ Nonempty T := by
    intro T ⟨L, hL, ⟨e⟩⟩
    let : Field L := hL.toField
    have hSpec : Subsingleton (Spec (.of L)) := by
      change Subsingleton (PrimeSpectrum L)
      infer_instance
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv (Classical.choice inferInstance)⟩⟩
    have hab : e.hom a = e.hom b := hSpec.elim _ _
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b]
    exact congrArg e.inv hab
  have hP : CompactSpace P := by
    let pt : ∀ a : FieldPoint (yoneda.obj P), a.S := fun a =>
      Classical.choice (hfield a.isSpecOfField).2
    have hpt : ∀ (a : FieldPoint (yoneda.obj P)) (t : a.S), t = pt a := fun a t =>
      (hfield a.isSpecOfField).1.elim _ _
    let r : Points (yoneda.obj P) → P := Points.lift
      (fun a => (show a.S ⟶ P from a.x) (pt a)) (by
        rintro a b ⟨L, hL, i, j, h⟩
        obtain ⟨l⟩ := (hfield hL).2
        have h₀ : i ≫ a.x = j ≫ b.x := h
        have h' := congrArg (fun ν : L ⟶ P => ν l) h₀
        simp only [Scheme.Hom.comp_apply] at h'
        dsimp only
        rw [← hpt a (i l), ← hpt b (j l), h'])
    have hr : ∀ (W : Scheme.{u}) (v : W ⟶ P) (z : W),
        r (Points.map (yoneda.map v) (schemePoint W z)) = v z := by
      intro W v z
      simp only [r, schemePoint, Points.map_mk, Points.lift_mk]
      simp
    have hcont : Continuous r := by
      refine continuous_iSup_dom.2 fun W => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      obtain ⟨v, rfl⟩ := yoneda.map_surjective u
      have : (r ∘ fun y => Points.map (yoneda.map v) (schemePoint W y)) = v.base :=
        funext fun z => hr W v z
      rw [this]
      exact v.base.hom.continuous
    have hleft : ∀ y, r (schemePoint P y) = y := fun y => by
      have := hr P (𝟙 P) y
      rwa [yoneda.map_id, pointsMap_id] at this
    refine ⟨?_⟩
    have himg : r '' Set.univ = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨schemePoint P y, trivial, hleft y⟩
    rw [← himg]
    exact isCompact_univ.image hcont
  let p : P ⟶ Spec (.of K) := Limits.pullback.snd s ι
  have : Etale p := inferInstance
  have : LocallyQuasiFinite p := inferInstance
  have : QuasiCompact p := quasiCompact_of_compactSpace p
  have hKsub : Subsingleton (Spec (.of K)) :=
    (hfield (IsSpecOfField.ofSpec (.of K) (Field.toIsField K))).1
  have hPfinite : (Set.univ : Set P).Finite := by
    have hsingle : p ⁻¹' {Classical.choice inferInstance} = Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact hKsub.elim _ _
    rw [← hsingle]
    exact Scheme.Hom.finite_preimage_singleton p _
  have hsub : s ⁻¹' {v₀} ⊆ Set.range (Limits.pullback.fst s ι) := by
    intro r hr
    have hr' : s r = v₀ := hr
    -- Construct a point of `P = pullback s ι` above `r` via a compositum of `κ(r)` and `κ(v₀)`.
    let a₁ : Spec ((hφ.rep.pullback φ).residueField r) ⟶ Spec (.of K) :=
      Spec.map (eqToHom (congrArg V.residueField hr'.symm) ≫ s.residueFieldMap r)
    have hcomm : (hφ.rep.pullback φ).fromSpecResidueField r ≫ s = a₁ ≫ ι := by
      dsimp only [a₁, ι, K]
      rw [Spec.map_comp, Category.assoc]
      have h1 : ∀ {v₁ v₂ : V} (hv : v₁ = v₂),
          Spec.map (eqToHom (congrArg V.residueField hv)) ≫ V.fromSpecResidueField v₁ =
            V.fromSpecResidueField v₂ := by
        rintro v₁ _ rfl
        simp
      rw [h1 hr'.symm]
      exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s r).symm
    let lift_P : Spec ((hφ.rep.pullback φ).residueField r) ⟶ P :=
      Limits.pullback.lift ((hφ.rep.pullback φ).fromSpecResidueField r) a₁ hcomm
    refine ⟨lift_P (Classical.arbitrary _), ?_⟩
    have h1 := congrArg (fun m : Spec ((hφ.rep.pullback φ).residueField r) ⟶ hφ.rep.pullback φ =>
      m (Classical.arbitrary _)) (Limits.pullback.lift_fst _ _ hcomm)
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h1
    exact h1
  exact (hPfinite.image (Limits.pullback.fst s ι)).subset (by simpa [Set.image_univ] using hsub)

/-- Every decent algebraic space has a dense open subspace that is a scheme
(Stacks Project, Tag 086U). -/
@[blueprint "stacks_086U_decent_dense_open_scheme"]
theorem stacks086U_decent_dense_open_scheme {M : AlgSpace.{u}}
    (hDecent : decentAlgebraicSpace M) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ M.obj),
      MorphismProperty.presheaf @AlgebraicGeometry.IsOpenImmersion a ∧
      Topology.IsOpenEmbedding (fun x : U => Points.map a (schemePoint U x)) ∧
      Dense (Set.range (fun x : U => Points.map a (schemePoint U x))) := by
  classical
  obtain ⟨U₀, a₀, ha₀⟩ := M.property.exists_etaleAtlas
  have hfin_chart : ∀ (V : Scheme.{u}) [IsAffine V] (φ : yoneda.obj V ⟶ M.obj)
      (_hφ : MorphismProperty.presheaf @Etale φ) (K : Type u) [Field K]
      (x : M.obj.obj (op (Spec (.of K)))),
      {v : V | ∃ (Ω : Type u) (_ : Field Ω) (i : Spec (.of Ω) ⟶ Spec (V.residueField v))
        (j : Spec (.of Ω) ⟶ Spec (.of K)),
        M.obj.map (i ≫ V.fromSpecResidueField v).op (yonedaEquiv φ) = M.obj.map j.op x}.Finite := by
    intro V hV φ hφ K _ x
    let x_pt : Points M.obj :=
      Points.mk ⟨Spec (.of K), ⟨CommRingCat.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩
    have hfin := decent_etale_affine_chart_point_fiber_finite M hDecent V φ hφ V hV (𝟙 V)
      inferInstance x_pt
    refine hfin.subset ?_
    rintro v ⟨Ω, instΩ, i, j, hij⟩
    change Points.map (yoneda.map (𝟙 V) ≫ φ) (schemePoint V v) = x_pt
    rw [yoneda.map_id, Category.id_comp, schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (.of Ω), ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, i, j, ?_⟩
    have hnat := φ.naturality_apply (V.fromSpecResidueField v).op (𝟙 V)
    have h1 : φ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v) =
        M.obj.map (V.fromSpecResidueField v).op (yonedaEquiv φ) := by
      simpa [yonedaEquiv] using hnat
    rw [h1, ← M.obj.map_comp_apply, ← op_comp]
    exact hij
  have hfin_rel : ∀ (V : Scheme.{u}) [IsAffine V] (φ : yoneda.obj V ⟶ M.obj)
      (hφ : MorphismProperty.presheaf @Etale φ) (K : Type u) [Field K]
      (x : M.obj.obj (op (Spec (.of K)))),
      {r : hφ.rep.pullback φ | ∃ (Ω : Type u) (_ : Field Ω)
        (i : Spec (.of Ω) ⟶ Spec ((hφ.rep.pullback φ).residueField r))
        (j : Spec (.of Ω) ⟶ Spec (.of K)),
        M.obj.map (i ≫ (hφ.rep.pullback φ).fromSpecResidueField r ≫ hφ.rep.fst' φ).op
          (yonedaEquiv φ) = M.obj.map j.op x}.Finite := by
    intro V hV φ hφ K _ x
    let x_pt : Points M.obj :=
      Points.mk ⟨Spec (.of K), ⟨CommRingCat.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩
    let S_V : Set V := {v : V | Points.map (yoneda.map (𝟙 V) ≫ φ) (schemePoint V v) = x_pt}
    have hSV_fin : S_V.Finite :=
      decent_etale_affine_chart_point_fiber_finite M hDecent V φ hφ V hV (𝟙 V) inferInstance x_pt
    have hcover : {r : hφ.rep.pullback φ | ∃ (Ω : Type u) (_ : Field Ω)
        (i : Spec (.of Ω) ⟶ Spec ((hφ.rep.pullback φ).residueField r))
        (j : Spec (.of Ω) ⟶ Spec (.of K)),
        M.obj.map (i ≫ (hφ.rep.pullback φ).fromSpecResidueField r ≫ hφ.rep.fst' φ).op
          (yonedaEquiv φ) = M.obj.map j.op x} ⊆
        ⋃ v₀ ∈ S_V, hφ.rep.snd φ ⁻¹' {v₀} := by
      rintro r ⟨Ω, instΩ, i, j, hij⟩
      refine Set.mem_biUnion ?_ rfl
      change Points.map (yoneda.map (𝟙 V) ≫ φ) (schemePoint V (hφ.rep.snd φ r)) = x_pt
      rw [yoneda.map_id, Category.id_comp, ← schemePoint_map (hφ.rep.snd φ) r,
        ← pointsMap_comp, ← (hφ.rep.isPullback' φ).w, pointsMap_comp, schemePoint_map,
        schemePoint, Points.map_mk]
      refine Points.sound ⟨Spec (.of Ω), ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩,
        i ≫ Spec.map ((hφ.rep.fst' φ).residueFieldMap r), j, ?_⟩
      have hnat := φ.naturality_apply (V.fromSpecResidueField (hφ.rep.fst' φ r)).op (𝟙 V)
      have h1 : φ.app (op (Spec (V.residueField (hφ.rep.fst' φ r))))
          (V.fromSpecResidueField (hφ.rep.fst' φ r)) =
          M.obj.map (V.fromSpecResidueField (hφ.rep.fst' φ r)).op (yonedaEquiv φ) := by
        simpa [yonedaEquiv] using hnat
      rw [h1, ← M.obj.map_comp_apply, ← op_comp, Category.assoc,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      exact hij
    exact (hSV_fin.biUnion fun v₀ _ => decent_relation_fiber_finite_of_v₀ hDecent φ hφ v₀).subset
      hcover
  obtain ⟨U, a, ha_open, hdense_U₀⟩ :=
    exists_dense_open_scheme_of_etaleAtlas_finite_fibres M.obj M.property.isSheaf
      (Functor.relativelyRepresentable.diag_iff.2
        (representableDiagonal_iff.1 M.property.representableDiagonal))
      U₀ a₀ ha₀.etale ha₀.surjective hfin_chart hfin_rel
  refine ⟨U, a, ha_open, isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion a ha_open, ?_⟩
  rw [dense_iff_inter_open]
  intro E hE hEne
  have ha₀_cont : Continuous (fun v : U₀ => Points.map a₀ (schemePoint U₀ v)) :=
    continuous_iff_coinduced_le.mpr
      (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ M.obj) =>
        TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance)
        U₀ a₀)
  let O : U₀.Opens := ⟨(fun v : U₀ => Points.map a₀ (schemePoint U₀ v)) ⁻¹' E, hE.preimage ha₀_cont⟩
  obtain ⟨e, heE⟩ := hEne
  obtain ⟨v₀, hv₀⟩ := etale_atlas_points_surjective M a₀ ha₀ e
  have hv₀' : Points.map a₀ (schemePoint U₀ v₀) = e := hv₀
  have hOne : (O : Set U₀).Nonempty := ⟨v₀, by show Points.map a₀ (schemePoint U₀ v₀) ∈ E; rw [hv₀']; exact heE⟩
  obtain ⟨u, v, hvO, Ω, instΩ, i, j, hij⟩ := hdense_U₀ O hOne
  refine ⟨Points.map a (schemePoint U u), ?_, ⟨u, rfl⟩⟩
  have hpt_eq : Points.map a (schemePoint U u) = Points.map a₀ (schemePoint U₀ v) := by
    rw [schemePoint, schemePoint, Points.map_mk, Points.map_mk]
    refine Points.sound ⟨Spec (.of Ω), ⟨CommRingCat.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, i, j, ?_⟩
    have hnat1 := a.naturality_apply (U.fromSpecResidueField u).op (𝟙 U)
    have hnat2 := a₀.naturality_apply (U₀.fromSpecResidueField v).op (𝟙 U₀)
    have h1 : a.app (op (Spec (U.residueField u))) (U.fromSpecResidueField u) =
        M.obj.map (U.fromSpecResidueField u).op (yonedaEquiv a) := by
      simpa [yonedaEquiv] using hnat1
    have h2 : a₀.app (op (Spec (U₀.residueField v))) (U₀.fromSpecResidueField v) =
        M.obj.map (U₀.fromSpecResidueField v).op (yonedaEquiv a₀) := by
      simpa [yonedaEquiv] using hnat2
    rw [h1, h2, ← M.obj.map_comp_apply, ← M.obj.map_comp_apply, ← op_comp, ← op_comp]
    exact hij
  rw [hpt_eq]
  exact hvO

end HodgeAtoms.Stack
