module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An affine étale chart of a decent algebraic space has finite point fibres
(Stacks Project, Lemma 68.4.5, Tag 03JV). -/
@[blueprint "decent_etale_affine_chart_point_fiber_finite"]
theorem decent_etale_affine_chart_point_fiber_finite (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M)
    (W : Scheme.{u}) [CompactSpace W]
    (a : yoneda.obj W ⟶ M.obj) (ha : MorphismProperty.presheaf @Etale a)
    (U : Scheme.{u}) (hU_aff : IsAffine U) (j : U ⟶ W) (hj : IsOpenImmersion j)
    (x : Points M.obj) :
    {y : U | Points.map (yoneda.map j ≫ a) (schemePoint U y) = x}.Finite := by
  classical
  let S : Set U := {y | Points.map (yoneda.map j ≫ a) (schemePoint U y) = x}
  change S.Finite
  by_cases hS : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hS
    let g : yoneda.obj U ⟶ M.obj := yoneda.map j ≫ a
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hcomp : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    have hmap : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f],
        MorphismProperty.presheaf @Etale (yoneda.map f) :=
      fun f _ => MorphismProperty.relative_map ‹_›
    have hg : MorphismProperty.presheaf @Etale g :=
      MorphismProperty.comp_mem _ _ _ (hmap j) ha
    let K : Type u := U.residueField y₀
    let ι : Spec (.of K) ⟶ U := U.fromSpecResidueField y₀
    let α : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (ofAlgSpace M) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι ≫ g)
    have hqc : dmFiniteTypeProperStacks.IsQuasiCompactStackHom α :=
      hDecent _ K α ⟨schemePoint _ (Classical.choice inferInstance), rfl⟩
    have hcpt : CompactSpace (Points (Limits.pullback (yoneda.map ι ≫ g) g)) := by
      exact (qcqs_algebraic_space_agreement
        (X := AlgSpace.ofScheme.obj (Spec (.of K))) (Y := M) α).1.mp hqc U hU_aff g
    have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Subsingleton T ∧ Nonempty T := by
      intro T hT
      obtain ⟨L, hL, ⟨e⟩⟩ := hT
      letI : IsField L := hL
      letI : Field L := hL.toField
      let e : T ≅ Spec L := e
      have hSpec : Subsingleton (Spec L) := by
        change Subsingleton (PrimeSpectrum L)
        infer_instance
      refine ⟨⟨fun a b => ?_⟩, ⟨e.inv (Classical.choice inferInstance)⟩⟩
      have hab : e.hom a = e.hom b := hSpec.elim _ _
      rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b]
      exact congrArg e.inv hab
    have hres : ∀ {T Y : Scheme.{u}}, IsSpecOfField T → ∀ f : T ⟶ Y,
        ∃ y : Y, ∃ k : T ⟶ Spec (Y.residueField y),
          k ≫ Y.fromSpecResidueField y = f := by
      intro T Y hT f
      obtain ⟨L, hL, ⟨e⟩⟩ := hT
      letI := hL.toField
      have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L Y (e.inv ≫ f)
      exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
    have compactSpace_of_compactSpace_points : ∀ (Y : Scheme.{u})
        (h : @CompactSpace (Points (yoneda.obj Y))
          (Points.instTopologicalSpace (yoneda.obj Y))), CompactSpace Y := by
      intro Y h
      classical
      let pt : ∀ a : FieldPoint (yoneda.obj Y), a.S := fun a =>
        Classical.choice (hfield a.isSpecOfField).2
      have hpt : ∀ (a : FieldPoint (yoneda.obj Y)) (s : a.S), s = pt a := fun a s =>
        (hfield a.isSpecOfField).1.elim _ _
      let r : Points (yoneda.obj Y) → Y := Points.lift
        (fun a => (show a.S ⟶ Y from a.x) (pt a)) (by
          rintro a b ⟨L, hL, i, j, h⟩
          obtain ⟨l⟩ := (hfield hL).2
          have h₀ : i ≫ a.x = j ≫ b.x := h
          have h' := congrArg (fun φ : L ⟶ Y => φ l) h₀
          simp only [Scheme.Hom.comp_apply] at h'
          dsimp only
          rw [← hpt a (i l), ← hpt b (j l), h'])
      have hr : ∀ (U : Scheme.{u}) (v : U ⟶ Y) (z : U),
          r (Points.map (yoneda.map v) (schemePoint U z)) = v z := by
        intro U v z
        simp only [r, schemePoint, Points.map_mk, Points.lift_mk]
        simp
      have hcont : Continuous r := by
        refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
        rw [continuous_coinduced_dom]
        obtain ⟨v, rfl⟩ := yoneda.map_surjective u
        have : (r ∘ fun y => Points.map (yoneda.map v) (schemePoint U y)) = v.base :=
          funext fun z => hr U v z
        rw [this]
        exact v.base.hom.continuous
      have hleft : ∀ y, r (schemePoint Y y) = y := fun y => by
        have := hr Y (𝟙 Y) y
        rwa [yoneda.map_id, pointsMap_id] at this
      refine ⟨?_⟩
      have himg : r '' Set.univ = Set.univ :=
        Set.eq_univ_of_forall fun y => ⟨schemePoint Y y, trivial, hleft y⟩
      rw [← himg]
      exact isCompact_univ.image hcont
    let s := hg.rep.snd g
    let P := Limits.pullback s ι
    have sq₁ : IsPullback (yoneda.map (Limits.pullback.fst s ι))
        (yoneda.map (Limits.pullback.snd s ι)) (yoneda.map s) (yoneda.map ι) :=
      (IsPullback.of_hasPullback s ι).map yoneda
    have sq₂ : IsPullback (yoneda.map (hg.rep.fst' g)) (yoneda.map s) g g :=
      hg.rep.isPullback' g
    have sq : IsPullback (yoneda.map (Limits.pullback.snd s ι))
        (yoneda.map (Limits.pullback.fst s ι) ≫ yoneda.map (hg.rep.fst' g))
        (yoneda.map ι ≫ g) g := by
      exact (sq₁.paste_horiz sq₂).flip
    have hPointsP : CompactSpace (Points (yoneda.obj P)) := by
      letI : CompactSpace (Points (Limits.pullback (yoneda.map ι ≫ g) g)) := hcpt
      exact (pointsMap_isHomeomorph sq.isoPullback.symm.hom).homeomorph.compactSpace
    have hP : CompactSpace P := compactSpace_of_compactSpace_points P hPointsP
    let p : P ⟶ Spec (.of K) := Limits.pullback.snd s ι
    have hsEtale : Etale s := hg.property_snd g
    have hpEtale : Etale p := by
      letI : Etale s := hsEtale
      infer_instance
    letI : Etale p := hpEtale
    letI : FormallyUnramified p := by infer_instance
    letI : LocallyOfFiniteType p := by infer_instance
    letI : IsLocallyArtinian (Spec (.of K)) := by infer_instance
    have hpLocallyQuasiFinite : LocallyQuasiFinite p := by
      letI : Etale p := hpEtale
      letI : FormallyUnramified p := by infer_instance
      letI : LocallyOfFiniteType p := by infer_instance
      infer_instance
    letI : LocallyQuasiFinite p := hpLocallyQuasiFinite
    letI : CompactSpace P := hP
    have hpQC : QuasiCompact p := quasiCompact_of_compactSpace p
    letI : QuasiCompact p := hpQC
    have hKsub : Subsingleton (Spec (.of K)) :=
      (hfield (IsSpecOfField.ofSpec (.of K) (Field.toIsField K))).1
    letI : Subsingleton (Spec (.of K)) := hKsub
    have hPfinite : (Set.univ : Set P).Finite := by
      have hsingle : p ⁻¹' {Classical.choice inferInstance} = Set.univ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ]
        constructor
        · intro _
          trivial
        · intro _
          exact hKsub.elim _ _
      rw [← hsingle]
      exact Scheme.Hom.finite_preimage_singleton p _
    have hschemePoint_surjective : Function.Surjective (schemePoint P) := by
      intro z
      induction z using Points.ind with
      | mk q =>
        obtain ⟨s₀⟩ := (hfield q.isSpecOfField).2
        let f : q.S ⟶ P := q.x
        obtain ⟨y, k, hk⟩ := hres q.isSpecOfField f
        have hy : f s₀ = y := by
          rw [← hk, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        subst y
        refine ⟨f s₀, ?_⟩
        let b : FieldPoint (yoneda.obj P) :=
          ⟨Spec (P.residueField (f s₀)),
            ⟨P.residueField (f s₀), Field.toIsField _, ⟨Iso.refl _⟩⟩,
            P.fromSpecResidueField (f s₀)⟩
        change Points.mk b = Points.mk q
        exact (Points.sound ⟨q.S, q.isSpecOfField, 𝟙 _, k, by
          change 𝟙 q.S ≫ f = k ≫ P.fromSpecResidueField (f s₀)
          rw [hk, Category.id_comp]⟩).symm
    let q : P ⟶ U := Limits.pullback.fst s ι ≫ hg.rep.fst' g
    have hRange : (Set.range q).Finite := by
      simpa only [Set.image_univ] using hPfinite.image q
    have spMk : ∀ {Y : Scheme.{u}} (b : FieldPoint (yoneda.obj Y)) (t : b.S),
        schemePoint Y ((show b.S ⟶ Y from b.x) t) = Points.mk b := by
      intro Y b t
      obtain ⟨y, k, hk⟩ := hres b.isSpecOfField (show b.S ⟶ Y from b.x)
      have hy : (show b.S ⟶ Y from b.x) t = y := by
        rw [← hk, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      rw [hy]
      exact (Points.sound ⟨b.S, b.isSpecOfField, 𝟙 _, k, by
        change 𝟙 b.S ≫ (show b.S ⟶ Y from b.x) = k ≫ Y.fromSpecResidueField y
        rw [hk, Category.id_comp]⟩).symm
    have schemePoint_map : ∀ {A B : Scheme.{u}} (v : A ⟶ B) (z : A),
        Points.map (yoneda.map v) (schemePoint A z) = schemePoint B (v z) := by
      intro A B v z
      have h := spMk (Y := B) ⟨Spec (A.residueField z),
        ⟨A.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        A.fromSpecResidueField z ≫ v⟩ (default : Spec (A.residueField z))
      have hz : (A.fromSpecResidueField z) (default : Spec (A.residueField z)) = z :=
        Scheme.fromSpecResidueField_apply _ _
      simp only [Scheme.Hom.comp_apply] at h
      rw [hz] at h
      rw [h, schemePoint, Points.map_mk]
      rfl
    have hbase : Points.map (yoneda.map ι ≫ g)
        (schemePoint (Spec (.of K)) (Classical.choice inferInstance)) = x := by
      have hy₀' : Points.map g (schemePoint U y₀) = x := by
        simpa [S, g] using hy₀
      rw [pointsMap_comp, schemePoint_map]
      change Points.map g (schemePoint U ((U.fromSpecResidueField y₀)
        (Classical.choice inferInstance))) = x
      rw [Scheme.fromSpecResidueField_apply]
      exact hy₀'
    have pointsRel_trans : ∀ {C : SchemePresheaf.{u}} {a b c : FieldPoint C},
        Points.Rel a b → Points.Rel b c → Points.Rel a c := by
      intro C a b c ⟨L₁, hL₁, i₁, j₁, e₁⟩ ⟨L₂, hL₂, i₂, j₂, e₂⟩
      let t₁ : L₁ := Classical.choice (hfield hL₁).2
      let t₂ : L₂ := Classical.choice (hfield hL₂).2
      have ht : j₁ t₁ = i₂ t₂ :=
        @Subsingleton.elim _ (hfield b.isSpecOfField).1 _ _
      obtain ⟨z, -, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := j₁) (g := i₂) t₁ t₂ ht
      let Q := Limits.pullback j₁ i₂
      let i : Spec (Q.residueField z) ⟶ L₁ :=
        Q.fromSpecResidueField z ≫ Limits.pullback.fst j₁ i₂
      let j : Spec (Q.residueField z) ⟶ L₂ :=
        Q.fromSpecResidueField z ≫ Limits.pullback.snd j₁ i₂
      have hij : i ≫ j₁ = j ≫ i₂ := by
        simp [i, j, Category.assoc, Limits.pullback.condition]
      refine ⟨Spec (Q.residueField z),
        ⟨Q.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        i ≫ i₁, j ≫ j₂, ?_⟩
      calc
        C.map (i ≫ i₁).op a.x = C.map i.op (C.map i₁.op a.x) := by
          simp [op_comp, Functor.map_comp]
        _ = C.map i.op (C.map j₁.op b.x) := by rw [e₁]
        _ = C.map (i ≫ j₁).op b.x := by simp [op_comp, Functor.map_comp]
        _ = C.map (j ≫ i₂).op b.x := by rw [hij]
        _ = C.map j.op (C.map i₂.op b.x) := by simp [op_comp, Functor.map_comp]
        _ = C.map j.op (C.map j₂.op c.x) := by rw [e₂]
        _ = C.map (j ≫ j₂).op c.x := by simp [op_comp, Functor.map_comp]
    have points_pullback_lift :
        ∀ {A B C D : SchemePresheaf.{u}} {p₁ : A ⟶ B} {p₂ : A ⟶ C}
          {f : B ⟶ D} {g' : C ⟶ D},
          IsPullback p₁ p₂ f g' → ∀ (x₁ : Points B) (x₂ : Points C),
            Points.map f x₁ = Points.map g' x₂ →
            ∃ z : Points A, Points.map p₁ z = x₁ ∧ Points.map p₂ z = x₂ := by
      intro A B C D p₁ p₂ f g' hPB x₁ x₂ hxy
      induction x₁ using Points.ind with
      | mk a₁ =>
        induction x₂ using Points.ind with
        | mk a₂ =>
          have hEq : Equivalence (fun u v : FieldPoint D => Points.Rel u v) :=
            { refl := fun u => ⟨u.S, u.isSpecOfField, 𝟙 _, 𝟙 _, rfl⟩
              symm := fun ⟨L, hL, i, j, he⟩ => ⟨L, hL, j, i, he.symm⟩
              trans := fun h₁ h₂ => pointsRel_trans h₁ h₂ }
          obtain ⟨L, hL, i, j, he⟩ := hEq.eqvGen_iff.mp
            (Points.eqvGen_of_mk_eq (by simpa only [Points.map_mk] using hxy))
          have heq : f.app (Opposite.op L) (B.map i.op a₁.x) =
              g'.app (Opposite.op L) (C.map j.op a₂.x) := by
            rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
            exact he
          obtain ⟨w, hw₁, hw₂⟩ :=
            ((Limits.Types.isPullback_iff _ _ _ _).1 (hPB.app (Opposite.op L))).2.2
              (B.map i.op a₁.x) (C.map j.op a₂.x) heq
          refine ⟨Points.mk ⟨L, hL, w⟩, ?_, ?_⟩
          · rw [Points.map_mk]
            exact Points.sound ⟨L, hL, 𝟙 L, i, by simpa using hw₁⟩
          · rw [Points.map_mk]
            exact Points.sound ⟨L, hL, 𝟙 L, j, by simpa using hw₂⟩
    let ptU : ∀ b : FieldPoint (yoneda.obj U), b.S := fun b =>
      Classical.choice (hfield b.isSpecOfField).2
    have hptU : ∀ (b : FieldPoint (yoneda.obj U)) (t : b.S), t = ptU b := fun b t =>
      (hfield b.isSpecOfField).1.elim _ _
    let rU : Points (yoneda.obj U) → U := Points.lift
      (fun b => (show b.S ⟶ U from b.x) (ptU b)) (by
        rintro b c ⟨L, hL, i, j, he⟩
        obtain ⟨t⟩ := (hfield hL).2
        have h₀ : i ≫ b.x = j ≫ c.x := he
        have h' := congrArg (fun φ : L ⟶ U => φ t) h₀
        simp only [Scheme.Hom.comp_apply] at h'
        dsimp only
        rw [← hptU b (i t), ← hptU c (j t), h'])
    have hrU : ∀ (V : Scheme.{u}) (v : V ⟶ U) (z : V),
        rU (Points.map (yoneda.map v) (schemePoint V z)) = v z := by
      intro V v z
      simp only [rU, schemePoint, Points.map_mk, Points.lift_mk]
      simp
    have hleftU : ∀ z, rU (schemePoint U z) = z := fun z => by
      have h := hrU U (𝟙 U) z
      rwa [yoneda.map_id, pointsMap_id] at h
    have hschemePoint_injective : Function.Injective (schemePoint U) := by
      intro z z' h
      have h' := congrArg rU h
      rw [hleftU z, hleftU z'] at h'
      exact h'
    have hS_subset : S ⊆ Set.range q := by
      intro z hz
      have hz' : Points.map g (schemePoint U z) = x := by
        simpa [S, g] using hz
      have hEq : Points.map g (schemePoint U z) =
          Points.map (yoneda.map ι ≫ g)
            (schemePoint (Spec (.of K)) (Classical.choice inferInstance)) :=
        hz'.trans hbase.symm
      obtain ⟨w, -, hwU⟩ := points_pullback_lift sq
        (schemePoint (Spec (.of K)) (Classical.choice inferInstance))
        (schemePoint U z) hEq.symm
      obtain ⟨w', hw'⟩ := hschemePoint_surjective w
      refine ⟨w', ?_⟩
      apply hschemePoint_injective
      calc
        schemePoint U (q w') = Points.map (yoneda.map q) (schemePoint P w') :=
          (schemePoint_map q w').symm
        _ = Points.map (yoneda.map q) w := by rw [hw']
        _ = schemePoint U z := hwU
    exact hRange.subset hS_subset
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact Set.finite_empty

end HodgeAtoms.Stack
