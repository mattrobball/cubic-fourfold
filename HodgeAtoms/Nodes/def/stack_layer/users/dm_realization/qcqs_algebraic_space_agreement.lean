module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Quasi-compact and quasi-separated morphisms of algebraic spaces

New-layer restatement (algebraic spaces over all schemes of a universe `u`, no base) of the old
`qcqs_algebraic_space_agreement` (stated there over schemes over `Spec ℂ` at universe 0, with
comma-category fibres): for a morphism of algebraic spaces, viewed as a morphism of their stacks,
the stack notions of quasi-compactness and quasi-separatedness agree with the usual ones.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A space representing the stack fibre product over a test scheme also represents
the pullback of the underlying presheaves. -/
theorem SpaceRep.exists_isPullback {X Y : AlgSpace.{u}}
    {m : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y)}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor}
    (R : SpaceRep m t) :
    ∃ k : R.space ⟶ X.obj, IsPullback k R.toBase (homOfStrongTrans m) (homOfStrongTrans t) := by
  classical
  have sub : ∀ (F : SchemePresheaf.{u}) (T : Scheme.{u})
      (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op T))) (p q : M ⟶ N), p = q :=
    fun _ _ _ _ p q => Subsingleton.elim p q
  let isoEq : ∀ (F : SchemePresheaf.{u}) (T : Scheme.{u})
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op T))}, pt F M = pt F N → (M ≅ N) :=
    fun F T _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F T _ _ _ _, sub F T _ _ _ _⟩
  let k : R.space ⟶ X.obj :=
    { app := fun b => TypeCat.ofHom fun x =>
        pt X.obj (T := b.unop) ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst
      naturality := by
        intro b b' u
        ext x
        exact (hom_eq X.obj ((R.naturality u).hom.app
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst).trans
          (pt_map X.obj u.unop _) }
  refine ⟨k, IsPullback.of_forall_isPullback_app fun b => ?_⟩
  have := R.isEquivalence b
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact hom_eq Y.obj ((R.equiv b).obj
      (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.hom
  · rintro x y ⟨h₁, h₂⟩
    let n : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩) ⟶
        (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y⟩⟩) :=
      { fst := homOfEq X.obj h₁
        snd := homOfEq (yoneda.obj T) h₂
        w := sub Y.obj b.unop _ _ _ _ }
    exact hom_eq R.space ((R.equiv b).preimage n)
  · intro x y hxy
    let c : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      ⟨(show ULift.{u + 1} (Discrete (X.obj.obj b)) from ⟨⟨x⟩⟩),
        (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) from ⟨⟨y⟩⟩),
        isoEq Y.obj b.unop hxy⟩
    let i := (R.equiv b).asEquivalence.counitIso.app c
    exact ⟨pt R.space (T := b.unop) ((R.equiv b).asEquivalence.inverse.obj c),
      hom_eq X.obj i.hom.fst, hom_eq (yoneda.obj T) i.hom.snd⟩

/-- A pullback of the presheaves underlying algebraic spaces gives a space representation
of the stack fibre product with the same projection to the test scheme. -/
theorem exists_spaceRep_toBase_eq {X Y : AlgSpace.{u}}
    {m : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y)}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor}
    {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P)
    {p₁ : P ⟶ X.obj} {p₂ : P ⟶ yoneda.obj T}
    (hp : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t)) :
    ∃ R : SpaceRep m t, ∃ e : R.space = P, R.toBase = eqToHom e ≫ p₂ := by
  let φ : X.obj ⟶ Y.obj := homOfStrongTrans m
  let ψ : yoneda.obj T ⟶ Y.obj := homOfStrongTrans t
  classical
  have sub : ∀ (F : SchemePresheaf.{u}) (T : Scheme.{u})
      (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op T))) (p q : M ⟶ N), p = q :=
    fun _ _ _ _ p q => Subsingleton.elim p q
  let isoEq : ∀ (F : SchemePresheaf.{u}) (T : Scheme.{u})
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op T))}, pt F M = pt F N → (M ≅ N) :=
    fun F T _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F T _ _ _ _, sub F T _ _ _ _⟩
  have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hp.app b)
  have hc : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
      φ.app b (p₁.app b z) = ψ.app b (p₂.app b z) := fun b z =>
    ConcreteCategory.congr_hom (hb b).1 z
  have cpsub : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (p q : x ⟶ y),
      p = q := fun {b} {_ _} _ _ =>
    CategoricalPullback.hom_ext (sub X.obj b.unop _ _ _ _) (sub (yoneda.obj T) b.unop _ _ _ _)
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
      CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun z => ⟨mk (p₁.app b (pt _ (T := b.unop) z)), mk (p₂.app b (pt _ (T := b.unop) z)),
        isoEq Y.obj b.unop (hc b (pt _ (T := b.unop) z))⟩
      map := fun {z z'} k =>
        { fst := homOfEq X.obj (T := b.unop) (congrArg (p₁.app b) (hom_eq _ k))
          snd := homOfEq (yoneda.obj T) (T := b.unop) (congrArg (p₂.app b) (hom_eq _ k))
          w := sub Y.obj b.unop _ _ _ _ }
      map_id := fun _ => cpsub _ _
      map_comp := fun _ _ => cpsub _ _ }
  let R : SpaceRep m t := {
    space := P
    isAlgebraicSpace := hP
    equiv := E
    isEquivalence := fun b =>
      { faithful := ⟨fun _ => sub _ b.unop _ _ _ _⟩
        full := ⟨fun k => ⟨homOfEq _ (T := b.unop)
          ((hb b).2.1 _ _ ⟨hom_eq X.obj k.fst, hom_eq (yoneda.obj T) k.snd⟩), cpsub _ _⟩⟩
        essSurj := ⟨fun c => by
          obtain ⟨x, hx₁, hx₂⟩ := (hb b).2.2 (pt X.obj (T := b.unop) c.fst)
            (pt (yoneda.obj T) (T := b.unop) c.snd) (hom_eq Y.obj c.iso.hom)
          exact ⟨mk x, ⟨CategoricalPullback.mkIso (isoEq X.obj b.unop hx₁)
            (isoEq (yoneda.obj T) b.unop hx₂) (sub Y.obj b.unop _ _ _ _)⟩⟩⟩ }
    naturality := fun {b b'} u => NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso
        (isoEq X.obj b'.unop (NatTrans.naturality_apply p₁ u (pt _ (T := b.unop) z)))
        (isoEq (yoneda.obj T) b'.unop (NatTrans.naturality_apply p₂ u (pt _ (T := b.unop) z)))
        (sub Y.obj b'.unop _ _ _ _))
      (fun _ => cpsub _ _) }
  refine ⟨R, rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp]
  ext b x
  rfl

/-- For algebraic spaces `X`, `Y` and a morphism `m : X ⟶ Y` of their stacks, with underlying
morphism of presheaves `φ = homOfStrongTrans m`: `m` is quasi-compact iff for every affine scheme
`S` and `y : h_S ⟶ Y` the point space `|X ×_Y h_S|` is compact; `m` is quasi-separated iff the
diagonal `X ⟶ X ×_Y X` is quasi-compact, tested on every affine `S` with `h_S ⟶ X ×_Y X`. -/
@[blueprint "def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement"]
theorem qcqs_algebraic_space_agreement {X Y : AlgSpace.{u}}
    (m : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y)) :
    (dmFiniteTypeProperStacks.IsQuasiCompactStackHom m ↔
      ∀ (S : Scheme.{u}) (_ : IsAffine S) (y : yoneda.obj S ⟶ Y.obj),
        CompactSpace (Points (pullback (homOfStrongTrans m) y))) ∧
    (dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom m ↔
      ∀ (S : Scheme.{u}) (_ : IsAffine S)
        (s : yoneda.obj S ⟶ pullback (homOfStrongTrans m) (homOfStrongTrans m)),
        IsQuasiCompactHom (pullback.snd (pullback.diagonal (homOfStrongTrans m)) s)) := by
  classical
  have rep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor),
      Nonempty (SpaceRep m t) := by
    intro T t
    let φ : X.obj ⟶ Y.obj := homOfStrongTrans m
    let ψ : yoneda.obj T ⟶ Y.obj := homOfStrongTrans t
    obtain ⟨R, -, -⟩ := exists_spaceRep_toBase_eq (m := m) (t := t)
      (pullback_is_algebraic_space X.property Y.property φ T ψ) (IsPullback.of_hasPullback φ ψ)
    exact ⟨R⟩
  have pcomp : ∀ {A B C : SchemePresheaf.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Points A),
      Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) := by
    exact pointsMap_comp
  have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x := by
    exact pointsMap_id
  have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
    intro A B φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pcomp u φ _).symm
    rw [h]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have compactIso {A B : SchemePresheaf.{u}} (e : A ≅ B) :
      CompactSpace (Points A) ↔ CompactSpace (Points B) := by
    let h : Points A ≃ₜ Points B :=
      Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv,
        fun x => by rw [← pcomp, e.hom_inv_id, pid],
        fun x => by rw [← pcomp, e.inv_hom_id, pid]⟩ (pcont e.hom) (pcont e.inv)
    exact ⟨fun hA => @Homeomorph.compactSpace _ _ _ _ hA h,
      fun hB => @Homeomorph.compactSpace _ _ _ _ hB h.symm⟩
  have hgpd : ∀ Z : AlgSpace.{u}, IsGroupoidValued (ofAlgSpace Z).toSchPseudofunctor :=
    fun Z T => isGroupoid Z.obj T
  have pb : ∀ {T S : Scheme.{u}} {g : yoneda.obj T ⟶ Y.obj} {P : SchemePresheaf.{u}}
      {k : P ⟶ X.obj} {p : P ⟶ yoneda.obj T}
      (_ : IsPullback k p (homOfStrongTrans m) g) (s : S ⟶ T),
      pullback p (yoneda.map s) ≅ pullback (homOfStrongTrans m) (yoneda.map s ≫ g) :=
    fun hk s => ((IsPullback.of_hasPullback _ (yoneda.map s)).paste_horiz hk).isoPullback
  have cart : ∀ {T : Scheme.{u}} {g : yoneda.obj T ⟶ Y.obj} {P : SchemePresheaf.{u}}
      {k : P ⟶ X.obj} {p : P ⟶ yoneda.obj T} (hk : IsPullback k p (homOfStrongTrans m) g),
      IsPullback k (pullback.diagonal p) (pullback.diagonal (homOfStrongTrans m))
        (pullback.map p p _ _ k k g hk.w.symm hk.w.symm) := by
    intro T g P k p hk
    have e₁ : pullback.map p p _ _ k k g hk.w.symm hk.w.symm ≫ pullback.fst _ _ =
        pullback.fst p p ≫ k := pullback.lift_fst _ _ _
    have e₂ : pullback.map p p _ _ k k g hk.w.symm hk.w.symm ≫ pullback.snd _ _ =
        pullback.snd p p ≫ k := pullback.lift_snd _ _ _
    refine ⟨⟨by apply pullback.hom_ext <;> simp [e₁, e₂]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun c => c.snd ≫ pullback.fst p p) ?_ ?_ ?_⟩⟩
    · intro c
      simpa [e₁] using (c.condition =≫ pullback.fst _ _).symm
    · intro c
      have h₁ := c.condition =≫ pullback.fst _ _
      have h₂ := c.condition =≫ pullback.snd _ _
      simp [e₁, e₂] at h₁ h₂
      apply pullback.hom_ext
      · simp
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        apply hk.hom_ext
        · rw [Category.assoc, Category.assoc, ← h₁, ← h₂]
        · simp [pullback.condition]
    · intro c l _ h₂
      rw [← h₂]
      simp
  have dg : ∀ {T : Scheme.{u}} {g : yoneda.obj T ⟶ Y.obj} {P : SchemePresheaf.{u}}
      {k : P ⟶ X.obj} {p : P ⟶ yoneda.obj T} (hk : IsPullback k p (homOfStrongTrans m) g)
      {A : SchemePresheaf.{u}} (a : A ⟶ pullback p p),
      pullback (pullback.diagonal p) a ≅ pullback (pullback.diagonal (homOfStrongTrans m))
        (a ≫ pullback.map p p _ _ k k g hk.w.symm hk.w.symm) :=
    fun {_ _ _ _ _} hk {_} a =>
      ((IsPullback.of_hasPullback _ a).paste_horiz (cart hk)).isoPullback
  let toStack : ∀ {S : Scheme.{u}} (y : yoneda.obj S ⟶ Y.obj),
      (schemeStack S).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor :=
    fun y => HodgeAtoms.Stack.ofPresheafHom y
  refine ⟨⟨fun h S hS y => ?_, fun h => ⟨hgpd X, hgpd Y, fun T t => ?_⟩⟩,
    ⟨fun h S hS s S' hS' s' => ?_, fun h => ⟨hgpd X, hgpd Y, fun T t => ?_⟩⟩⟩
  · obtain ⟨R, hR⟩ := h.2.2 S (toStack y)
    obtain ⟨k, hk⟩ := R.exists_isPullback
    have hk' : IsPullback k R.toBase (homOfStrongTrans m) y := hk
    exact (compactIso ((pb hk' (𝟙 S)).trans (pullback.congrHom rfl (by simp)))).mp
      (hR S hS (𝟙 S))
  · obtain ⟨R⟩ := rep T t
    obtain ⟨k, hk⟩ := R.exists_isPullback
    exact ⟨R, fun S hS s => (compactIso (pb hk s)).mpr (h S hS _)⟩
  · let y := s ≫ pullback.fst _ _ ≫ homOfStrongTrans m
    obtain ⟨R, hR⟩ := h.2.2 S (toStack y)
    obtain ⟨k, hk⟩ := R.exists_isPullback
    have hk' : IsPullback k R.toBase (homOfStrongTrans m) y := hk
    let l₁ := hk'.lift (s ≫ pullback.fst _ _) (𝟙 _) (by simp [y])
    let l₂ := hk'.lift (s ≫ pullback.snd _ _) (𝟙 _) (by simp [y, pullback.condition])
    let b : yoneda.obj S ⟶ pullback R.toBase R.toBase := pullback.lift l₁ l₂ (by simp [l₁, l₂])
    have hb : b ≫ pullback.map R.toBase R.toBase _ _ k k y hk'.w.symm hk'.w.symm = s := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        erw [pullback.lift_fst]
        simp only [b]
        rw [pullback.lift_fst_assoc]
        exact hk'.lift_fst _ _ _
      · rw [Category.assoc]
        erw [pullback.lift_snd]
        simp only [b]
        rw [pullback.lift_snd_assoc]
        exact hk'.lift_fst _ _ _
    exact (compactIso ((pullbackLeftPullbackSndIso _ b (yoneda.map s')).trans
      ((dg hk' (yoneda.map s' ≫ b)).trans ((pullback.congrHom rfl
        (by rw [Category.assoc, hb])).trans
          (pullbackLeftPullbackSndIso _ s (yoneda.map s')).symm)))).mp (hR S hS b S' hS' s')
  · obtain ⟨R⟩ := rep T t
    obtain ⟨k, hk⟩ := R.exists_isPullback
    refine ⟨R, fun S hS a S' hS' s' => ?_⟩
    exact (compactIso ((pullbackLeftPullbackSndIso _ a (yoneda.map s')).trans
      ((dg hk (yoneda.map s' ≫ a)).trans ((pullback.congrHom rfl (Category.assoc _ _ _)).trans
        (pullbackLeftPullbackSndIso _ _ (yoneda.map s')).symm)))).mpr
      (h S hS (a ≫ pullback.map _ _ _ _ k k _ hk.w.symm hk.w.symm) S' hS' s')

end HodgeAtoms.Stack
