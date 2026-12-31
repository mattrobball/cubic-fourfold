module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

/-!
# Membership of a field point in a closed substack depends only on its class
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `V` be a closed substack of a stack in groupoids `Y`, and let `a`, `b` be field points of
`Y` with the same class in the point space `|Y|`. If the object of `b` lies in `V`, so does the
object of `a`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq"]
theorem ClosedSubstack.mem_of_points_eq {Y : StackInGroupoids.{u}} (V : ClosedSubstack Y)
    (a b : StackFieldPoint Y.toSchPseudofunctor)
    (hab : (show dmFiniteTypeProperStacks.points Y from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
      (show dmFiniteTypeProperStacks.points Y from
        Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩))
    (hb : V.objects.prop ⟨op b.S⟩ b.x) :
    V.objects.prop ⟨op a.S⟩ a.x := by
  classical
  let P : Y.toSchPseudofunctor.ObjectProperty := V.objects
  have hiso := V.isClosedUnderIsomorphisms
  have hres := V.isClosedUnderMapObj
  have hstack := V.isStack
  have hclosed := V.isClosedImmersion
  let _ : P.IsClosedUnderIsomorphisms := hiso
  let _ : P.IsClosedUnderMapObj := hres
  have hmem_of_pullback :
      ∀ {S L : Scheme.{u}} (_hS : IsSpecOfField S) (_hL : IsSpecOfField L)
        (i : L ⟶ S) (x : Y.toSchPseudofunctor.obj ⟨op S⟩),
        V.objects.prop ⟨op L⟩ ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x) →
        V.objects.prop ⟨op S⟩ x := by
    intro S L hS hL i x hLx
    let F := Y.toSchPseudofunctor
    let t : (schemeStack S).toSchPseudofunctor.StrongTrans F :=
      { app := fun b =>
          ({ obj := fun h => (F.map h.down.as.op.toLoc).toFunctor.obj x
             map := fun {h₁ h₂} k =>
               have heq : h₁ = h₂ := by
                 have hpt : pt (yoneda.obj S) h₁ = pt (yoneda.obj S) h₂ :=
                   hom_eq (yoneda.obj S) k
                 cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
                 cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
                 exact congrArg (fun z => ULift.up (Discrete.mk z)) hpt
               eqToHom (congrArg (fun h => (F.map h.down.as.op.toLoc).toFunctor.obj x) heq)
             map_id := fun _ => rfl
             map_comp := fun {h₁ h₂ h₃} k₁ k₂ => by
               have h12 : h₁ = h₂ := by
                 have hpt := hom_eq (yoneda.obj S) k₁
                 cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
                 cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
                 exact congrArg (fun z => ULift.up (Discrete.mk z)) hpt
               have h23 : h₂ = h₃ := by
                 have hpt := hom_eq (yoneda.obj S) k₂
                 cases h₂ with | up h₂ => cases h₃ with | up h₃ =>
                 cases h₂ with | mk h₂ => cases h₃ with | mk h₃ =>
                 exact congrArg (fun z => ULift.up (Discrete.mk z)) hpt
               subst h12; subst h23; simp } :
            ((schemeStack S).toSchPseudofunctor.obj b) ⥤ (F.obj b)).toCatHom
        naturality := fun {a b} m =>
          Cat.Hom.isoMk (NatIso.ofComponents
            (fun h => (Cat.Hom.toNatIso (F.mapComp h.down.as.op.toLoc m)).app x)
            (fun {h₁ h₂} k => by
              have heq : h₁ = h₂ := by
                have hpt := hom_eq (yoneda.obj S) k
                cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
                cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
                exact congrArg (fun z => ULift.up (Discrete.mk z)) hpt
              subst heq
              simp
              exact (Category.id_comp _).trans (Category.comp_id _).symm))
        naturality_naturality := fun {a b m₁ m₂} η => by
          obtain rfl : m₁ = m₂ := LocallyDiscrete.eq_of_hom η
          obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
          ext h
          simp
        naturality_id := fun a => by
          ext h
          have hru := congrArg (fun τ => τ.toNatTrans.app x)
            (F.map₂_right_unitor h.down.as.op.toLoc)
          simp [Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
            Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans,
            Cat.whiskerRight_toNatTrans] at hru ⊢
          exact hru.symm
        naturality_comp := fun {a b c} m₁ m₂ => by
          ext h
          have hass := congrArg (fun τ => τ.toNatTrans.app x)
            (F.map₂_associator h.down.as.op.toLoc m₁ m₂)
          simp [Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom,
            Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans,
            Cat.whiskerRight_toNatTrans] at hass ⊢
          have hD : (F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).inv.toNatTrans.app x ≫
              (F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).hom.toNatTrans.app x = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app _ _
          have hC : (F.mapComp m₁ m₂).inv.toNatTrans.app
                ((F.map h.down.as.op.toLoc).toFunctor.obj x) ≫
              (F.mapComp m₁ m₂).hom.toNatTrans.app
                ((F.map h.down.as.op.toLoc).toFunctor.obj x) = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app _ _
          have heqAssoc : (F.map (h.down.as.op.toLoc ≫ m₁ ≫ m₂)).toFunctor.obj x =
              (F.map ((h.down.as.op.toLoc ≫ m₁) ≫ m₂)).toFunctor.obj x := by
            rw [Category.assoc]
          have hass' := congrArg (fun φ =>
            eqToHom heqAssoc ≫ φ ≫
              (F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).hom.toNatTrans.app x ≫
              (F.mapComp m₁ m₂).hom.toNatTrans.app
                ((F.map h.down.as.op.toLoc).toFunctor.obj x)) hass
          dsimp at hass'
          rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
            Category.id_comp] at hass'
          simp only [Category.assoc] at hass'
          rw [← Category.assoc ((F.mapComp h.down.as.op.toLoc (m₁ ≫ m₂)).inv.toNatTrans.app _),
            hD, Category.id_comp, hC] at hass'
          erw [Category.comp_id] at hass'
          exact hass' }
    obtain ⟨R, hR⟩ := hclosed.2.2 S t
    obtain ⟨Z, z, fst, hpb⟩ := hR.rep (𝟙 (yoneda.obj S))
    have hz_closed : AlgebraicGeometry.IsClosedImmersion z :=
      hR.property (𝟙 (yoneda.obj S)) fst z hpb
    have hZ_nonempty : Nonempty Z := by
      let xL_sub : P.fullsubcategory.obj ⟨op L⟩ :=
        ⟨(F.map i.op.toLoc).toFunctor.obj x, hLx⟩
      let i_obj : (schemeStack S).toSchPseudofunctor.obj ⟨op L⟩ := ⟨⟨i⟩⟩
      let cL : Limits.CategoricalPullback (P.ι.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
        ⟨xL_sub, i_obj, Iso.refl _⟩
      let _ : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
      let uObj := (R.equiv (op L)).asEquivalence.inverse.obj cL
      let uIso : (R.equiv (op L)).obj uObj ≅ cL :=
        (R.equiv (op L)).asEquivalence.counitIso.app cL
      let u : R.space.obj (op L) := uObj.down.as
      have hu : (R.toBase.app (op L)) u = i := by
        have hobj : (⟨⟨u⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj (op L)))) = uObj := rfl
        have h1 : (R.toBase.app (op L)) u =
            pt (yoneda.obj S) ((R.equiv (op L)).obj uObj).snd := by
          change pt (yoneda.obj S) ((R.equiv (op L)).obj ⟨⟨u⟩⟩).snd = _
          rw [hobj]
        exact h1.trans (hom_eq (yoneda.obj S) uIso.hom.snd)
      let uHom : yoneda.obj L ⟶ R.space := yonedaEquiv.symm u
      have huHom : uHom ≫ R.toBase = yoneda.map i ≫ 𝟙 (yoneda.obj S) := by
        apply yonedaEquiv.injective
        rw [Category.comp_id, yonedaEquiv_comp, yonedaEquiv.apply_symm_apply, hu]
        simp [yonedaEquiv]
      let g : L ⟶ Z := yoneda.preimage (hpb.lift uHom (yoneda.map i) huHom)
      obtain ⟨KL, hKL, ⟨eL⟩⟩ := hL
      let _ := hKL.toField
      let eL : L ≅ Spec (CommRingCat.of KL) := eL
      have hL_ne : Nonempty L := ⟨eL.inv default⟩
      exact ⟨g (Classical.choice hL_ne)⟩
    have hz_iso : IsIso z := by
      obtain ⟨KS, hKS, ⟨eS⟩⟩ := hS
      let _ := hKS.toField
      let eS : S ≅ Spec (CommRingCat.of KS) := eS
      have hS_sub : Subsingleton S := ⟨fun s₁ s₂ => by
        rw [← Scheme.hom_inv_apply eS s₁, ← Scheme.hom_inv_apply eS s₂,
          Subsingleton.elim (eS.hom s₁) (eS.hom s₂)]⟩
      have _ : IsReduced (Spec (CommRingCat.of KS)) := inferInstance
      have _ : IsReduced S := isReduced_of_isOpenImmersion eS.hom
      have _ : AlgebraicGeometry.Surjective z :=
        ⟨fun s => let ⟨z₀⟩ := hZ_nonempty; ⟨z₀, hS_sub.elim (z z₀) s⟩⟩
      exact isIso_of_isClosedImmersion_of_surjective z
    let w : R.space.obj (op S) := (fst.app (op S)) (inv z)
    have hw : (R.toBase.app (op S)) w = 𝟙 S := by
      have h1 := congrFun (congrArg (fun φ => (φ.app (op S) : (S ⟶ Z) → (S ⟶ S))) hpb.w) (inv z)
      simpa [w] using h1
    let cS := (R.equiv (op S)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op S))) from ⟨⟨w⟩⟩)
    have hcS_snd : cS.snd = (⟨⟨𝟙 S⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ S))) := by
      have hpt : cS.snd.down.as = 𝟙 S := hw
      exact congrArg (fun g => ULift.up (Discrete.mk g)) hpt
    have heS1 : (P.ι.app ⟨op S⟩).toFunctor.obj cS.fst ≅
        (t.app ⟨op S⟩).toFunctor.obj (⟨⟨𝟙 S⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ S))) :=
      cS.iso ≪≫ eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hcS_snd)
    have heS2 : (t.app ⟨op S⟩).toFunctor.obj (⟨⟨𝟙 S⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ S))) ≅ x :=
      (Cat.Hom.toNatIso (F.mapId ⟨op S⟩)).app x
    have _ := hiso.isClosedUnderIsomorphisms ⟨op S⟩
    exact ((P.prop ⟨op S⟩).prop_iff_of_iso (heS1 ≪≫ heS2)).mp cS.fst.property
  have hcompat :
      ∀ (p q : StackFieldPoint Y.toSchPseudofunctor),
        (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ p.S) (j : L ⟶ q.S),
          Nonempty ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p.x ≅
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj q.x)) →
        (V.objects.prop ⟨op p.S⟩ p.x = V.objects.prop ⟨op q.S⟩ q.x) := by
    rintro p q ⟨L, hL, i, j, ⟨e⟩⟩
    have _ := hiso.isClosedUnderIsomorphisms ⟨op L⟩
    apply propext
    constructor
    · intro hp
      have hpL : V.objects.prop ⟨op L⟩ ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p.x) :=
        hres.map_obj hp i.op.toLoc
      have hqL : V.objects.prop ⟨op L⟩ ((Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj q.x) :=
        ((P.prop ⟨op L⟩).prop_iff_of_iso e).mp hpL
      exact hmem_of_pullback q.isSpecOfField hL j q.x hqL
    · intro hq
      have hqL : V.objects.prop ⟨op L⟩ ((Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj q.x) :=
        hres.map_obj hq j.op.toLoc
      have hpL : V.objects.prop ⟨op L⟩ ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p.x) :=
        ((P.prop ⟨op L⟩).prop_iff_of_iso e).mpr hqL
      exact hmem_of_pullback p.isSpecOfField hL i p.x hpL
  let pred : StackPoints Y → Prop := Quot.lift (fun p => V.objects.prop ⟨op p.S⟩ p.x) hcompat
  have heq : pred (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
      pred (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩) := congrArg pred hab
  exact heq.mpr hb

end HodgeAtoms.Stack
