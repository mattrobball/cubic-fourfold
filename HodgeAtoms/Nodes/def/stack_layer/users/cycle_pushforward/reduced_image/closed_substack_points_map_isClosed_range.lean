module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The image of the point space of a closed substack in the ambient point space is closed: it
is the set of classes of field points of the ambient stack lying in the substack, and its
preimage under every scheme test map is the image of the closed subscheme obtained by base
changing the closed immersion to the scheme. -/
@[blueprint "reduced_image.substack_points_map_isClosed_range"]
theorem ClosedSubstack.pointsMap_isClosed_range {Y : StackInGroupoids.{u}} (V : ClosedSubstack Y) :
    @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Y) (Set.range V.pointsMap) := by
  let P : Y.toSchPseudofunctor.ObjectProperty := V.objects
  have hiso := V.isClosedUnderIsomorphisms
  have hres := V.isClosedUnderMapObj
  have hstack := V.isStack
  have hci := V.isClosedImmersion
  have : P.IsClosedUnderIsomorphisms := hiso
  have : P.IsClosedUnderMapObj := hres
  -- Step 1: 2-Yoneda: an object of Y over a scheme T gives a morphism h_T ⟶ Y.
  have hyoneda : ∀ (T : Scheme.{u}) (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ q : StackInGroupoids.Hom (schemeStack T) Y,
        ∀ (S : Scheme.{u}) (f : S ⟶ T),
          Nonempty ((q.app ⟨op S⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨f⟩⟩) ≅
            (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) := by
    intro T x
    let F := (schemeStack T).toSchPseudofunctor
    let G := Y.toSchPseudofunctor
    let getHom : ∀ {A : LocallyDiscrete Scheme.{u}ᵒᵖ}, F.obj A → (A.as.unop ⟶ T) :=
      fun {A} f => (show ULift.{u + 1} (Discrete (A.as.unop ⟶ T)) from f).down.as
    let appF : (A : LocallyDiscrete Scheme.{u}ᵒᵖ) → F.obj A ⥤ G.obj A := fun A =>
      { obj := fun f => (G.map (getHom f).op.toLoc).toFunctor.obj x
        map := fun {f g} h => eqToHom (congrArg
          (fun k : A.as.unop ⟶ T => (G.map k.op.toLoc).toFunctor.obj x)
          (Discrete.eq_of_hom (show (show ULift.{u + 1} (Discrete (A.as.unop ⟶ T)) from f).down ⟶
            (show ULift.{u + 1} (Discrete (A.as.unop ⟶ T)) from g).down from h)))
        map_id := fun _ => by simp
        map_comp := fun _ _ => by simp }
    have hmap₂_eqToHom : ∀ {B : LocallyDiscrete Scheme.{u}ᵒᵖ}
        {u v : (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ B} (h : u = v),
        (G.map₂ (eqToHom h)).toNatTrans.app x =
          eqToHom (congrArg (fun m : (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ B =>
            (G.map m).toFunctor.obj x) h) := by
      rintro B u _ rfl
      simp
    let q : Pseudofunctor.StrongTrans F G :=
      { app := fun A => Cat.Hom.ofFunctor (appF A)
        naturality := fun {A B} g => Cat.Hom.isoMk
          (NatIso.ofComponents
            (fun f => (Cat.Hom.toNatIso (G.mapComp (getHom f).op.toLoc g)).app x)
            (fun {f₁ f₂} h => by
              have heq : f₁ = f₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom
                (show (show ULift.{u + 1} (Discrete (A.as.unop ⟶ T)) from f₁).down ⟶
                  (show ULift.{u + 1} (Discrete (A.as.unop ⟶ T)) from f₂).down from h)))
              subst heq
              simp [appF]
              erw [Category.id_comp, Category.comp_id]))
        naturality_naturality := fun {A B} {f g} η => by
          have hfg : f = g := LocallyDiscrete.eq_of_hom η
          subst hfg
          have hη : η = 𝟙 f := Subsingleton.elim _ _
          subst hη
          simp
        naturality_id := fun A => by
          ext f
          let k : (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ A := (getHom f).op.toLoc
          have h1_mor : (G.mapComp k (𝟙 A)).hom ≫ G.map k ◁ (G.mapId A).hom =
              G.map₂ (ρ_ k).hom ≫ (ρ_ (G.map k)).inv := by
            rw [G.mapComp_id_right_hom, Category.assoc, Category.assoc,
              ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
            exact congrArg (G.map₂ (ρ_ k).hom ≫ ·) (Category.comp_id _)
          have h1 : (G.mapComp k (𝟙 A)).hom.toNatTrans.app x ≫
              (G.mapId A).hom.toNatTrans.app ((G.map k).toFunctor.obj x) =
              (G.map₂ (ρ_ k).hom).toNatTrans.app x ≫ 𝟙 _ :=
            congrArg (fun α => α.toNatTrans.app x) h1_mor
          have h2 : (G.map₂ (ρ_ k).hom).toNatTrans.app x =
              eqToHom (congrArg (fun m : (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ A =>
                (G.map m).toFunctor.obj x) (Category.comp_id k)) := by
            rw [Bicategory.Strict.rightUnitor_eqToIso]
            exact hmap₂_eqToHom (Category.comp_id k)
          refine Eq.trans h1 ?_
          rw [h2]
          simp [appF]
          rfl
        naturality_comp := fun {A B C} f g => by
          ext h
          let k : (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ A := (getHom h).op.toLoc
          have h1 := congrArg (fun α => α.toNatTrans.app x) (G.mapComp_assoc_right_hom k f g)
          have h2 : (G.map₂ (α_ k f g).inv).toNatTrans.app x =
              eqToHom (congrArg (fun m : (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ C =>
                (G.map m).toFunctor.obj x) (Category.assoc k f g).symm) := by
            rw [Bicategory.Strict.associator_eqToIso]
            exact hmap₂_eqToHom (Category.assoc k f g).symm
          simp [appF] at h1 ⊢
          erw [h1, h2]
          rfl }
    exact ⟨q, fun S f => ⟨Iso.refl _⟩⟩
  -- Step 2: If a field point pulls back into V along a morphism of field spectra, it lies in V.
  have hmem_of_pullback : ∀ (S : Scheme.{u}), IsSpecOfField S →
      ∀ (x : Y.toSchPseudofunctor.obj ⟨op S⟩) (L : Scheme.{u}), IsSpecOfField L →
      ∀ (b : L ⟶ S),
        V.objects.prop ⟨op L⟩ ((Y.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj x) →
        V.objects.prop ⟨op S⟩ x := by
    intro S ⟨K, hK, ⟨eS⟩⟩ x L ⟨KL, hKL, ⟨eL⟩⟩ b hb
    let xK : Y.toSchPseudofunctor.obj ⟨op (Spec K)⟩ :=
      (Y.toSchPseudofunctor.map eS.inv.op.toLoc).toFunctor.obj x
    obtain ⟨q, hq⟩ := hyoneda (Spec K) xK
    obtain ⟨_, _, hrep⟩ := hci
    obtain ⟨R, hR⟩ := hrep (Spec K) q
    have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
    let g_id : yoneda.obj (Spec K) ⟶ yoneda.obj (Spec K) := 𝟙 _
    let Z : Scheme.{u} := hrepBase.pullback g_id
    let i : Z ⟶ Spec K := hrepBase.snd g_id
    have hpb : IsPullback (hrepBase.fst g_id) (yoneda.map i) R.toBase g_id :=
      hrepBase.isPullback g_id
    have hi : AlgebraicGeometry.IsClosedImmersion i :=
      hR.property g_id (hrepBase.fst g_id) i hpb
    have : IsIso (hrepBase.fst g_id) := hpb.isIso_fst_of_isIso
    let e : yoneda.obj Z ≅ R.space := asIso (hrepBase.fst g_id)
    have he : e.hom ≫ R.toBase = yoneda.map i := by
      simpa [e, g_id] using hpb.w
    have hsurj : Surjective i := by
      have hV_bK : V.objects.prop ⟨op L⟩ ((q.app ⟨op L⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ Spec K)) from ⟨⟨b ≫ eS.hom⟩⟩)) := by
        obtain ⟨iso_q⟩ := hq L (b ≫ eS.hom)
        let iso1 := (Cat.Hom.toNatIso
          (Y.toSchPseudofunctor.mapComp' eS.inv.op.toLoc (b ≫ eS.hom).op.toLoc b.op.toLoc
            (by
              change ((b ≫ eS.hom) ≫ eS.inv).op.toLoc = b.op.toLoc
              rw [Category.assoc, eS.hom_inv_id, Category.comp_id]))).app x
        have := hiso.isClosedUnderIsomorphisms ⟨op L⟩
        exact (P.prop ⟨op L⟩).prop_of_iso (iso1 ≪≫ iso_q.symm) hb
      let c : Limits.CategoricalPullback (P.ι.app ⟨op L⟩).toFunctor (q.app ⟨op L⟩).toFunctor :=
        { fst := ⟨(q.app ⟨op L⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (L ⟶ Spec K)) from ⟨⟨b ≫ eS.hom⟩⟩), hV_bK⟩
          snd := show ULift.{u + 1} (Discrete (L ⟶ Spec K)) from ⟨⟨b ≫ eS.hom⟩⟩
          iso := Iso.refl _ }
      have := R.isEquivalence (op L)
      let x_obj := (R.equiv (op L)).objPreimage c
      let α : (R.equiv (op L)).obj x_obj ≅ c := (R.equiv (op L)).objObjPreimageIso c
      let x_pt : R.space.obj (op L) := pt R.space x_obj
      have hx : R.toBase.app (op L) x_pt = b ≫ eS.hom := hom_eq (yoneda.obj (Spec K)) α.hom.snd
      let z_map : L ⟶ Z := e.inv.app (op L) x_pt
      have hz : z_map ≫ i = b ≫ eS.hom := by
        calc z_map ≫ i
          _ = (yoneda.map i).app (op L) z_map := rfl
          _ = (e.hom ≫ R.toBase).app (op L) (e.inv.app (op L) x_pt) := by rw [← he]
          _ = R.toBase.app (op L) ((e.inv ≫ e.hom).app (op L) x_pt) := rfl
          _ = R.toBase.app (op L) x_pt := by simp
          _ = b ≫ eS.hom := hx
      refine ⟨fun u => ?_⟩
      let ptKL : PrimeSpectrum KL :=
        ⟨⊥, ⟨by
          intro htop
          have h1 : (1 : KL) ∈ (⊥ : Ideal KL) := htop ▸ Submodule.mem_top
          exact hKL.exists_pair_ne.elim fun a ⟨b, hab⟩ => hab (by
            have h10 : (1 : KL) = 0 := Ideal.mem_bot.mp h1
            calc a = a * 1 := (mul_one a).symm
              _ = a * 0 := by rw [h10]
              _ = 0 := mul_zero a
              _ = b * 0 := (mul_zero b).symm
              _ = b * 1 := by rw [h10]
              _ = b := mul_one b),
         fun {a b} hab => by
          have hab0 : a * b = 0 := Ideal.mem_bot.mp hab
          by_cases ha : a = 0
          · exact Or.inl (Ideal.mem_bot.mpr ha)
          · obtain ⟨c, hc⟩ := hKL.mul_inv_cancel ha
            right
            refine Ideal.mem_bot.mpr ?_
            calc b = 1 * b := (one_mul b).symm
              _ = (a * c) * b := by rw [hc]
              _ = c * (a * b) := by rw [mul_comm a c, mul_assoc]
              _ = c * 0 := by rw [hab0]
              _ = 0 := mul_zero c⟩⟩
      let l : L := eL.inv ptKL
      refine ⟨z_map l, ?_⟩
      have hsub : Subsingleton (Spec K) := ⟨fun p q => PrimeSpectrum.ext (by
        ext a
        have hbot : ∀ (r : PrimeSpectrum K) (x : K), x ∈ r.asIdeal ↔ x = 0 := fun r x =>
          ⟨fun hx => by
            by_contra h0
            obtain ⟨y, hy⟩ := hK.mul_inv_cancel h0
            exact r.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem r.asIdeal hx
              ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩),
           fun hx => hx ▸ r.asIdeal.zero_mem⟩
        rw [hbot p, hbot q])⟩
      exact Subsingleton.elim _ _
    have hred_K : _root_.IsReduced K := by
      have : IsDomain K := hK.isDomain
      infer_instance
    have hred_SpecK : IsReduced (Spec K) := inferInstance
    have hi_iso : IsIso i := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective i
    let g_T : Spec K ⟶ Z := 𝟙 (Spec K) ≫ inv i
    let x_T : R.space.obj (op (Spec K)) := e.hom.app (op (Spec K)) g_T
    let c_T := (R.equiv (op (Spec K))).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec K)))) from ⟨⟨x_T⟩⟩)
    have hpt : pt (yoneda.obj (Spec K)) c_T.snd = 𝟙 (Spec K) := by
      change R.toBase.app (op (Spec K)) (e.hom.app (op (Spec K)) g_T) = 𝟙 (Spec K)
      change (e.hom ≫ R.toBase).app (op (Spec K)) g_T = 𝟙 (Spec K)
      rw [he]
      change g_T ≫ i = 𝟙 (Spec K)
      simp [g_T]
    have hc_eq : c_T.snd =
        (show ULift.{u + 1} (Discrete (Spec K ⟶ Spec K)) from ⟨⟨𝟙 (Spec K)⟩⟩) := by
      change (show ULift.{u + 1} (Discrete ((yoneda.obj (Spec K)).obj (op (Spec K)))) from c_T.snd) =
        _
      exact ULift.ext (Discrete.ext hpt)
    have hV_q1 : V.objects.prop ⟨op (Spec K)⟩ ((q.app ⟨op (Spec K)⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec K ⟶ Spec K)) from ⟨⟨𝟙 (Spec K)⟩⟩)) := by
      rw [← hc_eq]
      have := hiso.isClosedUnderIsomorphisms ⟨op (Spec K)⟩
      exact (P.prop ⟨op (Spec K)⟩).prop_of_iso c_T.iso c_T.fst.property
    obtain ⟨iso_q1⟩ := hq (Spec K) (𝟙 (Spec K))
    have hV_xK : V.objects.prop ⟨op (Spec K)⟩ xK := by
      have := hiso.isClosedUnderIsomorphisms ⟨op (Spec K)⟩
      let iso_id := (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op (Spec K)⟩)).app xK
      exact (P.prop ⟨op (Spec K)⟩).prop_of_iso (iso_q1 ≪≫ iso_id) hV_q1
    have hV_pull : V.objects.prop ⟨op S⟩ ((Y.toSchPseudofunctor.map eS.hom.op.toLoc).toFunctor.obj xK) :=
      P.map_obj hV_xK eS.hom.op.toLoc
    have := hiso.isClosedUnderIsomorphisms ⟨op S⟩
    let iso_back := (Cat.Hom.toNatIso
      (Y.toSchPseudofunctor.mapComp' eS.inv.op.toLoc eS.hom.op.toLoc
        (𝟙 (⟨op S⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))
        (by
          change (eS.hom ≫ eS.inv).op.toLoc = (𝟙 S).op.toLoc
          rw [eS.hom_inv_id]))).app x
    let iso_idS := (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op S⟩)).app x
    exact (P.prop ⟨op S⟩).prop_of_iso (iso_back.symm ≪≫ iso_idS) hV_pull
  -- Step 3: Well-defined predicate on StackPoints Y testing membership in V.
  let inV : StackPoints Y → Prop :=
    Quot.lift (fun a => V.objects.prop ⟨op a.S⟩ a.x) (by
      rintro a b ⟨L, hL, fa, fb, ⟨iso_ab⟩⟩
      apply propext
      constructor
      · intro ha
        have haL := P.map_obj ha fa.op.toLoc
        have := hiso.isClosedUnderIsomorphisms ⟨op L⟩
        have hbL := (P.prop ⟨op L⟩).prop_of_iso iso_ab haL
        exact hmem_of_pullback b.S b.isSpecOfField b.x L hL fb hbL
      · intro hb
        have hbL := P.map_obj hb fb.op.toLoc
        have := hiso.isClosedUnderIsomorphisms ⟨op L⟩
        have haL := (P.prop ⟨op L⟩).prop_of_iso iso_ab.symm hbL
        exact hmem_of_pullback a.S a.isSpecOfField a.x L hL fa haL)
  -- Step 4: Check closedness on every scheme test map.
  change @IsClosed _ (StackPoints.instTopologicalSpace Y) (Set.range V.pointsMap)
  rw [StackPoints.instTopologicalSpace, isClosed_iSup_iff]
  intro U
  rw [isClosed_iSup_iff]
  intro p
  rw [isClosed_coinduced]
  obtain ⟨_, _, hrep⟩ := hci
  obtain ⟨R, hR⟩ := hrep U p
  have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
  let g_id : yoneda.obj U ⟶ yoneda.obj U := 𝟙 _
  let Z : Scheme.{u} := hrepBase.pullback g_id
  let i : Z ⟶ U := hrepBase.snd g_id
  have hpb : IsPullback (hrepBase.fst g_id) (yoneda.map i) R.toBase g_id :=
    hrepBase.isPullback g_id
  have hi : AlgebraicGeometry.IsClosedImmersion i :=
    hR.property g_id (hrepBase.fst g_id) i hpb
  have : IsIso (hrepBase.fst g_id) := hpb.isIso_fst_of_isIso
  let e : yoneda.obj Z ≅ R.space := asIso (hrepBase.fst g_id)
  have he : e.hom ≫ R.toBase = yoneda.map i := by
    simpa [e, g_id] using hpb.w
  have hpre : StackPoints.ofScheme p ⁻¹' Set.range V.pointsMap = Set.range i := by
    ext u
    constructor
    · rintro ⟨w, hw⟩
      have h_inV_w : inV (V.pointsMap w) := by
        refine Quot.inductionOn w fun a => ?_
        exact a.x.property
      have h_inV_u : inV (StackPoints.ofScheme p u) := hw ▸ h_inV_w
      let S : Scheme.{u} := Spec (U.residueField u)
      let f : S ⟶ U := U.fromSpecResidueField u
      have hv_raw : V.objects.prop ⟨op S⟩ ((Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((p.app ⟨op U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) := h_inV_u
      let nat_f := (Cat.Hom.toNatIso (p.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
      have hv : V.objects.prop ⟨op S⟩ ((p.app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩)) := by
        have := hiso.isClosedUnderIsomorphisms ⟨op S⟩
        have hcomp : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) =
            (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩) :=
          ULift.ext (Discrete.ext (by change f ≫ 𝟙 U = f; simp))
        rw [← hcomp]
        exact (P.prop ⟨op S⟩).prop_of_iso nat_f.symm hv_raw
      let c : Limits.CategoricalPullback (P.ι.app ⟨op S⟩).toFunctor (p.app ⟨op S⟩).toFunctor :=
        { fst := ⟨(p.app ⟨op S⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩), hv⟩
          snd := show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩
          iso := Iso.refl _ }
      have := R.isEquivalence (op S)
      let x_obj := (R.equiv (op S)).objPreimage c
      let α : (R.equiv (op S)).obj x_obj ≅ c := (R.equiv (op S)).objObjPreimageIso c
      let x_pt : R.space.obj (op S) := pt R.space x_obj
      have hx : R.toBase.app (op S) x_pt = f := hom_eq (yoneda.obj U) α.hom.snd
      let z_map : S ⟶ Z := e.inv.app (op S) x_pt
      have hz : z_map ≫ i = f := by
        calc z_map ≫ i
          _ = (yoneda.map i).app (op S) z_map := rfl
          _ = (e.hom ≫ R.toBase).app (op S) (e.inv.app (op S) x_pt) := by rw [← he]
          _ = R.toBase.app (op S) ((e.inv ≫ e.hom).app (op S) x_pt) := rfl
          _ = R.toBase.app (op S) x_pt := by simp
          _ = f := hx
      have hu : u ∈ Set.range f := by
        rw [U.range_fromSpecResidueField u]
        exact Set.mem_singleton u
      obtain ⟨s, hs⟩ := hu
      refine ⟨z_map s, ?_⟩
      have : (z_map ≫ i) s = u := by rw [hz]; exact hs
      simpa [Scheme.Hom.comp_apply] using this
    · rintro ⟨z, rfl⟩
      let L : Scheme.{u} := Spec (Z.residueField z)
      have hL : IsSpecOfField L := ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let f_z : L ⟶ Z := Z.fromSpecResidueField z
      let x_L : R.space.obj (op L) := e.hom.app (op L) f_z
      let c_L := (R.equiv (op L)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨x_L⟩⟩)
      have hpt : pt (yoneda.obj U) c_L.snd = f_z ≫ i := by
        change R.toBase.app (op L) (e.hom.app (op L) f_z) = f_z ≫ i
        change (e.hom ≫ R.toBase).app (op L) f_z = f_z ≫ i
        rw [he]
        rfl
      have hc_eq : c_L.snd =
          (show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨f_z ≫ i⟩⟩) := by
        change (show ULift.{u + 1} (Discrete ((yoneda.obj U).obj (op L))) from c_L.snd) = _
        exact ULift.ext (Discrete.ext hpt)
      refine ⟨Quot.mk _ ⟨L, hL, c_L.fst⟩, ?_⟩
      let S_u : Scheme.{u} := Spec (U.residueField (i z))
      let j : L ⟶ S_u := Spec.map (i.residueFieldMap z)
      have hj : j ≫ U.fromSpecResidueField (i z) = f_z ≫ i :=
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField i z
      symm
      refine Quot.sound ⟨L, hL, j, 𝟙 L, ⟨?_⟩⟩
      let iso1 := (Cat.Hom.toNatIso
        (Y.toSchPseudofunctor.mapComp' (U.fromSpecResidueField (i z)).op.toLoc j.op.toLoc
          (f_z ≫ i).op.toLoc
          (by
            change (j ≫ U.fromSpecResidueField (i z)).op.toLoc = (f_z ≫ i).op.toLoc
            rw [hj]))).app
        ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
      let iso2 := (Cat.Hom.toNatIso (p.naturality (f_z ≫ i).op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
      have hcompL : ((schemeStack U).toSchPseudofunctor.map (f_z ≫ i).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) = c_L.snd := by
        rw [hc_eq]
        exact ULift.ext (Discrete.ext (by change (f_z ≫ i) ≫ 𝟙 U = f_z ≫ i; simp))
      let iso3 : (p.app ⟨op L⟩).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map (f_z ≫ i).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
          (p.app ⟨op L⟩).toFunctor.obj c_L.snd :=
        eqToIso (congrArg (p.app ⟨op L⟩).toFunctor.obj hcompL)
      let iso4 := c_L.iso.symm
      let iso5 := (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op L⟩)).symm.app c_L.fst.obj
      exact iso1.symm ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫ iso5
  rw [hpre]
  exact ((AlgebraicGeometry.isClosedImmersion_iff i).mp hi).2.isClosed_range

end HodgeAtoms.Stack
