module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a closed immersion `i : F ⟶ X` of stacks in groupoids, the map on point spaces
`stackPointsMap i` is a topological embedding: it is continuous (scheme test maps of `F`
compose with `i`), injective (`i` is fibrewise fully faithful), and a closed map (for any
closed `C ⊆ |F|` and any scheme test map `p : h_U ⟶ X`, the 2-fibre product `F ×_X h_U`
is represented by a closed immersion of schemes `j : Z ⟶ U` with a 2-Yoneda map
`q : h_Z ⟶ F`, and `(ofScheme p)⁻¹(stackPointsMap i '' C) = j '' ((ofScheme q)⁻¹ C)` via
field-point saturation of the saturated image of `i`, which is closed in `U` since `j` is
a closed immersion). This is the closed-substack embedding
`ClosedSubstack.pointsMap_embedding` transported to a general closed immersion. -/
theorem stackPointsMap_isEmbedding_of_isClosedImmersion {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hi : IsClosedImmersion i) :
    @Topology.IsEmbedding _ _ (dmFiniteTypeProperStacks.pointsTopology F)
      (dmFiniteTypeProperStacks.pointsTopology X) (stackPointsMap i) := by
  let _ : TopologicalSpace (StackPoints F) := StackPoints.instTopologicalSpace F
  let _ : TopologicalSpace (StackPoints X) := StackPoints.instTopologicalSpace X
  let f : StackPoints F → StackPoints X := stackPointsMap i
  have hIsoP : (saturatedImage i).IsClosedUnderIsomorphisms :=
    ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
  have hResP : (saturatedImage i).IsClosedUnderMapObj := by
    refine ⟨fun {S T} {M} hM φ => ?_⟩
    rw [saturatedImage_prop] at hM ⊢
    obtain ⟨x, ⟨e⟩⟩ := hM
    exact ⟨(F.toSchPseudofunctor.map φ).toFunctor.obj x,
      ⟨i.naturalityObjIso φ x ≪≫ (X.toSchPseudofunctor.map φ).toFunctor.mapIso e⟩⟩
  have hCI : IsClosedImmersion i := hi
  have hinj : Function.Injective f := by
    apply stackPointsMap_injective_of_fullyFaithful
    intro U
    haveI := (isClosedImmersion_fibrewise_fullyFaithful i hi U).2
    haveI := (isClosedImmersion_fibrewise_fullyFaithful i hi U).1
    exact { preimage := fun g => ((i.app ⟨op U⟩).toFunctor).preimage g }
  -- Step 1: continuity of `f`
  have hcomp : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) F) (s : U),
      f (StackPoints.ofScheme p s) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p i) s :=
    fun U p s => stackPointsMap_ofScheme_comp p i s
  have hcont : Continuous f := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    rw [continuous_coinduced_dom]
    have hfun : f ∘ StackPoints.ofScheme p =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p i) :=
      funext (hcomp U p)
    rw [hfun]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp p i)
        continuous_coinduced_rng)
  -- Step 2: 2-Yoneda map `h_S ⟶ X` for any stack `X` and object `x ∈ X(S)`
  have hYoneda : ∀ (X : StackInGroupoids.{u}) (S : Scheme.{u})
      (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ t : StackInGroupoids.Hom (schemeStack S) X,
        ∀ (T : Scheme.{u}) (g : T ⟶ S),
          ((t.app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ S)) from ⟨⟨g⟩⟩)) =
            (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x := by
    intro X S x
    let F := X.toSchPseudofunctor
    let tApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        ((schemeStack S).toSchPseudofunctor.obj b) ⥤ (F.obj b) :=
      { obj := fun u => (F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x
        map := fun {u v} φ => eqToHom (by rw [hom_eq (yoneda.obj S) φ])
        map_id := fun _ => by simp
        map_comp := fun _ _ => by simp }
    let t : (schemeStack S).toSchPseudofunctor.StrongTrans F :=
      { app := fun b => (tApp b).toCatHom
        naturality := fun {a b} k =>
          Cat.Hom.isoMk (NatIso.ofComponents
            (fun u =>
              (Cat.Hom.toNatIso (F.mapComp (pt (yoneda.obj S) u).op.toLoc k)).app x)
            (fun {u v} φ => by
              have hEq : pt (yoneda.obj S) u = pt (yoneda.obj S) v := hom_eq (yoneda.obj S) φ
              have huv : u = v := pt_injective hEq
              subst huv
              have hφ : φ = 𝟙 u := by
                rcases φ with ⟨⟨_⟩⟩
                rfl
              rw [hφ]
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]))
        naturality_naturality := fun {a b f₁ f₂} α => by
          obtain rfl : f₁ = f₂ := LocallyDiscrete.eq_of_hom α
          obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
          apply Cat.Hom₂.ext
          ext u
          simp [tApp]
        naturality_id := fun a => by
          apply Cat.Hom₂.ext
          ext u
          have h := congrArg (fun m => m.toNatTrans.app x)
            (F.map₂_right_unitor (pt (yoneda.obj S) u).op.toLoc)
          simp [tApp, Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
          exact h.symm
        naturality_comp := fun {a b d} f₁ f₂ => by
          apply Cat.Hom₂.ext
          ext u
          have h := congrArg (fun m => m.toNatTrans.app x)
            (F.map₂_associator (pt (yoneda.obj S) u).op.toLoc f₁ f₂)
          simp [tApp, Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
          have hmul :
              (eqToHom (by rw [Category.assoc]) :
                (F.map (((pt (yoneda.obj S) u).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj x ⟶
                  (F.map ((pt (yoneda.obj S) u).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj x) ≫
                ((F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x ≫
                  (F.mapComp f₁ f₂).hom.toNatTrans.app
                    ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x)) =
              (F.mapComp ((pt (yoneda.obj S) u).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app x ≫
                (F.map f₂).toFunctor.map
                  ((F.mapComp (pt (yoneda.obj S) u).op.toLoc f₁).hom.toNatTrans.app x) := by
            rw [h]
            simp only [Category.assoc]
            have hinv1 : (F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app x ≫
                (F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            have hinv2 : (F.mapComp f₁ f₂).inv.toNatTrans.app
                  ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x) ≫
                (F.mapComp f₁ f₂).hom.toNatTrans.app
                  ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x) = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            rw [← Category.assoc ((F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app x),
              hinv1, Category.id_comp, hinv2]
            erw [Category.comp_id]
          change (F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x ≫
              (F.mapComp f₁ f₂).hom.toNatTrans.app
                ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x) =
            (eqToHom (by rw [Category.assoc]) :
              (F.map ((pt (yoneda.obj S) u).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj x ⟶
                (F.map (((pt (yoneda.obj S) u).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj x) ≫
              ((F.mapComp ((pt (yoneda.obj S) u).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app x ≫
                (F.map f₂).toFunctor.map
                  ((F.mapComp (pt (yoneda.obj S) u).op.toLoc f₁).hom.toNatTrans.app x))
          rw [← hmul, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
    exact ⟨t, fun _ _ => rfl⟩
  -- Step 3: closed immersion into `Spec` of a field with nonempty source is an isomorphism
  have hClosedSpecIso : ∀ {Z S : Scheme.{u}} (j : Z ⟶ S) [AlgebraicGeometry.IsClosedImmersion j],
      IsSpecOfField S → Nonempty Z → IsIso j := by
    intro Z S j hj hS hZ
    rcases hS with ⟨R, hR, ⟨eS⟩⟩
    let _ : Field R := hR.toField
    have hj' : AlgebraicGeometry.IsClosedImmersion (j ≫ eS.hom) := inferInstance
    obtain ⟨I, eZ, hfac⟩ := AlgebraicGeometry.IsClosedImmersion.Spec_iff.mp hj'
    have hI_ne_top : I ≠ ⊤ := by
      intro hItop
      rcases hZ with ⟨z⟩
      have hsub : Subsingleton (R ⧸ I) := by
        rw [hItop]
        infer_instance
      have p := eZ.hom z
      exact p.isPrime.ne_top (Subsingleton.elim _ _)
    have hI_bot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI_ne_top
    subst hI_bot
    have hqIso : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R))) := by
      let eqv : R ≃+* R ⧸ (⊥ : Ideal R) := (RingEquiv.quotientBot R).symm
      have heqv : CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R)) =
          (eqv.toCommRingCatIso).hom := by
        ext r
        rfl
      rw [heqv]
      infer_instance
    have hcompIso : IsIso (j ≫ eS.hom) := by
      rw [hfac]
      infer_instance
    have hj_eq : j = (j ≫ eS.hom) ≫ eS.inv := by simp
    rw [hj_eq]
    infer_instance
  -- Step 4: unpacking the closed-immersion pullback along any `p : h_U ⟶ X`
  have hPullback : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X),
      ∃ (Z : Scheme.{u}) (j : Z ⟶ U) (_ : AlgebraicGeometry.IsClosedImmersion j)
        (R : SpaceRep i p) (e : yoneda.obj Z ≅ R.space),
        e.hom ≫ R.toBase = yoneda.map j := by
    intro U p
    obtain ⟨R, hR⟩ := hCI.2.2 U p
    let Z : Scheme.{u} := hR.1.pullback (𝟙 (yoneda.obj U))
    let fst : yoneda.obj Z ⟶ R.space := hR.1.fst (𝟙 (yoneda.obj U))
    let j : Z ⟶ U := hR.1.snd (𝟙 (yoneda.obj U))
    have hpb : IsPullback fst (yoneda.map j) R.toBase (𝟙 (yoneda.obj U)) :=
      hR.1.isPullback (𝟙 (yoneda.obj U))
    have hj : AlgebraicGeometry.IsClosedImmersion j :=
      hR.2 (𝟙 (yoneda.obj U)) fst j hpb
    have hfstIso : IsIso fst := hpb.isIso_fst_of_isIso inferInstance
    refine ⟨Z, j, hj, R, asIso fst, ?_⟩
    exact hpb.w.trans (Category.comp_id _)
  -- Helper: any `IsSpecOfField` scheme is nonempty
  have hSpecNonempty : ∀ {L : Scheme.{u}}, IsSpecOfField L → Nonempty L := by
    rintro L ⟨R, hR, ⟨eL⟩⟩
    let _ : Field R := hR.toField
    exact ⟨eL.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
  -- Step 5: field-point saturation of the saturated image of `i`
  have hSatStep : ∀ (S L : Scheme.{u}) (_hS : IsSpecOfField S) (_hL : IsSpecOfField L)
      (a : L ⟶ S) (y : X.toSchPseudofunctor.obj ⟨op S⟩),
      (saturatedImage i).prop ⟨op L⟩ ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) →
        (saturatedImage i).prop ⟨op S⟩ y := by
    intro S L hS hL a y hyL
    rw [saturatedImage_prop] at hyL ⊢
    obtain ⟨xL, ⟨eL⟩⟩ := hyL
    obtain ⟨t, ht⟩ := hYoneda X S y
    obtain ⟨Z, j, hj, R, e, he⟩ := hPullback S t
    have hEquivL : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
    let cL : CategoricalPullback (i.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
      ⟨xL, (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨a⟩⟩),
        eL ≪≫ eqToIso (ht L a).symm⟩
    let wL := (R.equiv (op L)).asEquivalence.inverse.obj cL
    let a' : L ⟶ Z := (e.inv.app (op L)) (pt R.space wL)
    have hNonemptyZ : Nonempty Z := (hSpecNonempty hL).map a'
    have hjIso : IsIso j := hClosedSpecIso j hS hNonemptyZ
    let wS : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op S⟩ :=
      ⟨⟨(e.hom.app (op S)) (inv j)⟩⟩
    let cS := (R.equiv (op S)).obj wS
    have hcS_snd : pt (yoneda.obj S) cS.snd = 𝟙 S := by
      have h1 : pt (yoneda.obj S) cS.snd = (R.toBase.app (op S)) ((e.hom.app (op S)) (inv j)) := rfl
      have h2 : (R.toBase.app (op S)) ((e.hom.app (op S)) (inv j)) =
          ((e.hom ≫ R.toBase).app (op S)) (inv j) := rfl
      rw [h1, h2, he]
      exact IsIso.inv_hom_id j
    have hcS_snd_eq : cS.snd = (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) :=
      pt_injective hcS_snd
    have iso1 : (i.app ⟨op S⟩).toFunctor.obj cS.fst ≅ (t.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) :=
      cS.iso ≪≫ eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hcS_snd_eq)
    have iso2 : (t.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) ≅
        (X.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj y :=
      eqToIso (ht S (𝟙 S))
    have iso3 : (X.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj y ≅ y :=
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op S⟩)).app y
    exact ⟨cS.fst, ⟨iso1 ≪≫ iso2 ≪≫ iso3⟩⟩
  have hSat : ∀ (a b : StackFieldPoint X.toSchPseudofunctor),
      (show StackPoints X from Quot.mk _ a) = Quot.mk _ b →
        (saturatedImage i).prop ⟨op b.S⟩ b.x → (saturatedImage i).prop ⟨op a.S⟩ a.x := by
    let pred : StackPoints X → Prop :=
      Quot.lift (fun a => (saturatedImage i).prop ⟨op a.S⟩ a.x) (by
        rintro a b ⟨L, hL, u, v, ⟨iso⟩⟩
        apply propext
        constructor
        · intro ha
          have hu : (saturatedImage i).prop ⟨op L⟩
              ((X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj a.x) :=
            hResP.map_obj ha u.op.toLoc
          have hv : (saturatedImage i).prop ⟨op L⟩
              ((X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj b.x) :=
            (hIsoP.isClosedUnderIsomorphisms ⟨op L⟩).of_iso iso hu
          exact hSatStep b.S L b.isSpecOfField hL v b.x hv
        · intro hb
          have hv : (saturatedImage i).prop ⟨op L⟩
              ((X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj b.x) :=
            hResP.map_obj hb v.op.toLoc
          have hu : (saturatedImage i).prop ⟨op L⟩
              ((X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj a.x) :=
            (hIsoP.isClosedUnderIsomorphisms ⟨op L⟩).of_iso iso.symm hv
          exact hSatStep a.S L a.isSpecOfField hL u a.x hu)
    intro a b hab hb
    have hEq : pred (Quot.mk _ a) = pred (Quot.mk _ b) := congrArg pred hab
    exact hEq.mpr hb
  -- Step 6: `f` is a closed map
  have hclosed : IsClosedMap f := by
    intro C hC
    rw [← isOpen_compl_iff]
    rw [isOpen_iSup_iff]
    intro U
    rw [isOpen_iSup_iff]
    intro p
    rw [isOpen_coinduced, Set.preimage_compl, isOpen_compl_iff]
    obtain ⟨Z, j, hj, R, e, he⟩ := hPullback U p
    let cZ := (R.equiv (op Z)).obj ⟨⟨(e.hom.app (op Z)) (𝟙 Z)⟩⟩
    let xZ : F.toSchPseudofunctor.obj ⟨op Z⟩ := cZ.fst
    have hcZ_snd : pt (yoneda.obj U) cZ.snd = j := by
      have h1 : pt (yoneda.obj U) cZ.snd = (R.toBase.app (op Z)) ((e.hom.app (op Z)) (𝟙 Z)) := rfl
      have h2 : (R.toBase.app (op Z)) ((e.hom.app (op Z)) (𝟙 Z)) =
          ((e.hom ≫ R.toBase).app (op Z)) (𝟙 Z) := rfl
      rw [h1, h2, he]
      exact Category.id_comp j
    have hcZ_snd_eq : cZ.snd = (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨j⟩⟩) :=
      pt_injective hcZ_snd
    have hα : (i.app ⟨op Z⟩).toFunctor.obj xZ ≅ (p.app ⟨op Z⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨j⟩⟩) :=
      cZ.iso ≪≫ eqToIso (congrArg (p.app ⟨op Z⟩).toFunctor.obj hcZ_snd_eq)
    obtain ⟨q, hq⟩ := hYoneda F Z xZ
    -- Compatibility on points: `f (ofScheme q z) = ofScheme p (j z)`
    have hpt : ∀ z : Z, f (StackPoints.ofScheme q z) = StackPoints.ofScheme p (j z) := by
      intro z
      let Kz : Scheme.{u} := Spec (Z.residueField z)
      let cz : Kz ⟶ Z := Z.fromSpecResidueField z
      let r : Kz ⟶ Spec (U.residueField (j z)) := Spec.map (j.residueFieldMap z)
      have hr : r ≫ U.fromSpecResidueField (j z) = cz ≫ j :=
        j.SpecMap_residueFieldMap_fromSpecResidueField z
      have hqId : (q.app ⟨op Z⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩) =
          (F.toSchPseudofunctor.map (𝟙 Z).op.toLoc).toFunctor.obj xZ :=
        hq Z (𝟙 Z)
      let XF := X.toSchPseudofunctor
      have i1 : (XF.map (𝟙 Kz).op.toLoc).toFunctor.obj
            ((XF.map cz.op.toLoc).toFunctor.obj
              ((i.app ⟨op Z⟩).toFunctor.obj
                ((q.app ⟨op Z⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩)))) ≅
          (XF.map cz.op.toLoc).toFunctor.obj
            ((i.app ⟨op Z⟩).toFunctor.obj
              ((q.app ⟨op Z⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩))) :=
        (Cat.Hom.toNatIso (XF.mapId ⟨op Kz⟩)).app _
      have i2 : (XF.map cz.op.toLoc).toFunctor.obj
            ((i.app ⟨op Z⟩).toFunctor.obj
              ((q.app ⟨op Z⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩))) ≅
          (XF.map cz.op.toLoc).toFunctor.obj
            ((i.app ⟨op Z⟩).toFunctor.obj xZ) :=
        (XF.map cz.op.toLoc).toFunctor.mapIso
          ((i.app ⟨op Z⟩).toFunctor.mapIso
            (eqToIso hqId ≪≫ (Cat.Hom.toNatIso (F.toSchPseudofunctor.mapId ⟨op Z⟩)).app xZ))
      have i3 : (XF.map cz.op.toLoc).toFunctor.obj
            ((i.app ⟨op Z⟩).toFunctor.obj xZ) ≅
          (XF.map cz.op.toLoc).toFunctor.obj
            ((p.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨j⟩⟩)) :=
        (XF.map cz.op.toLoc).toFunctor.mapIso hα
      have i4 : (XF.map cz.op.toLoc).toFunctor.obj
            ((p.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨j⟩⟩)) ≅
          (XF.map (cz ≫ j).op.toLoc).toFunctor.obj
            ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
        have hpNat : (p.app ⟨op Z⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨j⟩⟩) ≅
            (XF.map j.op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
          have hcomp_id : ((schemeStack U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) =
              (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨j⟩⟩) := by
            apply pt_injective
            exact Category.comp_id j
          exact eqToIso (congrArg (p.app ⟨op Z⟩).toFunctor.obj hcomp_id.symm) ≪≫
            (Cat.Hom.toNatIso (p.naturality j.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
        exact (XF.map cz.op.toLoc).toFunctor.mapIso hpNat ≪≫
          ((Cat.Hom.toNatIso (XF.mapComp j.op.toLoc cz.op.toLoc)).app _).symm
      have i5 : (XF.map (cz ≫ j).op.toLoc).toFunctor.obj
            ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
          (XF.map r.op.toLoc).toFunctor.obj
            ((XF.map (U.fromSpecResidueField (j z)).op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
        eqToIso (congrArg (fun m : Kz ⟶ U => (XF.map m.op.toLoc).toFunctor.obj
            ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
            hr.symm) ≪≫
          (Cat.Hom.toNatIso (XF.mapComp (U.fromSpecResidueField (j z)).op.toLoc r.op.toLoc)).app _
      have hqi : f (StackPoints.ofScheme q z) = StackPoints.ofScheme (q.vcomp i) z :=
        stackPointsMap_ofScheme_comp q i z
      rw [hqi, StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Kz, ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 Kz, r, ⟨?_⟩⟩
      exact i1 ≪≫ i2 ≪≫ i3 ≪≫ i4 ≪≫ i5
    -- Equality of subsets of `U`: `(ofScheme p)⁻¹(f '' C) = j '' ((ofScheme q)⁻¹ C)`
    have hset : StackPoints.ofScheme p ⁻¹' (f '' C) = j '' (StackPoints.ofScheme q ⁻¹' C) := by
      ext u
      constructor
      · rintro ⟨v, hvC, hvu⟩
        obtain ⟨b, rfl⟩ := Quot.exists_rep v
        let Ku : Scheme.{u} := Spec (U.residueField u)
        let cu : Ku ⟶ U := U.fromSpecResidueField u
        have hKu : IsSpecOfField Ku :=
          ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let yU := (p.app ⟨op U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
        let yKu := (X.toSchPseudofunctor.map cu.op.toLoc).toFunctor.obj yU
        have hfb : f (Quot.mk _ b) =
            Quot.mk _ ⟨b.S, b.isSpecOfField, (i.app ⟨op b.S⟩).toFunctor.obj b.x⟩ :=
          stackPointsMap_mk i b.S b.isSpecOfField b.x
        have hyKu : (saturatedImage i).prop ⟨op Ku⟩ yKu :=
          hSat ⟨Ku, hKu, yKu⟩ ⟨b.S, b.isSpecOfField, (i.app ⟨op b.S⟩).toFunctor.obj b.x⟩
            (by rw [← hfb, hvu, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk])
            (by rw [saturatedImage_prop]; exact ⟨b.x, ⟨Iso.refl _⟩⟩)
        have hpNat_u : yKu ≅ (p.app ⟨op Ku⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Ku ⟶ U)) from ⟨⟨cu⟩⟩) := by
          have hcomp_id : ((schemeStack U).toSchPseudofunctor.map cu.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) =
              (show ULift.{u + 1} (Discrete (Ku ⟶ U)) from ⟨⟨cu⟩⟩) := by
            apply pt_injective
            exact Category.comp_id cu
          exact ((Cat.Hom.toNatIso (p.naturality cu.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).symm ≪≫
            eqToIso (congrArg (p.app ⟨op Ku⟩).toFunctor.obj hcomp_id)
        rw [saturatedImage_prop] at hyKu
        obtain ⟨xKu, ⟨eKu⟩⟩ := hyKu
        have hEquivKu : (R.equiv (op Ku)).IsEquivalence := R.isEquivalence (op Ku)
        let cKu : CategoricalPullback (i.app ⟨op Ku⟩).toFunctor (p.app ⟨op Ku⟩).toFunctor :=
          ⟨xKu, (show ULift.{u + 1} (Discrete (Ku ⟶ U)) from ⟨⟨cu⟩⟩), eKu ≪≫ hpNat_u⟩
        let wKu := (R.equiv (op Ku)).asEquivalence.inverse.obj cKu
        let uLift : Ku ⟶ Z := (e.inv.app (op Ku)) (pt R.space wKu)
        have huLift : uLift ≫ j = cu := by
          have h1 : uLift ≫ j = ((e.inv ≫ e.hom ≫ R.toBase).app (op Ku)) (pt R.space wKu) := by
            rw [he]
            rfl
          have h2 : ((e.inv ≫ e.hom ≫ R.toBase).app (op Ku)) (pt R.space wKu) =
              (R.toBase.app (op Ku)) (pt R.space wKu) := by
            rw [Iso.inv_hom_id_assoc]
          have h3 : (R.toBase.app (op Ku)) (pt R.space wKu) =
              pt (yoneda.obj U) ((R.equiv (op Ku)).obj wKu).snd := rfl
          have h4 : pt (yoneda.obj U) ((R.equiv (op Ku)).obj wKu).snd =
              pt (yoneda.obj U) cKu.snd :=
            hom_eq (yoneda.obj U) ((R.equiv (op Ku)).asEquivalence.counitIso.app cKu).hom.snd
          rw [h1, h2, h3, h4]
          rfl
        let pt0 : Ku := IsLocalRing.closedPoint (U.residueField u)
        let z : Z := uLift pt0
        have hjz : j z = u := by
          have h1 : j z = (uLift ≫ j) pt0 := rfl
          rw [h1, huLift]
          exact U.fromSpecResidueField_apply u pt0
        have hqz : StackPoints.ofScheme q z = Quot.mk _ b := by
          apply hinj
          rw [hpt z, hjz, ← hvu]
        exact ⟨z, by simpa [hqz] using hvC, hjz⟩
      · rintro ⟨z, hzC, rfl⟩
        exact ⟨StackPoints.ofScheme q z, hzC, hpt z⟩
    rw [hset]
    have hT : IsClosed (StackPoints.ofScheme q ⁻¹' C) := by
      rw [← isOpen_compl_iff, ← Set.preimage_compl, ← isOpen_coinduced]
      have hCopen : @IsOpen _ (StackPoints.instTopologicalSpace F) Cᶜ :=
        isOpen_compl_iff.mpr hC
      rw [isOpen_iSup_iff] at hCopen
      have hCopenZ := hCopen Z
      rw [isOpen_iSup_iff] at hCopenZ
      exact hCopenZ q
    exact hj.isClosedEmbedding.isClosedMap _ hT
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hcont hinj hclosed).isEmbedding

end HodgeAtoms.Stack
