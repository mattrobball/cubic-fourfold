module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On an étale presentation of the pullback, both projections compute the inverse image
of the image of any set of scheme points. -/
@[blueprint "stack_points_preimage_image_of_presentation"]
theorem StackPoints.preimage_image_of_presentation {X : StackInGroupoids.{u}}
    {U T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) X)
    (q : StackInGroupoids.Hom (schemeStack T) X) (R : SpaceRep t q)
    (π : EtalePresentation R.space) (V : Set U) :
    StackPoints.ofScheme q ⁻¹' (StackPoints.ofScheme t '' V) =
      (yoneda.preimage (π.a ≫ R.toBase)) ''
        ((yoneda.preimage (π.a ≫ R.toSource)) ⁻¹' V) := by
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hres : ∀ {S Y : Scheme.{u}}, IsSpecOfField S → ∀ f : S ⟶ Y,
      ∃ (y : Y) (k : S ⟶ Spec (Y.residueField y)), k ≫ Y.fromSpecResidueField y = f := by
    intro S Y hS f
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y (e.inv ≫ f)
    exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
  have hpullIso : ∀ {S₁ S₂ S₃ : Scheme.{u}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
      (x : X.toSchPseudofunctor.obj (.mk (op S₃))),
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
      (X.toSchPseudofunctor.map (f ≫ g).op.toLoc).toFunctor.obj x := fun f g x =>
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g.op.toLoc f.op.toLoc)).symm.app x
  have hschemeNat : ∀ {V S : Scheme.{u}} (q : StackInGroupoids.Hom (schemeStack V) X)
      (v : S ⟶ V),
      (X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((q.app (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) ≅
      (q.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ V)) from ⟨⟨v⟩⟩) := by
    intro V S q v
    refine (Cat.Hom.toNatIso (q.naturality v.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩) ≪≫
      (q.app (.mk (op S))).toFunctor.mapIso
        (eqToIso (congrArg (fun m : S ⟶ V => (show ULift.{u + 1} (Discrete (S ⟶ V)) from ⟨⟨m⟩⟩))
          (Category.comp_id v)))
  let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  let h : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
  have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
  have hpre : StackPoints.ofScheme q ⁻¹' (StackPoints.ofScheme t '' V) =
      g '' (h ⁻¹' V) := by
    ext y
    constructor
    · rintro ⟨u, huV, huEq⟩
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp huEq.symm
      let fi : L ⟶ T := i ≫ T.fromSpecResidueField y
      let fj : L ⟶ U := j ≫ U.fromSpecResidueField u
      have e' : (t.app (.mk (op L))).toFunctor.obj ⟨⟨fj⟩⟩ ≅
          (q.app (.mk (op L))).toFunctor.obj ⟨⟨fi⟩⟩ :=
        (hschemeNat t fj).symm ≪≫
          (hpullIso j (U.fromSpecResidueField u) _).symm ≪≫
          e.symm ≪≫
          hpullIso i (T.fromSpecResidueField y) _ ≪≫
          hschemeNat q fi
      let c : CategoricalPullback (t.app (.mk (op L))).toFunctor
          (q.app (.mk (op L))).toFunctor :=
        ⟨(show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨fj⟩⟩),
         (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨fi⟩⟩), e'⟩
      have : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
      let rObj := (R.equiv (op L)).asEquivalence.inverse.obj c
      let r : R.space.obj (op L) := pt R.space rObj
      let rc := (R.equiv (op L)).asEquivalence.counitIso.app c
      have hr_fst : R.toSource.app (op L) r = fj := hom_eq (yoneda.obj U) rc.hom.fst
      have hr_snd : R.toBase.app (op L) r = fi := hom_eq (yoneda.obj T) rc.hom.snd
      obtain ⟨W, w, wU, hpb⟩ := π.isEtaleAtlas.etale.1 (yonedaEquiv.symm r)
      have hwSurj : Surjective w := π.isEtaleAtlas.surjective.2 (yonedaEquiv.symm r) wU w hpb
      obtain ⟨l₀⟩ := (hfield hL).2
      obtain ⟨w₀, hw₀⟩ := hwSurj.1 l₀
      let uW : W ⟶ π.U := yoneda.preimage wU
      have huW_eq : yoneda.map uW = wU := yoneda.map_preimage _
      have hcondW : uW ≫ h = w ≫ fj := by
        apply Functor.map_injective yoneda
        calc yoneda.map (uW ≫ h) = wU ≫ π.a ≫ R.toSource := by
              rw [Functor.map_comp, huW_eq, hh_eq]
          _ = (wU ≫ π.a) ≫ R.toSource := by rw [Category.assoc]
          _ = (yoneda.map w ≫ yonedaEquiv.symm r) ≫ R.toSource := by rw [hpb.w]
          _ = yoneda.map w ≫ (yonedaEquiv.symm r ≫ R.toSource) := by rw [Category.assoc]
          _ = yoneda.map w ≫ yoneda.map fj := by
              congr 1
              apply yonedaEquiv.injective
              simpa [yonedaEquiv_comp, yonedaEquiv] using hr_fst
          _ = yoneda.map (w ≫ fj) := (Functor.map_comp _ _ _).symm
      have hcondT : uW ≫ g = w ≫ fi := by
        apply Functor.map_injective yoneda
        calc yoneda.map (uW ≫ g) = wU ≫ π.a ≫ R.toBase := by
              rw [Functor.map_comp, huW_eq, hg_eq]
          _ = (wU ≫ π.a) ≫ R.toBase := by rw [Category.assoc]
          _ = (yoneda.map w ≫ yonedaEquiv.symm r) ≫ R.toBase := by rw [hpb.w]
          _ = yoneda.map w ≫ (yonedaEquiv.symm r ≫ R.toBase) := by rw [Category.assoc]
          _ = yoneda.map w ≫ yoneda.map fi := by
              congr 1
              apply yonedaEquiv.injective
              simpa [yonedaEquiv_comp, yonedaEquiv] using hr_snd
          _ = yoneda.map (w ≫ fi) := (Functor.map_comp _ _ _).symm
      refine ⟨uW w₀, ?_, ?_⟩
      · change h (uW w₀) ∈ V
        rw [← Scheme.Hom.comp_apply, hcondW, Scheme.Hom.comp_apply]
        have : fj (w w₀) = u := by
          change (j ≫ U.fromSpecResidueField u) (w w₀) = u
          rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        rw [this]
        exact huV
      · rw [← Scheme.Hom.comp_apply, hcondT, Scheme.Hom.comp_apply]
        change (i ≫ T.fromSpecResidueField y) (w w₀) = y
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    · rintro ⟨w, hwV, rfl⟩
      refine ⟨h w, hwV, ?_⟩
      let L : Scheme.{u} := Spec (π.U.residueField w)
      have hL : IsSpecOfField L := ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let k : L ⟶ π.U := π.U.fromSpecResidueField w
      obtain ⟨u', ku, hku⟩ := hres hL (k ≫ h)
      obtain ⟨y', ky, hky⟩ := hres hL (k ≫ g)
      have hw : k (default : Spec (π.U.residueField w)) = w :=
        Scheme.fromSpecResidueField_apply w default
      have hu' : u' = h w := by
        have h1 := congrArg (fun φ : L ⟶ U => φ (default : Spec (π.U.residueField w))) hku
        simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hw] using h1
      have hy' : y' = g w := by
        have h1 := congrArg (fun φ : L ⟶ T => φ (default : Spec (π.U.residueField w))) hky
        simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hw] using h1
      subst hu'; subst hy'
      let r : R.space.obj (op L) := π.a.app (op L) k
      let c := (R.equiv (op L)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨r⟩⟩)
      have hcfst : pt (yoneda.obj U) c.fst = k ≫ h := by
        change (π.a ≫ R.toSource).app (op L) k = k ≫ h
        rw [← hh_eq]
        rfl
      have hcsnd : pt (yoneda.obj T) c.snd = k ≫ g := by
        change (π.a ≫ R.toBase).app (op L) k = k ≫ g
        rw [← hg_eq]
        rfl
      have hcfst_eq : (show (schemeStack U).toSchPseudofunctor.obj (.mk (op L)) from
          ⟨⟨k ≫ h⟩⟩) = c.fst :=
        pt_injective (P := yoneda.obj U) hcfst.symm
      have hcsnd_eq : c.snd = (show (schemeStack T).toSchPseudofunctor.obj (.mk (op L)) from
          ⟨⟨k ≫ g⟩⟩) :=
        pt_injective (P := yoneda.obj T) hcsnd
      refine Quot.sound ⟨L, hL, ku, ky, ⟨?_⟩⟩
      refine hpullIso ku (U.fromSpecResidueField (h w)) _ ≪≫
        eqToIso (by rw [hku]) ≪≫
        hschemeNat t (k ≫ h) ≪≫
        (t.app (.mk (op L))).toFunctor.mapIso (eqToIso hcfst_eq) ≪≫
        c.iso ≪≫
        (q.app (.mk (op L))).toFunctor.mapIso (eqToIso hcsnd_eq) ≪≫
        (hschemeNat q (k ≫ g)).symm ≪≫
        eqToIso (by rw [hky]) ≪≫
        (hpullIso ky (T.fromSpecResidueField (g w)) _).symm
  exact hpre

end HodgeAtoms.Stack
