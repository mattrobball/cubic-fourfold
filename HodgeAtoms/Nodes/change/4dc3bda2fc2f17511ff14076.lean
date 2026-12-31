module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.iff_log_canonical
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_fiber_model»
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_atlas_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».forget_extra_markings_representable_smooth
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».exists_extra_markings_stabilizing_geometric_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Given the stable genus-zero moduli schemes with their universal marked curves over
`Spec ℤ`, the coproduct of the stable moduli schemes is the source of a smooth surjective atlas of
the genus-zero prestable marked-curve stack. -/
@[blueprint "change.4dc3bda2fc2f17511ff14076"]
theorem genusZeroPrestableMarkedCurveStackHasSmoothAtlas (r : ℕ)
    (M : {m : ℕ // 3 ≤ r + m} → Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (_U : ∀ m, universalStableMarkedCurve (M m) (r + m.val)) :
    ∃ atlas : SmoothAtlas (markedCurveStack.{u} r),
      Nonempty (atlas.U ≅ ∐ fun m => (M m).left) := by
  let F := markedCurveStack.{u} r
  have hGpd : ∀ T : Scheme.{u}, IsGroupoid (F.obj ⟨Opposite.op T⟩) := by
    intro T
    refine ⟨fun {x y} f => ?_⟩
    let D := (markedCurveFamilies.{u} r).obj ⟨Opposite.op T⟩
    let f' := (ShrinkHoms.inverse D).map f
    let invF' : (ShrinkHoms.inverse D).obj y ⟶ (ShrinkHoms.inverse D).obj x :=
      ⟨⟨f'.hom.iso.symm⟩⟩
    have h1 : f' ≫ invF' = 𝟙 _ :=
      InducedCategory.hom_ext (CoreHom.ext (Iso.ext (Iso.hom_inv_id _)))
    have h2 : invF' ≫ f' = 𝟙 _ :=
      InducedCategory.hom_ext (CoreHom.ext (Iso.ext (Iso.inv_hom_id _)))
    refine ⟨(ShrinkHoms.functor D).map invF', ?_, ?_⟩
    · apply (ShrinkHoms.inverse D).map_injective
      erw [CategoryTheory.Functor.map_comp, shrinkHoms_inverse_map_functor_map,
        CategoryTheory.Functor.map_id]
      exact h1
    · apply (ShrinkHoms.inverse D).map_injective
      erw [CategoryTheory.Functor.map_comp, shrinkHoms_inverse_map_functor_map,
        CategoryTheory.Functor.map_id]
      exact h2
  let X : StackInGroupoids.{u} :=
    { toSchPseudofunctor := F
      isGroupoid := hGpd
      isStack := markedCurveStack_isStack.{u} r }
  let yonedaApp (S : Scheme.{u}) (x : F.obj ⟨Opposite.op S⟩)
      (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((schemeStack S).toSchPseudofunctor.obj b) ⥤ (F.obj b) :=
    { obj := fun u => (F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x
      map := fun {u v} φ => eqToHom (by rw [hom_eq (yoneda.obj S) φ])
      map_id := fun _ => by simp
      map_comp := fun _ _ => by simp }
  let yonedaTrans (S : Scheme.{u}) (x : F.obj ⟨Opposite.op S⟩) :
      (schemeStack S).toSchPseudofunctor.StrongTrans F :=
    { app := fun b => (yonedaApp S x b).toCatHom
      naturality := fun {a b} k =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun u =>
            (Cat.Hom.toNatIso (F.mapComp (pt (yoneda.obj S) u).op.toLoc k)).app x)
          (fun {u v} φ => by
            have hEq : pt (yoneda.obj S) u = pt (yoneda.obj S) v := hom_eq (yoneda.obj S) φ
            have huv : u = v := by
              rcases u with ⟨⟨u⟩⟩
              rcases v with ⟨⟨v⟩⟩
              exact congrArg (fun z => ULift.up (Discrete.mk z)) hEq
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
        simp [yonedaApp]
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        ext u
        have h := congrArg (fun m => m.toNatTrans.app x)
          (F.map₂_right_unitor (pt (yoneda.obj S) u).op.toLoc)
        simp [yonedaApp, Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
        exact h.symm
      naturality_comp := fun {a b d} f₁ f₂ => by
        apply Cat.Hom₂.ext
        ext u
        have h := congrArg (fun m => m.toNatTrans.app x)
          (F.map₂_associator (pt (yoneda.obj S) u).op.toLoc f₁ f₂)
        simp [yonedaApp, Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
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
          rw [← Category.assoc
              ((F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app x),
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
        rw [← hmul]
        simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }
  let x₀ (m : {m : ℕ // 3 ≤ r + m}) : F.obj ⟨Opposite.op (M m).left⟩ :=
    (ShrinkHoms.functor ((markedCurveFamilies.{u} r).obj ⟨Opposite.op (M m).left⟩)).obj
      ⟨⟨MarkedCurveFamily.ofPointed
          ((_U m).family.obj.of.obj.curve.reindex (Fin.castAddEmb m.val))⟩,
        MarkedCurveFamily.ofPointed_genusZero (_U m).family.obj.of.property⟩
  let q (m : {m : ℕ // 3 ≤ r + m}) :
      (schemeStack (M m).left).toSchPseudofunctor.StrongTrans F :=
    yonedaTrans (M m).left (x₀ m)
  have hSmooth : ∀ m, IsRepresentableWith (HoldsViaSome @Smooth) (q m) := by
    intro m
    refine forgetExtraMarkings_isRepresentableWith_smooth r m.val (M m) (_U m) (q m) ⟨?_⟩
    exact (Cat.Hom.toNatIso (F.mapId ⟨Opposite.op (M m).left⟩)).app (x₀ m)
  have hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x : F.obj ⟨Opposite.op (Spec (CommRingCat.of K))⟩),
      ∃ (m : {m : ℕ // 3 ≤ r + m}) (a : Spec (CommRingCat.of K) ⟶ (M m).left),
        Nonempty (((q m).app ⟨Opposite.op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ (M m).left)) from ⟨⟨a⟩⟩) ≅
          x) := by
    intro K _ _ x
    let T := Spec (CommRingCat.of K)
    let D := (markedCurveFamilies.{u} r).obj ⟨Opposite.op T⟩
    let xFam := (ShrinkHoms.inverse D).obj x
    let C : MarkedCurveFamily T r := xFam.obj.of
    have hCG : C.GenusZero := xFam.property
    obtain ⟨P, e, heBase, heMark⟩ := MarkedCurveFamily.geometricFiber_scheme_model C K (𝟙 T)
    have hPG : Stack.GenusZero P.toBase := by
      refine hCG T (𝟙 T) inferInstance P e.symm ?_ ?_
      · exact (Iso.inv_comp_eq e).2 heBase.symm
      · intro j
        have h1 : (yoneda.map (P.marking j) ≫ e.hom) ≫ pullback.fst C.space.hom.hom
            (yoneda.map (𝟙 T)) =
            ((C.pullback (𝟙 T)).marking j).hom ≫ pullback.fst C.space.hom.hom
              (yoneda.map (𝟙 T)) :=
          congrArg (· ≫ pullback.fst C.space.hom.hom (yoneda.map (𝟙 T))) (heMark j)
        erw [Category.assoc] at h1
        refine h1.trans ?_
        change pullback.lift (yoneda.map (𝟙 T) ≫ (C.marking j).hom) (𝟙 _) _ ≫
            pullback.fst C.space.hom.hom (yoneda.map (𝟙 T)) =
          yoneda.map (𝟙 T) ≫ (C.marking j).hom
        exact pullback.lift_fst _ _ _
    let ePull : MarkedCurveFamily.ofPointed P ≅ C.pullback (𝟙 T) :=
      { hom := MarkedCurveFamily.homMk e.hom heBase heMark
        inv := MarkedCurveFamily.homMk e.inv
          ((Iso.inv_comp_eq e).2 heBase.symm)
          (fun j => by
            change ((C.pullback (𝟙 T)).marking j).hom ≫ e.inv = yoneda.map (P.marking j)
            erw [← heMark j, Category.assoc, e.hom_inv_id, Category.comp_id])
        hom_inv_id := by apply MarkedCurveFamily.hom_ext; exact e.hom_inv_id
        inv_hom_id := by apply MarkedCurveFamily.hom_ext; exact e.inv_hom_id }
    let ePC : MarkedCurveFamily.ofPointed P ≅ C :=
      ePull ≪≫ (MarkedCurveFamily.pullbackIdIso T r).app C
    obtain ⟨m, hm, P', ⟨eP⟩, hStab1⟩ :=
      exists_extra_markings_stabilizing_geometric_curve K r P
    have hP'G : Stack.GenusZero P'.toBase := by
      have : IsIso eP.hom.hom :=
        ⟨eP.inv.hom,
          congrArg PointedPrestableFamily.Hom.hom eP.hom_inv_id,
          congrArg PointedPrestableFamily.Hom.hom eP.inv_hom_id⟩
      apply Stack.GenusZero.of_isPullback (g' := eP.hom.hom) (g := 𝟙 T) (π := P.toBase) _ hPG
      exact IsPullback.of_horiz_isIso (fst := eP.hom.hom) (snd := P'.toBase)
        (f := P.toBase) (g := 𝟙 T) ⟨by erw [Category.comp_id]; exact eP.hom.hom_comp_toBase⟩
    let m' : {m : ℕ // 3 ≤ r + m} := ⟨m, hm⟩
    let Z := Spec (CommRingCat.of (ULift.{u} ℤ))
    let Tover : Over Z := Over.mk (specULiftZIsTerminal.from T)
    let isoTarget : pullback (𝟙 Z) Tover.hom ≅ T := asIso (pullback.snd (𝟙 Z) Tover.hom)
    let vMap : PrestableMap (pullback.snd (𝟙 Z) Tover.hom) (r + m) :=
      { curve := P'
        map := P'.toBase ≫ isoTarget.inv
        w := by
          change P'.toBase ≫ isoTarget.inv ≫ isoTarget.hom = P'.toBase
          rw [isoTarget.inv_hom_id, Category.comp_id] }
    let v : MarkedMapObject (𝟙 Z) Tover.hom (r + m) := ⟨⟨vMap, hP'G⟩⟩
    have hv : PrestableMap.IsStableMap v.of.obj := by
      have hStab1' := (isStableMap_iff _).mp hStab1
      refine (isStableMap_iff _).mpr ?_
      intro L _ _ s E hE
      have hSub : Subsingleton ↥(pullback (𝟙 T) s) := by
        refine ⟨fun y₁ y₂ => ?_⟩
        let eL : pullback (𝟙 T) s ≅ Spec (CommRingCat.of L) := asIso (pullback.snd (𝟙 T) s)
        have h : eL.hom.base y₁ = eL.hom.base y₂ := Subsingleton.elim _ _
        have h' := congrArg eL.inv.base h
        simpa [← Scheme.Hom.comp_apply, eL.hom_inv_id] using h'
      have hE1 : ((⟨P', P'.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + m)).pullback
          s).IsContractedComponent E :=
        (PrestableMap.isContractedComponent_iff _).mpr
          ⟨hE.mem_irreducibleComponents, fun y₁ _ y₂ _ => hSub.elim y₁ y₂⟩
      exact hStab1' L s E hE1
    obtain ⟨a, ⟨eV⟩, -⟩ := (_U m').existsUnique_classifyingMap Tover ⟨v, hv⟩
    let eCurve : P' ≅ (_U m').family.obj.of.obj.curve.pullback a.left :=
      { hom := eV.hom.hom.iso.hom.hom.curve
        inv := eV.hom.hom.iso.inv.hom.curve
        hom_inv_id := congrArg (fun φ => φ.hom.curve) eV.hom.hom.iso.hom_inv_id
        inv_hom_id := congrArg (fun φ => φ.hom.curve) eV.hom.hom.iso.inv_hom_id }
    let eCurveRe : P ≅
        ((_U m').family.obj.of.obj.curve.reindex (Fin.castAddEmb m)).pullback a.left :=
      eP.symm ≪≫ (PointedPrestableFamily.reindexFunctor (Fin.castAddEmb m)).mapIso eCurve
    let eFam : (MarkedCurveFamily.ofPointed
          ((_U m').family.obj.of.obj.curve.reindex (Fin.castAddEmb m))).pullback a.left ≅ C :=
      (MarkedCurveFamily.ofPointedPullbackIso a.left _).symm ≪≫
        ((MarkedCurveFamily.ofPointedFunctor T r).mapIso eCurveRe.symm) ≪≫ ePC
    let eObj :
        ((markedCurveFamilies.{u} r).map a.left.op.toLoc).toFunctor.obj
          ⟨⟨MarkedCurveFamily.ofPointed
              ((_U m').family.obj.of.obj.curve.reindex (Fin.castAddEmb m))⟩,
            MarkedCurveFamily.ofPointed_genusZero (_U m').family.obj.of.property⟩ ≅ xFam :=
      { hom := ⟨⟨eFam⟩⟩
        inv := ⟨⟨eFam.symm⟩⟩
        hom_inv_id := InducedCategory.hom_ext (CoreHom.ext (Iso.ext (Iso.hom_inv_id _)))
        inv_hom_id := InducedCategory.hom_ext (CoreHom.ext (Iso.ext (Iso.inv_hom_id _))) }
    refine ⟨m', a.left, ⟨?_⟩⟩
    exact (ShrinkHoms.functor D).mapIso eObj ≪≫
      (ShrinkHoms.equivalence D).counitIso.app x
  exact coproduct_smoothAtlas_of_summands X (fun m => (M m).left) q hSmooth hSurj

end HodgeAtoms.Stack
