module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# An equivalence over a base carries the property: universally closed over B
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For stacks `𝒳`, `𝒴` over a scheme `B` and a morphism `e : 𝒳 ⟶ 𝒴` over `B` whose component
over every scheme is an equivalence of fibre groupoids: if `𝒳` is
universally closed over `B`, so is `𝒴`. -/
@[blueprint "def.stack_layer.users.dm_realization.equivalence_invariance.universally_closed"]
theorem equivalence_invariance_universally_closed {B : Scheme.{u}} {𝒳 𝒴 : StackOver B}
    (e : StackOver.Hom 𝒳 𝒴) (he : e.left.IsFiberwiseEquiv)
    (h : dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳) :
    dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒴 := by
  intro T
  open scoped Bicategory in
  let t : StackInGroupoids.Hom (schemeStack T.left) (schemeStack B) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map T.hom)
  let B𝒳 : StackInGroupoids.{u} := twoFibreProductStack 𝒳.toBase t
  let B𝒴 : StackInGroupoids.{u} := twoFibreProductStack 𝒴.toBase t
  let f𝒳 : 𝒳.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := 𝒳.toBase
  let f𝒴 : 𝒴.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := 𝒴.toBase
  let tF : (schemeStack T.left).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := t
  let eF : 𝒳.X.toSchPseudofunctor ⟶ 𝒴.X.toSchPseudofunctor := (CategoryTheory.Over.Hom.left e)
  let A : B𝒳.toSchPseudofunctor ⟶ 𝒴.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f𝒳 tF ≫ eF
  let C : B𝒳.toSchPseudofunctor ⟶ (schemeStack T.left).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f𝒳 tF
  let θ : @Iso (B𝒳.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) _
      (A ≫ f𝒴) (C ≫ tF) :=
    @eqToIso (B𝒳.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) _
      (A ≫ f𝒴) (C ≫ tF)
      (strongTrans_eq_of_pt fun S c => by
        have h1 : 𝒴.str (((CategoryTheory.Over.Hom.left e).app (.mk (op S))).toFunctor.obj c.fst) = 𝒳.str c.fst :=
          e.str_app S c.fst
        have h2 : 𝒳.str c.fst = pt (yoneda.obj B) ((tF.app (.mk (op S))).toFunctor.obj c.snd) :=
          hom_eq (yoneda.obj B) c.iso.hom
        exact h1.trans h2)
  let eT : StackInGroupoids.Hom B𝒳 B𝒴 :=
    twoFibreProductLift.{u, u + 1} f𝒴 tF A C θ
  let φ : StackPoints B𝒳 → StackPoints B𝒴 :=
    StackPoints.map (fun a =>
      ⟨a.S, a.isSpecOfField, (eT.app (.mk (op a.S))).toFunctor.obj a.x⟩) (by
      rintro a b h
      obtain ⟨L, hL, i, j, ⟨iso⟩⟩ := StackPoints.rel_iff.mp h
      refine StackPoints.rel_iff.mpr ⟨L, hL, i, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (eT.naturality i.op.toLoc)).symm.app a.x ≪≫
        (eT.app (.mk (op L))).toFunctor.mapIso iso ≪≫
        (Cat.Hom.toNatIso (eT.naturality j.op.toLoc)).app b.x)
  have hproj : ∀ x : dmFiniteTypeProperStacks.baseChangePoints 𝒳 T,
      dmFiniteTypeProperStacks.baseChangePointsProjection 𝒴 T (φ x) =
        dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T x := by
    intro x
    induction x using StackPoints.ind with
    | _ a =>
      dsimp only [φ, dmFiniteTypeProperStacks, Function.comp_apply]
      rw [StackPoints.map_mk, StackPoints.map_mk, StackPoints.map_mk,
        StackPoints.lift_mk, StackPoints.lift_mk]
      have hsnd := twoFibreProductLift_app_obj_snd.{u, u + 1} f𝒴 tF A C θ (.mk (op a.S)) a.x
      exact congrArg (fun v => Points.mk (⟨a.S, a.isSpecOfField, pt (yoneda.obj T.left) v⟩ :
        FieldPoint (yoneda.obj T.left))) hsnd
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using StackPoints.ind with
    | _ b =>
      have : ((CategoryTheory.Over.Hom.left e).app (.mk (op b.S))).toFunctor.IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff (CategoryTheory.Over.Hom.left e)).mp he b.S
      let x' : 𝒳.X.toSchPseudofunctor.obj (.mk (op b.S)) :=
        ((CategoryTheory.Over.Hom.left e).app (.mk (op b.S))).toFunctor.objPreimage b.x.fst
      let iso : ((CategoryTheory.Over.Hom.left e).app (.mk (op b.S))).toFunctor.obj x' ≅ b.x.fst :=
        ((CategoryTheory.Over.Hom.left e).app (.mk (op b.S))).toFunctor.objObjPreimageIso b.x.fst
      have hstr : 𝒳.str x' = pt (yoneda.obj B) ((tF.app (.mk (op b.S))).toFunctor.obj b.x.snd) := by
        have h1 : 𝒴.str (((CategoryTheory.Over.Hom.left e).app (.mk (op b.S))).toFunctor.obj x') = 𝒳.str x' :=
          e.str_app b.S x'
        have h2 : 𝒴.str (((CategoryTheory.Over.Hom.left e).app (.mk (op b.S))).toFunctor.obj x') = 𝒴.str b.x.fst :=
          hom_eq (yoneda.obj B) ((𝒴.toBase.app (.mk (op b.S))).toFunctor.map iso.hom)
        have h3 : 𝒴.str b.x.fst = pt (yoneda.obj B) ((tF.app (.mk (op b.S))).toFunctor.obj b.x.snd) :=
          hom_eq (yoneda.obj B) b.x.iso.hom
        exact h1.symm.trans (h2.trans h3)
      have subB : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).obj (.mk (op b.S))}
          (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
      let aObj : B𝒳.toSchPseudofunctor.obj (.mk (op b.S)) :=
        { fst := x'
          snd := b.x.snd
          iso := ⟨homOfEq (yoneda.obj B) hstr, homOfEq (yoneda.obj B) hstr.symm,
            (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
              (yoneda.obj B) _ _).elim _ _,
            (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
              (yoneda.obj B) _ _).elim _ _⟩ }
      refine ⟨StackPoints.mk ⟨b.S, b.isSpecOfField, aObj⟩, ?_⟩
      dsimp only [φ]
      rw [StackPoints.map_mk]
      have hfst : ((eT.app (.mk (op b.S))).toFunctor.obj aObj).fst =
          ((CategoryTheory.Over.Hom.left e).app (.mk (op b.S))).toFunctor.obj x' :=
        twoFibreProductLift_app_obj_fst.{u, u + 1} f𝒴 tF A C θ (.mk (op b.S)) aObj
      have hsnd : ((eT.app (.mk (op b.S))).toFunctor.obj aObj).snd = b.x.snd :=
        twoFibreProductLift_app_obj_snd.{u, u + 1} f𝒴 tF A C θ (.mk (op b.S)) aObj
      exact StackPoints.mk_eq_of_pullback_iso b.isSpecOfField b.isSpecOfField b.isSpecOfField (𝟙 b.S) (𝟙 b.S)
        ((B𝒴.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
          (CategoricalPullback.mkIso (eqToIso hfst ≪≫ iso) (eqToIso hsnd)
            (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
              (yoneda.obj B) _ _ |>.elim _ _)))
  have hcont : @Continuous _ _
      (dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 T)
      (dmFiniteTypeProperStacks.baseChangePointsTopology 𝒴 T) φ := by
    change @Continuous _ _ (StackPoints.instTopologicalSpace B𝒳)
      (StackPoints.instTopologicalSpace B𝒴) φ
    refine continuous_iSup_dom.2 fun W => continuous_iSup_dom.2 fun p => ?_
    refine continuous_coinduced_dom.2 ?_
    have hcomp : φ ∘ StackPoints.ofScheme p =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p eT) := by
      funext s
      change φ (StackPoints.ofScheme p s) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p eT) s
      have h1 : StackPoints.ofScheme p s = StackPoints.mk
          ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (B𝒳.toSchPseudofunctor.map (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((p.app (.mk (op W))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩ :=
        (StackPoints.mk_eq_quot_mk _).symm
      have h2 : StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p eT) s = StackPoints.mk
          ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (B𝒴.toSchPseudofunctor.map (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.vcomp p eT).app (.mk (op W))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩ :=
        (StackPoints.mk_eq_quot_mk _).symm
      rw [h1, h2]
      dsimp only [φ]
      rw [StackPoints.map_mk]
      refine StackPoints.mk_eq_of_pullback_iso
        ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
        ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
        ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
        (𝟙 _) (𝟙 _) ?_
      exact (Cat.Hom.toNatIso (B𝒴.toSchPseudofunctor.mapId (.mk (op (Spec (W.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso (eT.naturality (W.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (B𝒴.toSchPseudofunctor.mapId (.mk (op (Spec (W.residueField s)))))).symm.app _
    rw [hcomp]
    exact continuous_iSup_rng (i := W)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp p eT) continuous_coinduced_rng)
  let π𝒳 : StackPoints B𝒳 → Points (yoneda.obj T.left) :=
    dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T
  let π𝒴 : StackPoints B𝒴 → Points (yoneda.obj T.left) :=
    dmFiniteTypeProperStacks.baseChangePointsProjection 𝒴 T
  let _ : TopologicalSpace (StackPoints B𝒳) := StackPoints.instTopologicalSpace B𝒳
  let _ : TopologicalSpace (StackPoints B𝒴) := StackPoints.instTopologicalSpace B𝒴
  intro Z hZ
  let Z' : Set (StackPoints B𝒴) := Z
  change IsClosed (π𝒴 '' Z')
  have himg : π𝒴 '' Z' = π𝒳 '' (φ ⁻¹' Z') := by
    calc π𝒴 '' Z'
        = π𝒴 '' (φ '' (φ ⁻¹' Z')) := by rw [hsurj.image_preimage Z']
      _ = (π𝒴 ∘ φ) '' (φ ⁻¹' Z') := Set.image_image π𝒴 φ (φ ⁻¹' Z')
      _ = π𝒳 '' (φ ⁻¹' Z') := by
          congr 1
          funext x
          exact hproj x
  rw [himg]
  have hZ' : @IsClosed (StackPoints B𝒳) (StackPoints.instTopologicalSpace B𝒳) (φ ⁻¹' Z') :=
    @IsClosed.preimage (StackPoints B𝒳) (StackPoints B𝒴) (StackPoints.instTopologicalSpace B𝒳)
      (StackPoints.instTopologicalSpace B𝒴) φ hcont Z' hZ
  exact h T (φ ⁻¹' Z') hZ'

end HodgeAtoms.Stack
