module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.scheme_diagonal_pullback

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every algebraic-space representation of a base change of the diagonal of a separated morphism
of schemes `φ : U ⟶ S` has proper projection to the test scheme. -/
@[blueprint "normalization_morphism_proper.finite_separated.proper_projection.separated_scheme_diagonal"]
theorem separatedSchemeDiagonal_isProperHom_toBase {U S T : Scheme.{u}} (φ : U ⟶ S) [IsSeparated φ]
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback.diagonalObj φ))))
    (R : SpaceRep (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ))) t) :
    IsProperHom R.toBase := by
  let δ := pullback.diagonal φ
  let Q := pullback.diagonalObj φ
  -- Extract the representing scheme morphism `t' : T ⟶ pullback φ φ` from `t`.
  let t' : T ⟶ Q :=
    Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) (op T)
      ((t.app ⟨op T⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T)))
  have ht_apply : ∀ (b : Scheme.{u}ᵒᵖ) (v : b.unop ⟶ T),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) b
        ((t.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm v)) = v ≫ t' := by
    intro b v
    let objT := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T)
    have hnat := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Q)
      ((Cat.Hom.toNatIso (t.naturality v.op.toLoc)).hom.app objT)
    have hlhs : ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map v.op.toLoc).toFunctor.obj
        objT = (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm v := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
      rw [Equiv.apply_symm_apply,
        Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T) v.op.toLoc objT]
      change v ≫ (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)) objT = v
      simp [objT]
    have hrhs : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) b
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).map v.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj objT)) = v ≫ t' := by
      rw [Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj Q) v.op.toLoc]
      rfl
    rw [← hlhs]
    exact hnat.trans hrhs
  -- Construct the isomorphism `e : R.space ≅ yoneda.obj (pullback δ t')` over `yoneda.obj T`.
  let P : Scheme.{u} := pullback δ t'
  let toP (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b) : b.unop ⟶ P := by
    let obj := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)
    let u : b.unop ⟶ U := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b obj.fst
    let v : b.unop ⟶ T := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b obj.snd
    have hcomm : u ≫ δ = v ≫ t' := by
      have h1 := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Q) obj.iso.hom
      have h2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) b
          (((Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map δ)).app ⟨b⟩).toFunctor.obj obj.fst) =
          u ≫ δ := rfl
      have h3 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) b
          ((t.app ⟨b⟩).toFunctor.obj obj.snd) = v ≫ t' := by
        have hv : obj.snd =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm v :=
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm_apply_apply obj.snd).symm
        rw [hv]
        exact ht_apply b v
      exact h2.symm.trans (h1.trans h3)
    exact pullback.lift u v hcomm
  let eHom : R.space ⟶ yoneda.obj P :=
    { app := fun b => TypeCat.ofHom (toP b)
      naturality := fun b b' u => by
        ext x
        apply pullback.hom_ext
        · change (toP b' (R.space.map u x)) ≫ pullback.fst δ t' =
            u.unop ≫ (toP b x ≫ pullback.fst δ t')
          simp only [toP, pullback.lift_fst]
          exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U)
            ((R.naturality u).hom.app
              (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst).trans
            (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U) u.toLoc _)
        · change (toP b' (R.space.map u x)) ≫ pullback.snd δ t' =
            u.unop ≫ (toP b x ≫ pullback.snd δ t')
          simp only [toP, pullback.lift_snd]
          exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
            ((R.naturality u).hom.app
              (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).snd).trans
            (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T) u.toLoc _) }
  have hIso : IsIso eHom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro b
    have : (R.equiv b).IsEquivalence := R.isEquivalence b
    rw [isIso_iff_bijective]
    constructor
    · intro x₁ x₂ hx
      have hu : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
          ((R.equiv b).obj ⟨⟨x₁⟩⟩).fst =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
          ((R.equiv b).obj ⟨⟨x₂⟩⟩).fst := by
        have := congrArg (· ≫ pullback.fst δ t') hx
        simpa [eHom, toP] using this
      have hv : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
          ((R.equiv b).obj ⟨⟨x₁⟩⟩).snd =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
          ((R.equiv b).obj ⟨⟨x₂⟩⟩).snd := by
        have := congrArg (· ≫ pullback.snd δ t') hx
        simpa [eHom, toP] using this
      have hfst : ((R.equiv b).obj ⟨⟨x₁⟩⟩).fst = ((R.equiv b).obj ⟨⟨x₂⟩⟩).fst :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective hu
      have hsnd : ((R.equiv b).obj ⟨⟨x₁⟩⟩).snd = ((R.equiv b).obj ⟨⟨x₂⟩⟩).snd :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective hv
      let isoObj : (R.equiv b).obj ⟨⟨x₁⟩⟩ ≅ (R.equiv b).obj ⟨⟨x₂⟩⟩ :=
        { hom := ⟨eqToHom hfst, eqToHom hsnd, Subsingleton.elim _ _⟩
          inv := ⟨eqToHom hfst.symm, eqToHom hsnd.symm, Subsingleton.elim _ _⟩
          hom_inv_id := by ext <;> simp
          inv_hom_id := by ext <;> simp }
      have hpre := (R.equiv b).preimageIso isoObj
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := R.space) hpre.hom
    · intro w
      let u : b.unop ⟶ U := w ≫ pullback.fst δ t'
      let v : b.unop ⟶ T := w ≫ pullback.snd δ t'
      let objU := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm u
      let objT := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm v
      have hq : ((Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map δ)).app ⟨b⟩).toFunctor.obj objU =
          (t.app ⟨b⟩).toFunctor.obj objT := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) b).injective
        rw [ht_apply b v]
        change u ≫ δ = v ≫ t'
        simp [u, v, Category.assoc, pullback.condition]
      let target : CategoricalPullback
          ((Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map δ)).app ⟨b⟩).toFunctor
          (t.app ⟨b⟩).toFunctor :=
        ⟨objU, objT, eqToIso hq⟩
      let x : R.space.obj b := ((R.equiv b).objPreimage target).down.as
      refine ⟨x, ?_⟩
      let eObj := (R.equiv b).objObjPreimageIso target
      apply pullback.hom_ext
      · change toP b x ≫ pullback.fst δ t' = u
        simp only [toP, pullback.lift_fst]
        exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) eObj.hom.fst).trans
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) b).apply_symm_apply u)
      · change toP b x ≫ pullback.snd δ t' = v
        simp only [toP, pullback.lift_snd]
        exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) eObj.hom.snd).trans
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) b).apply_symm_apply v)
  have he : (asIso eHom).hom ≫ yoneda.map (pullback.snd δ t') = R.toBase := by
    ext b x
    change toP b x ≫ pullback.snd δ t' = _
    simp [toP, SpaceRep.toBase]
  exact (isProperHom_iff_of_iso (asIso eHom) he).mpr (isProperHom_pullback_diagonal_snd φ t')

end HodgeAtoms.Stack
