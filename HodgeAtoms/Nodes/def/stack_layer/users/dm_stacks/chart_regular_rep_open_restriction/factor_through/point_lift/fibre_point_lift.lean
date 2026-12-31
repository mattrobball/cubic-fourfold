module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A point of an arbitrary stack `F` over the point of `x` lifts through a morphism
`η : h_V -> F` essentially surjective on the fibre over every spectrum of a field, whose
composite with `q : F -> h_U` is 2-isomorphic to the map induced by `ι`, so `x` lies in the
image of `ι`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.fibre_point_lift"]
theorem chartRegularRep_openRestriction_factorThrough_pointLift_fibrePointLift
    {F : StackInGroupoids.{u}}
    (U V : Scheme.{u}) (q : StackInGroupoids.Hom F (schemeStack U))
    (ι : V ⟶ U)
    (η : StackInGroupoids.Hom (schemeStack V) F)
    (hη : ∀ S : Scheme.{u}, IsSpecOfField S →
      ((η.app (.mk (op S))).toFunctor).EssSurj)
    (hηι : Nonempty
      ((show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from
          η.vcomp q) ≅
        (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)))) :
    ∀ (x : U) (w : dmFiniteTypeProperStacks.points F),
      stackPointsMap q w =
        dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x →
      ∃ y : V, ι y = x := by
  intro x w hw
  -- The map `|h_U| -> U` sending a field point to the underlying point of `U`.
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  let toHom : ∀ {T : Scheme.{u}},
      (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) → (T ⟶ U) :=
    fun x => pt (yoneda.obj U) x
  let sPt : ∀ a : StackFieldPoint (schemeStack U).toSchPseudofunctor, a.S :=
    fun a => Classical.choice (hfield a.isSpecOfField).2
  have hsPt : ∀ (a : StackFieldPoint (schemeStack U).toSchPseudofunctor) (s : a.S), s = sPt a :=
    fun a s => (hfield a.isSpecOfField).1.elim _ _
  let ψ : StackPoints (schemeStack U) → U := Quot.lift
    (fun a => toHom a.x (sPt a)) (by
      rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
      obtain ⟨l⟩ := (hfield hL).2
      have h0 : i ≫ toHom a.x = j ≫ toHom b.x := by
        exact hom_eq (yoneda.obj U) e.hom
      have h' := congrArg (fun f : L ⟶ U => f l) h0
      simp only [Scheme.Hom.comp_apply] at h'
      dsimp only
      rw [← hsPt a (i l), ← hsPt b (j l), h'])
  have hψ_ofObj : ∀ {T : Scheme.{u}}
      (x : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))) (t : T),
      ψ (StackPoints.ofObj x t) = toHom x t := by
    intro T x t
    have hpt_eq : toHom (((schemeStack U).toSchPseudofunctor.map
        (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x) =
        T.fromSpecResidueField t ≫ toHom x := rfl
    change toHom (((schemeStack U).toSchPseudofunctor.map
      (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x) _ = _
    rw [hpt_eq, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hψ_right : ψ (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) = x := by
    change ψ (StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) = x
    dsimp only [StackPoints.ofScheme]
    rw [hψ_ofObj]
    change (𝟙 U : U ⟶ U) x = x
    simp
  -- Represent `w` over a field spectrum and lift its object through `η`.
  induction w using Quot.ind with
  | mk a =>
    obtain ⟨S, hS, fx⟩ := a
    haveI : ((η.app (.mk (op S))).toFunctor).EssSurj := hη S hS
    let b := ((η.app (.mk (op S))).toFunctor).objPreimage fx
    have hb : ((η.app (.mk (op S))).toFunctor).obj b ≅ fx :=
      ((η.app (.mk (op S))).toFunctor).objObjPreimageIso fx
    obtain ⟨θ⟩ := hηι
    let m2raw := (θ.hom.as.app ⟨op S⟩).toNatTrans.app b
    have hm2 : IsIso m2raw := ((schemeStack U).isGroupoid S).all_isIso m2raw
    have hpt : pt (yoneda.obj U) (((q.app (.mk (op S))).toFunctor).obj fx) =
        pt (yoneda.obj V) b ≫ ι :=
      hom_eq (yoneda.obj U)
        (((q.app (.mk (op S))).toFunctor.mapIso hb.symm) ≪≫ (@asIso _ _ _ _ m2raw hm2)).hom
    let φ : S ⟶ V := pt (yoneda.obj V) b
    let aU : StackFieldPoint (schemeStack U).toSchPseudofunctor :=
      ⟨S, hS, ((q.app (.mk (op S))).toFunctor).obj fx⟩
    refine ⟨φ (sPt aU), ?_⟩
    have hψ_left : ψ (stackPointsMap q (Quot.mk _ ⟨S, hS, fx⟩ : StackPoints F)) =
        ι (φ (sPt aU)) := by
      rw [stackPointsMap_mk]
      change toHom (((q.app (.mk (op S))).toFunctor).obj fx) (sPt aU) = _
      have hto : toHom (((q.app (.mk (op S))).toFunctor).obj fx) = φ ≫ ι := hpt
      rw [hto]
      rfl
    have hcongr := congrArg ψ hw
    rw [hψ_left, hψ_right] at hcongr
    exact hcongr

end HodgeAtoms.Stack.IntegralSubstack
