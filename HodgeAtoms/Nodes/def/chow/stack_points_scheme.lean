module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import Mathlib.Topology.Homeomorph.Defs
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

/-! # The points of the stack of a scheme

For a scheme `U`, the map `U → |h_U|` sending a point to its residue field point is a
homeomorphism (Stacks Project, tag 04XL, for the stack of a scheme).
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a scheme `U`, the map `U → |h_U|`, `y ↦ (Spec κ(y), Spec κ(y) ⟶ U)`, given by the identity
morphism of `h_U`, is a homeomorphism. -/
@[blueprint "def.chow.stack_points_scheme"]
theorem isHomeomorph_stackPointsOfScheme_id (U : Scheme.{u}) :
    IsHomeomorph (StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)) := by
  let φ : U → StackPoints (schemeStack U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hres : ∀ {S : Scheme.{u}}, IsSpecOfField S → ∀ f : S ⟶ U,
      ∃ (y : U) (k : S ⟶ Spec (U.residueField y)), k ≫ U.fromSpecResidueField y = f := by
    intro S hS f
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K U (e.inv ≫ f)
    exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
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
  have hcont_φ : Continuous φ := by
    rw [continuous_iff_coinduced_le]
    refine le_iSup_of_le U ?_
    exact le_iSup (fun q : StackInGroupoids.Hom (schemeStack U) (schemeStack U) =>
      TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance) _
  have hcont_ψ : Continuous ψ := by
    refine continuous_iSup_dom.2 fun V => continuous_iSup_dom.2 fun p => ?_
    rw [continuous_coinduced_dom]
    let f : V ⟶ U := toHom ((p.app (.mk (op V))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))
    have hcomp : ψ ∘ StackPoints.ofScheme p = f := by
      ext v
      exact hψ_ofObj _ v
    rw [hcomp]
    exact f.continuous
  have hleft : Function.LeftInverse ψ φ := by
    intro y
    dsimp only [φ, StackPoints.ofScheme]
    rw [hψ_ofObj]
    change (𝟙 U : U ⟶ U) y = y
    simp
  have hright : Function.RightInverse ψ φ := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    let f : a.S ⟶ U := toHom a.x
    obtain ⟨y, k, hk⟩ := hres a.isSpecOfField f
    have hψa : ψ (Quot.mk _ a) = y := by
      change f (sPt a) = y
      rw [← hk, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [hψa]
    apply Quot.sound
    refine ⟨a.S, a.isSpecOfField, k, 𝟙 a.S, ⟨?_⟩⟩
    have heq : pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
          (((Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor).app
            (.mk (op U))).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))) =
        pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.obj a.x) := by
      change k ≫ U.fromSpecResidueField y ≫ 𝟙 U = 𝟙 a.S ≫ f
      simpa using hk
    have hsub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj (.mk (op a.S))}
        (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
    exact ⟨homOfEq (yoneda.obj U) heq, homOfEq (yoneda.obj U) heq.symm, hsub _ _, hsub _ _⟩
  exact isHomeomorph_iff_exists_inverse.mpr ⟨hcont_φ, ψ, hleft, hright, hcont_ψ⟩

end HodgeAtoms.Stack
