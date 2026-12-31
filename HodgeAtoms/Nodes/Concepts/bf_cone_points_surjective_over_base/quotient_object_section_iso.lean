module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso

public section

open CategoryTheory Opposite Limits

namespace HodgeAtoms.Stack

universe w u v

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- An object of the quotient `[B/A](U)` trivialized at the image `b` of a section of the torsor of
another object `x` is isomorphic to `x`. -/
theorem quotientObject_nonempty_iso_of_trivialization {U : C} (x : sliceQuotientObjects J A B d U)
    (p : x.torsor.sheaf.obj.obj (op (Over.mk (𝟙 U)))) {x' : sliceQuotientObjects J A B d U}
    (τ : QuotientObject.Trivialization J A B d U x' (x.toB (Over.mk (𝟙 U)) p)) :
    Nonempty (x' ≅ x) := by
  let hT : IsTerminal (Over.mk (𝟙 U)) := Over.mkIdTerminal
  let sec : x.torsor.sheaf.obj.sections :=
    ⟨fun W => x.torsor.sheaf.obj.map (hT.from W.unop).op p, fun {W W'} f => by
      rw [← comp_apply, ← x.torsor.sheaf.obj.map_comp]
      exact congrArg (fun k => x.torsor.sheaf.obj.map k p) (Quiver.Hom.unop_inj (hT.hom_ext _ _))⟩
  let i := (Sheaf.Torsor.trivialHomEquiv x.torsor).symm sec
  have hi : ∀ (W : Over U) (a : (A.over U).obj.obj (op W)), x.toB W (i.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a))) =
        ((J.overPullback AddCommGrpCat U).map d).hom.app (op W) a +
          (B.over U).obj.map (Over.homMk W.hom (by simp)).op (x.toB (Over.mk (𝟙 U)) p) := by
    intro W a
    rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, x.equivariant, x.toB_natural]
    exact congrArg (fun k => ((J.overPullback AddCommGrpCat U).map d).hom.app (op W) a +
      x.toB W (x.torsor.sheaf.obj.map k p)) (Quiver.Hom.unop_inj (hT.hom_ext _ _))
  refine ⟨asIso (X := x') (Y := x) { toIso := τ.iso.symm ≪≫ asIso i, compatible := fun W r => ?_ }⟩
  obtain ⟨g, rfl⟩ : ∃ g, τ.iso.hom.hom.hom.app (op W) g = r :=
    ⟨τ.iso.inv.hom.hom.app (op W) r,
      congrArg (fun k : x'.torsor ⟶ x'.torsor => k.hom.hom.app (op W) r) τ.iso.inv_hom_id⟩
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).surjective g
  have h1 : τ.iso.inv.hom.hom.app (op W) (τ.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) a)) =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W) a :=
    congrArg (fun k : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)) ⟶ _ =>
      k.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) a)) τ.iso.hom_inv_id
  refine (congrArg (fun t => x.toB W (i.hom.hom.app (op W) t)) h1).trans ?_
  exact (hi W a.toAdd).trans (τ.toB_eq W a.toAdd).symm

end HodgeAtoms.Stack
