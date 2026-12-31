module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso

/-! # Maps out of a trivialized object of `[B/A]` -/

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Let `x` be an object of `[B/A]` over `U` trivialized at the section `b` of `B`. Maps from `x`
to an object `y` over `U` correspond to the sections of the torsor of `y` over `U` whose image in
`B` is `b`: a map goes to the image of the unit of the trivial torsor. -/
theorem existsUnique_hom_of_trivialization {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    (x y : sliceQuotientObjects J A B d U)
    (b : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (e : QuotientObject.Trivialization J A B d U x b)
    (p : y.torsor.sheaf.obj.obj (op (Over.mk (𝟙 U)))) (hp : y.toB (Over.mk (𝟙 U)) p = b) :
    ∃! f : x ⟶ y, f.toIso.hom.hom.hom.app (op (Over.mk (𝟙 U)))
      (e.iso.hom.hom.hom.app (op (Over.mk (𝟙 U)))
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op (Over.mk (𝟙 U))) 1)) = p := by
  let G := (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let s : y.torsor.sheaf.obj.sections :=
    ⟨fun W => y.torsor.sheaf.obj.map (Over.mkIdTerminal.from W.unop).op p, fun {W W'} f => by
      refine (ConcreteCategory.congr_hom (y.torsor.sheaf.obj.map_comp
        (Over.mkIdTerminal.from W.unop).op f) p).symm.trans ?_
      rw [show (Over.mkIdTerminal.from W.unop).op ≫ f = (Over.mkIdTerminal.from W'.unop).op from
        Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)]⟩
  have hs : s.val (op (Over.mk (𝟙 U))) = p := by
    change y.torsor.sheaf.obj.map (Over.mkIdTerminal.from (Over.mk (𝟙 U))).op p = p
    rw [Over.mkIdTerminal.hom_ext (Over.mkIdTerminal.from (Over.mk (𝟙 U))) (𝟙 _)]
    exact ConcreteCategory.congr_hom (y.torsor.sheaf.obj.map_id _) p
  let t := (Sheaf.Torsor.trivialHomEquiv y.torsor).symm s
  let i : x.torsor ≅ y.torsor := asIso (e.iso.inv ≫ t)
  have apply_i (W : (Over U)ᵒᵖ) (a : G.obj.obj W) :
      i.hom.hom.hom.app W (e.iso.hom.hom.hom.app W a) = a • s.val W := by
    have hi := congrArg (fun f : Sheaf.Torsor.trivial G ⟶ Sheaf.Torsor.trivial G =>
      f.hom.hom.app W a) e.iso.hom_inv_id
    change e.iso.inv.hom.hom.app W (e.iso.hom.hom.hom.app W a) = a at hi
    change t.hom.hom.app W (e.iso.inv.hom.hom.app W (e.iso.hom.hom.hom.app W a)) = _
    rw [hi]
    exact Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app _ _ _ _
  have toB_s (W : Over U) : y.toB W (s.val (op W)) =
      (B.over U).obj.map (Over.homMk W.hom (by simp)).op b := by
    refine (y.toB_natural (Over.mkIdTerminal.from W) p).symm.trans ?_
    rw [hp, Over.mkIdTerminal.hom_ext (Over.mkIdTerminal.from W) (Over.homMk W.hom (by simp))]
  have compat : ∀ (W : Over U) (q : x.torsor.sheaf.obj.obj (op W)),
      y.toB W (i.hom.hom.hom.app (op W) q) = x.toB W q := by
    intro W q
    let E := abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
    obtain ⟨a, ha⟩ := E.surjective (e.iso.inv.hom.hom.app (op W) q)
    have hq : e.iso.hom.hom.hom.app (op W) (E (Multiplicative.ofAdd a.toAdd)) = q := by
      change e.iso.hom.hom.hom.app (op W) (E a) = q
      rw [ha]
      exact congrArg (fun f : x.torsor ⟶ x.torsor => f.hom.hom.app (op W) q) e.iso.inv_hom_id
    rw [← hq, apply_i (op W) (E (Multiplicative.ofAdd a.toAdd)), y.equivariant, e.toB_eq, toB_s]
  refine ⟨⟨i, compat⟩, ?_, ?_⟩
  · have h1 := apply_i (op (Over.mk (𝟙 U))) 1
    rw [one_smul, hs] at h1
    refine Eq.trans ?_ h1
    rw [map_one]
  · intro f hf
    apply QuotientIso.ext
    apply Iso.ext
    apply (cancel_epi e.iso.hom).1
    apply (Sheaf.Torsor.trivialHomEquiv y.torsor).injective
    refine Subtype.ext (funext fun W => ?_)
    have key : ∀ k : x.torsor ⟶ y.torsor,
        k.hom.hom.app (op (Over.mk (𝟙 U))) (e.iso.hom.hom.hom.app (op (Over.mk (𝟙 U)))
          (1 : G.obj.obj (op (Over.mk (𝟙 U))))) = p →
        (Sheaf.Torsor.trivialHomEquiv y.torsor (e.iso.hom ≫ k)).val W = s.val W := by
      intro k hk
      have h0 : (Sheaf.Torsor.trivialHomEquiv y.torsor (e.iso.hom ≫ k)).val
          (op (Over.mk (𝟙 U))) = p := (Sheaf.Torsor.trivialHomEquiv_apply_coe _ _ _).trans hk
      exact ((Sheaf.Torsor.trivialHomEquiv y.torsor (e.iso.hom ≫ k)).property
        (Over.mkIdTerminal.from W.unop).op).symm.trans
          (congrArg (y.torsor.sheaf.obj.map (Over.mkIdTerminal.from W.unop).op) h0)
    rw [map_one] at hf
    refine (key f.toIso.hom hf).trans (key i.hom ?_).symm
    have h1 := apply_i (op (Over.mk (𝟙 U))) 1
    rwa [one_smul, hs] at h1

end HodgeAtoms.Stack
