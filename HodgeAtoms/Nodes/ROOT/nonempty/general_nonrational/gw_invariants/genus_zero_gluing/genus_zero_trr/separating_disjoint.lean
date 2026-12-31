module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_node_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_split

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- The inverse of an isomorphism over a base that is an equality of schemes is an equality of schemes. -/
theorem over_inv_left_eq_eqToHom {S : Scheme.{0}} {A B : Over S} (i : A ≅ B) {h : A.left = B.left}
    (hi : i.hom.left = eqToHom h) : i.inv.left = eqToHom h.symm := by
  rw [← cancel_epi (eqToHom h), eqToHom_trans, eqToHom_refl, ← hi]
  exact congrArg Over.Hom.left i.hom_inv_id

/-- The family of an object of a stack of stable maps has the class of the stack. -/
theorem stableMapFamily_degree {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)} {Q : StackOver S₀}
    (p : StackOver.Hom Q M(Y,n,β)) (q : Q.X.toSchPseudofunctor.CoGrothendieck) :
    (degreeStableMapProperty Y n β).prop ⟨op (fam(p,Y,n,β).obj q).base⟩ (fam(p,Y,n,β).obj q).fiber := by
  have := degreeStableMapProperty_isClosed Y n β
  exact ((p.left.app ⟨op q.base⟩).toFunctor.obj q.fiber).1.fiber.property

/-- **Different cuts have different nodes.** Let two families of stable maps be glued from pieces with the marks of
the sets `I` and `I'`. If a geometric point of one and a geometric point of the other have the same node in the
universal curve, then `I = I'` and the first pieces have the same class. -/
theorem OneNodeCutGluing.IsNode.split_eq {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {s : ℕ}
    {e : ∀ I : Finset (Fin s),
      OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3)}
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
          Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    {I I' : Finset (Fin s)} {δ δ₂ δ' δ₂' : H₂(Y)} {Q Q' : StackOver S₀}
    {x : StackOver.Hom Q M(Y,(I.card + 2),δ)} {y : StackOver.Hom Q M(Y,(Iᶜ.card + 3),δ₂)}
    {g : StackOver.Hom Q M(Y,(s + 3),β)} {x' : StackOver.Hom Q' M(Y,(I'.card + 2),δ')}
    {y' : StackOver.Hom Q' M(Y,(I'ᶜ.card + 3),δ₂')} {g' : StackOver.Hom Q' M(Y,(s + 3),β)}
    {G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g}
    {G' : OneNodeCutGluing Y (Fin.last (I'.card + 1)) (0 : Fin (I'ᶜ.card + 3)) (e I') x' y' g'}
    {hM : IsDeligneMumford M(Y,(s + 3),β).X} {U : StableMapMarkedCotangentPresentation Y (s + 3) β hM}
    {ν : StackInGroupoids.Hom Q.X U.U} {ν' : StackInGroupoids.Hom Q'.X U.U} (h : G.IsNode U ν)
    (h' : G'.IsNode U ν') (K : Type) [Field K] [IsAlgClosed K]
    (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) (z' : Q'.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (i : Nonempty (at(ν,(Spec (.of K))).obj z ≅ at(ν',(Spec (.of K))).obj z')) : I = I' ∧ δ = δ' := by
  obtain ⟨θ, hθ⟩ := (h.nonempty_iso_iff h' (Spec (.of K)) z z').1 i
  let f : fam(g,Y,(s + 3),β).obj ⟨Spec (.of K), z⟩ ≅ fam(g',Y,(s + 3),β).obj ⟨Spec (.of K), z'⟩ :=
    (stableMapFamily Y (s + 3) β).mapIso ((Pseudofunctor.CoGrothendieck.ι
      (StackInGroupoids.toSchPseudofunctor (StackOver.X M(Y,(s + 3),β))) (Spec (.of K))).mapIso θ)
  obtain ⟨b, hb⟩ := G.baseLeft ⟨Spec (.of K), z⟩
  obtain ⟨b', hb'⟩ := G'.baseLeft ⟨Spec (.of K), z'⟩
  obtain ⟨a, ha⟩ := G.node_toBase (Spec (.of K)) z
  obtain ⟨a', ha'⟩ := G'.node_toBase (Spec (.of K)) z'
  have hf : f.hom.base.left = eqToHom (a.symm.trans a') := by
    have h₁ := congrArg (· ≫ (fam(g',Y,(s + 3),β).obj ⟨Spec (.of K), z'⟩).fiber.of.obj.curve.toBase) hθ
    have h₃ := (markedMapCurveMap_cartesian f.hom).1.w
    have h₄ := (congrArg (· ≫ f.hom.base.left) ha).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₃.symm).trans ((Category.assoc _ _ _).symm.trans (h₁.trans ha'))))
    rw [← cancel_epi (eqToHom a), eqToHom_trans]
    exact h₄
  refine OneNodeGlued.split_eq el er (G.glue ⟨Spec (.of K), z⟩) (G'.glue ⟨Spec (.of K), z'⟩) f K
    (stableMapFamily_base _) ?_ (stableMapFamily_degree x ⟨Spec (.of K), z⟩)
    (stableMapFamily_degree x' ⟨Spec (.of K), z'⟩)
  have h₅ := congrArg (eqToHom a.symm ≫ ·) hθ
  rw [over_inv_left_eq_eqToHom _ hb, over_inv_left_eq_eqToHom _ hb', hf]
  simp only [Category.assoc, eqToHom_trans_assoc] at h₅ ⊢
  exact h₅

end HodgeAtoms
