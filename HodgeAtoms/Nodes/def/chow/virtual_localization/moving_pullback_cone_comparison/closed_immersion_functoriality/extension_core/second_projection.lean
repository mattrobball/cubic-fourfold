module
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_secondProjection {W : StackInGroupoids.{0}} {hW : IsDeligneMumford W}
    {d e : ℕ} {A U Q : StackFiniteLocallyFreeModule W}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW d A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW e Q)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier) (hj : j ≫ p = 0)
    (β : StackInGroupoids.Hom V.total D.total)
    (y : V.total.toSchPseudofunctor.CoGrothendieck)
    (hβ : HEq (D.universal.1 (op ((map β).obj y)))
      (p.val.app (op ((map V.proj).obj y)) (V.universal.1 (op y))))
    (h : (map D.proj).obj ((map β).obj y) = (map V.proj).obj y)
    {u : W.toSchPseudofunctor.CoGrothendieck} (k : (map V.proj).obj y ⟶ u)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I ⊕ J → A.carrier.val.obj (op u)) (v : I → Q.carrier.val.obj (op u))
    (r : I ⊕ J → Γ(y.base, ⊤)) :
    let z := (map V.proj).obj y
    let x := (map D.proj).obj ((map β).obj y)
    ∀ (_ : V.universal.1 (op y) =
      -(∑ i, r i • (show A.carrier.val.obj (op z) from A.carrier.val.map k.op (a i))))
      (_ : ∀ i, p.val.app (op z) (A.carrier.val.map k.op (a (.inl i))) =
        Q.carrier.val.map k.op (v i))
      (_ : ∀ i, ∃ t, A.carrier.val.map k.op (a (.inr i)) = j.val.app (op z) t),
    D.universal.1 (op ((map β).obj y)) =
      -(∑ i, r (.inl i) • (show Q.carrier.val.obj (op x) from
        Q.carrier.val.map (eqToHom h ≫ k).op (v i))) := by
  intro z x ev hl hr
  have hz (i : J) : p.val.app (op z) (A.carrier.val.map k.op (a (.inr i))) = 0 := by
    obtain ⟨t,ht⟩ := hr i
    rw [ht]
    exact congrArg (fun m => (SheafOfModules.Hom.val m).app (op z) t) hj
  have aux {x z : W.toSchPseudofunctor.CoGrothendieck} (e : x = z)
      (s : Q.carrier.val.obj (op x)) (t : Q.carrier.val.obj (op z)) (he : HEq s t) :
      s = Q.carrier.val.map (eqToHom e).op t := by
    subst z
    cases he
    simp
    rfl
  refine (aux h _ _ hβ).trans ?_
  rw [ev]
  change (Q.carrier.val.map (eqToHom h).op).hom ((p.val.app (op z)).hom
    (-(∑ i, r i • (show A.carrier.val.obj (op z) from A.carrier.val.map k.op (a i))))) = _
  simp only [map_neg, Fintype.sum_sum_type]
  have hb : (eqToHom h).base = 𝟙 y.base := by
    have hh {x z : W.toSchPseudofunctor.CoGrothendieck} (e : x = z) :
        (eqToHom e).base = eqToHom (congrArg (fun t => t.base) e) := by subst z; rfl
    exact hh h
  have hs (c : Γ(y.base, ⊤)) (t : Q.carrier.val.obj (op z)) :
      (Q.carrier.val.map (eqToHom h).op).hom (c • t) =
        c • (show Q.carrier.val.obj (op x) from Q.carrier.val.map (eqToHom h).op t) := by
    refine ((Q.carrier.val.map (eqToHom h).op).hom.map_smul c t).trans ?_
    have he : (eqToHom h).base.appTop c = c := by rw [hb]; rfl
    exact congrArg (fun a : Γ(y.base, ⊤) => a •
      (show Q.carrier.val.obj (op x) from Q.carrier.val.map (eqToHom h).op t)) he
  have hp (c : Γ(y.base, ⊤)) (t : A.carrier.val.obj (op z)) :
      (p.val.app (op z)).hom (c • t) =
        c • (show Q.carrier.val.obj (op z) from p.val.app (op z) t) :=
    (p.val.app (op z)).hom.map_smul c t
  simp only [map_add, map_sum, hp, hs, hl, hz, smul_zero, Finset.sum_const_zero, add_zero,
    op_comp, PresheafOfModules.map_comp_apply]
end HodgeAtoms.Stack
