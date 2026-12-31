module
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.terminal_factor
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The kernel subbundle in compatible affine frames has zero complementary
coordinates. Its kernel coordinates coincide with those on the source chart. -/
theorem coneSpecialization_kernelCoordinates {D X : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {d : ℕ} (U A : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d A)
    (e : StackInGroupoids.Hom D V.total) (he : IsClosedImmersion e)
    (z : StackInGroupoids.Hom D X) (hz : e.vcomp V.proj = z)
    {C T : Scheme.{0}} (c : StackInGroupoids.Hom (schemeStack C) D)
    (τ : StackInGroupoids.Hom (schemeStack T) V.total)
    {u : X.toSchPseudofunctor.CoGrothendieck}
    (n : (map z).obj (schemePointObject c) ⟶ u)
    (hn : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (k : (map V.proj).obj (schemePointObject τ) ⟶ u)
    (hk : Nonempty (IsTerminal (CostructuredArrow.mk k)))
    {σ δ : Type} [Fintype σ] [Fintype δ]
    (j : U.carrier ⟶ A.carrier)
    (b : σ ⊕ δ → A.carrier.val.obj (op u)) (a : δ → U.carrier.val.obj (op u))
    (r : σ ⊕ δ → Γ(T, ⊤)) (s : δ → Γ(C, ⊤)) :
    let x := (map z).obj (schemePointObject c)
    let y := (map e).obj (schemePointObject c)
    let F := fun t : σ ⊕ δ → Γ(C, ⊤) =>
      ∑ i, t i • (show A.carrier.val.obj (op x) from A.carrier.val.map n.op (b i))
    ∀ (v : U.carrier.val.obj (op x))
      (_ : HEq (V.universal.1 (op y)) (j.val.app (op x) v))
      (_ : v = -(∑ i, s i • (show U.carrier.val.obj (op x) from U.carrier.val.map n.op (a i))))
      (_ : ∀ i, A.carrier.val.map n.op (b (.inr i)) =
        j.val.app (op x) (U.carrier.val.map n.op (a i)))
      (_ : Function.Injective F)
      (_ : ∀ γ : x ⟶ (map V.proj).obj (schemePointObject τ),
        A.carrier.val.map γ.op (V.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop (r i) •
            (show A.carrier.val.obj (op x) from A.carrier.val.map (γ ≫ k).op (b i)))),
      ∃ l : y ⟶ schemePointObject τ, Nonempty (IsTerminal (CostructuredArrow.mk l)) ∧
        (map V.proj).map l ≫ k = eqToHom (Functor.congr_obj (congrArg map hz) (schemePointObject c)) ≫ n ∧
        l.base ≫ k.base = n.base ∧ (∀ i, l.base.appTop (r (.inl i)) = 0) ∧
        ∀ i, l.base.appTop (r (.inr i)) = s i := by
  subst z
  intro x y F v hv hval hb inj ev
  obtain ⟨l, hl, term, _⟩ := coneSpecialization_terminalFactor e he V.proj _ (Iso.refl _) c τ n hn k hk
  have hw : (map V.proj).map l ≫ k = n := hl.trans (Category.id_comp n)
  refine ⟨l,term,hl,congrArg (fun g => g.base) hw,?_⟩
  have ev' := ev ((map V.proj).map l)
  rw [hw] at ev'
  have eq : -(F (fun i => l.base.appTop (r i))) = j.val.app (op x) v :=
    ev'.symm.trans ((V.universal.2 l.op).trans (eq_of_heq hv))
  have h : (fun i => l.base.appTop (r i)) = Sum.elim (fun _ => 0) s := by
    apply inj
    apply neg_injective
    rw [eq, hval]
    dsimp only [F]
    simp only [map_neg, map_sum, map_smul, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, hb]
  exact ⟨fun i => congrFun h (.inl i), fun i => congrFun h (.inr i)⟩

end HodgeAtoms.Stack
