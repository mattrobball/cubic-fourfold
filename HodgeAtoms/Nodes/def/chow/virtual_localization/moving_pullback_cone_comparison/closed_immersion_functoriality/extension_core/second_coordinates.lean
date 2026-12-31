module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_sum.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_arrow

public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map map_comp_eq)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- In the second Cartesian chart, the first coordinates evaluate the cone
section and the remaining ones pull back from the kernel chart. -/
theorem coneSpecialization_secondCoordinates {W D I : StackInGroupoids.{0}}
    {hW : IsDeligneMumford W} {d e : ℕ} (Q U : StackFiniteLocallyFreeModule W)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W hW d U)
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W hW e (stackFiniteLocallyFree_biprod Q U))
    (i : StackInGroupoids.Hom D I) (A : StackInGroupoids.Hom I L.total)
    (he : IsClosedImmersion (i.vcomp A))
    (q : StackInGroupoids.Hom I G.total) (z : StackInGroupoids.Hom D G.total)
    (hp : A.vcomp L.proj = q.vcomp G.proj) (χ : map (i.vcomp q) ≅ map z)
    {C T : Scheme.{0}} (c : StackInGroupoids.Hom (schemeStack C) D)
    (τ : StackInGroupoids.Hom (schemeStack T) L.total)
    {u : W.toSchPseudofunctor.CoGrothendieck} {w : G.total.toSchPseudofunctor.CoGrothendieck}
    (n : (map z).obj (schemePointObject c) ⟶ w)
    (hn : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (l : (map G.proj).obj w ⟶ u) (hl : Nonempty (IsTerminal (CostructuredArrow.mk l)))
    (k : (map L.proj).obj (schemePointObject τ) ⟶ u)
    (hk : Nonempty (IsTerminal (CostructuredArrow.mk k)))
    {σ δ : Type} [Fintype σ] [Fintype δ]
    (b : σ → Q.carrier.val.obj (op u)) (d' : δ → U.carrier.val.obj (op u))
    (r : σ ⊕ δ → Γ(T, ⊤)) (r' : δ → Γ(w.base, ⊤)) :
    let S := stackFiniteLocallyFree_biprod Q U
    let M := stackFiniteLocallyFree_pullback G.proj Q
    let p₁ := stackFiniteLocallyFree_biprod_fst Q U
    let p₂ := stackFiniteLocallyFree_biprod_snd Q U
    let y := schemePointObject c
    let x := (map z).obj y
    let t := (map L.proj).obj ((map A).obj ((map i).obj y))
    let v := L.universal.1 (op ((map A).obj ((map i).obj y)))
    let Z := (map G.proj).obj x
    let f := (map G.proj).map n ≫ l
    let F := fun R : δ → Γ(C, ⊤) =>
      ∑ j, R j • (show U.carrier.val.obj (op Z) from U.carrier.val.map f.op (d' j))
    ∀ (_ : (χ.inv.app y).base = 𝟙 _) (s : M.carrier.val.obj (op x))
      (_ : HEq (p₁.val.app (op t) v) (M.carrier.val.map (χ.hom.app y).op s))
      (_ : HEq (p₂.val.app (op t) v) (G.universal.1 (op ((map q).obj ((map i).obj y)))))
      (b' : σ → M.carrier.val.obj (op w)) (_ : ∀ j, HEq (b' j) (Q.carrier.val.map l.op (b j)))
      (_ : Function.Injective F)
      (_ : U.carrier.val.map ((map G.proj).map n).op (G.universal.1 (op w)) =
        -F (fun j => n.base.appTop (r' j)))
      (a : σ ⊕ δ → S.carrier.val.obj (op u))
      (_ : ∀ γ : Z ⟶ (map L.proj).obj (schemePointObject τ),
        S.carrier.val.map γ.op (L.universal.1 (op (schemePointObject τ))) =
          -(∑ j, γ.base.appTop (r j) •
            (show S.carrier.val.obj (op Z) from S.carrier.val.map (γ ≫ k).op (a j))))
      (_ : ∀ R : σ ⊕ δ → Γ(C, ⊤),
        let v' := -(∑ j, R j • (show S.carrier.val.obj (op Z) from S.carrier.val.map f.op (a j)))
        p₁.val.app (op Z) v' =
          -(∑ j, R (.inl j) • (show Q.carrier.val.obj (op Z) from Q.carrier.val.map f.op (b j))) ∧
        p₂.val.app (op Z) v' = -F (fun j => R (.inr j))),
      ∃ h : C ⟶ T, IsTwoCartesian c (schemeStackMap h) (i.vcomp A) τ ∧
        h ≫ k.base = n.base ≫ l.base ∧
        s = -(∑ j, h.appTop (r (.inl j)) •
          (show M.carrier.val.obj (op x) from M.carrier.val.map n.op (b' j))) ∧
        ∀ j, h.appTop (r (.inr j)) = n.base.appTop (r' j) := by
  intro S M p₁ p₂ y x t v Z f F hb s h₁ h₂ b' hb' inj evG a evL split
  obtain ⟨H, α, cart, ha⟩ := coneSpecialization_secondArrow i A he L.proj q z G.proj hp χ c τ n hn l hl k hk hb
  let ρ := (map G.proj).map (χ.inv.app y) ≫ eqToHom H.symm
  let γ := ρ ≫ (map L.proj).map α
  have hγ : γ.base = α.base := ha.1
  have hw : γ ≫ k = f := ha.2
  refine ⟨α.base, cart, ?_, ?_⟩
  · rw [← hγ]
    exact congrArg (fun g => g.base) hw
  refine coneSpecialization_secondSum Q U G H (χ.hom.app y) n l b d' v s h₁ h₂ b' hb'
    (fun j => α.base.appTop (r j)) (fun j => n.base.appTop (r' j)) inj
    ((G.universal.2 n.op).symm.trans evG) a ?_ (split _)
  have hv := evL γ
  rw [hw, hγ] at hv
  have hi : inv (χ.hom.app y) = χ.inv.app y := by simp
  rw [hi]
  refine Eq.trans ?_ hv
  have hh := congrArg (fun g => g.hom (L.universal.1 (op (schemePointObject τ))))
    (S.carrier.val.presheaf.map_comp ((map L.proj).map α).op ρ.op)
  exact (congrArg (fun v => S.carrier.val.map ρ.op v) (L.universal.2 α.op).symm).trans hh.symm

end HodgeAtoms.Stack
