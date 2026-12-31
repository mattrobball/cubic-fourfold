module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_transport.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- After comparison with the kernel bundle chart, the complementary
coordinates give the cone section, while the kernel coordinates come
unchanged from the base of the cone. -/
theorem coneSpecialization_secondSum {W : StackInGroupoids.{0}} {hW : IsDeligneMumford W}
    {c : ℕ} (Q U : StackFiniteLocallyFreeModule W)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W hW c U)
    {x y w : G.total.toSchPseudofunctor.CoGrothendieck}
    {t u : W.toSchPseudofunctor.CoGrothendieck} (h : t = (map G.proj).obj y)
    (χ : y ⟶ x) [IsIso χ] (n : x ⟶ w) (l : (map G.proj).obj w ⟶ u)
    {σ δ : Type} [Fintype σ] [Fintype δ]
    (b : σ → Q.carrier.val.obj (op u)) (d : δ → U.carrier.val.obj (op u)) :
    let L := stackFiniteLocallyFree_biprod Q U
    let M := stackFiniteLocallyFree_pullback G.proj Q
    let p := stackFiniteLocallyFree_biprod_fst Q U
    let q := stackFiniteLocallyFree_biprod_snd Q U
    let ρ := (map G.proj).map (inv χ) ≫ eqToHom h.symm
    let z := op ((map G.proj).obj x)
    let f := (map G.proj).map n ≫ l
    let F := fun r : δ → Γ(x.base, ⊤) =>
      ∑ i, r i • (show U.carrier.val.obj z from U.carrier.val.map f.op (d i))
    ∀ (v : L.carrier.val.obj (op t)) (s : M.carrier.val.obj (op x))
      (_ : HEq (p.val.app (op t) v) (M.carrier.val.map χ.op s))
      (_ : HEq (q.val.app (op t) v) (G.universal.1 (op y)))
      (b' : σ → M.carrier.val.obj (op w)) (_ : ∀ i, HEq (b' i) (Q.carrier.val.map l.op (b i)))
      (r : σ ⊕ δ → Γ(x.base, ⊤)) (r' : δ → Γ(x.base, ⊤))
      (_ : Function.Injective F) (_ : G.universal.1 (op x) = -F r')
      (a : σ ⊕ δ → L.carrier.val.obj (op u)),
      let v' := -(∑ i, r i • (show L.carrier.val.obj z from L.carrier.val.map f.op (a i)))
      L.carrier.val.map ρ.op v = v' →
      (p.val.app z v' =
        -(∑ i, r (.inl i) • (show Q.carrier.val.obj z from Q.carrier.val.map f.op (b i))) ∧
        q.val.app z v' = -F (fun i => r (.inr i))) →
      s = -(∑ i, r (.inl i) • (show M.carrier.val.obj (op x) from M.carrier.val.map n.op (b' i))) ∧
      ∀ i, r (.inr i) = r' i := by
  intro L M p q ρ z f F v s hp hq b' hb r r' inj ev a v' e split
  obtain ⟨h₁,h₂⟩ := coneSpecialization_sumTransport Q U G h χ v s hp hq
  change HEq (p.val.app z (L.carrier.val.map ρ.op v)) s at h₁
  change q.val.app z (L.carrier.val.map ρ.op v) = _ at h₂
  rw [e, split.1] at h₁
  rw [e, split.2, ev] at h₂
  refine ⟨(eq_of_heq h₁).symm.trans ?_, congrFun (inj (neg_injective h₂))⟩
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Q.carrier.val.map l.op (b i) = b' i := eq_of_heq (hb i).symm
  have hmap := congrArg (fun g => g.hom (b i))
    (Q.carrier.val.presheaf.map_comp l.op ((map G.proj).map n).op)
  exact congrArg (fun v : Q.carrier.val.obj z => r (.inl i) • v)
    (hmap.trans (congrArg (fun v => M.carrier.val.map n.op v) he))

end HodgeAtoms.Stack
