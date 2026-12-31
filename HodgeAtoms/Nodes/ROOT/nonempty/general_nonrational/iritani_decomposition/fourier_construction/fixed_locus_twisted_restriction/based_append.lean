module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_cut.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_transition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_cut_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_attach
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain_ops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_restart

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated


/-- Append one arm to a chain, using the same last summand
splitting for the obstruction square and the extension under the centre. -/
theorem bigJFixed_based_append {Q : StackInGroupoids.{0}} {n : ℕ}
    {X U A G G₁ P P₁ : D[Q]} {B : Fin (n+2) → D[Q]} (src : Prop)
    (Pi Gi : Fin (n+2) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i)
    (li : ∀ i, Gi i ⟶ Gi i) (ψi : ∀ i, complexDual (B i) ⟶ Gi i)
    (pi : ∀ i, X ⟶ Gi i) (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧)
    {p : X ⟶ G} {t : G ⟶ P} {l : G ⟶ G} {ψ : complexDual U ⟶ G}
    {p₁ : X ⟶ G₁} {t₁ : G₁ ⟶ P₁} {l₁ : G₁ ⟶ G₁} {ψ₁ : complexDual A ⟶ G₁}
    {I : Type*} (s : I → ∀ X : D[Q], X ⟶ X) (L : Fin (n+1) → I → D[Q])
    (nat : ∀ ι {X Y : D[Q]} (f : X ⟶ Y), s ι X ≫ f = f ≫ s ι Y)
    (good : ∀ A B : D[Q], A.IsGE (-1) → B.IsGE (-1) → (A ⊞ B).IsGE (-1))
    (last : (Pi (Fin.last (n+1))).IsGE (-1)) (first : P₁.IsGE (-1))
    (tr : Triangle.mk (pi (Fin.last (n+1))) (τ (Fin.last (n+1))) (mi (Fin.last (n+1))) ∈
      distTriang D[Q])
    (reg : src → ∀ d : P₁ ⟶ P₁, ∃ z : ℤ, IsIso (𝟙 P₁ + z • d) ∧ IsIso (𝟙 P₁ + (1-z) • d))
    {res : ∀ i, U ⟶ B i} {r₁ : ∀ i : Fin (n+1), A ⟶ B i.castSucc}
    {a : U ⟶ A} {b : U ⟶ B (Fin.last (n+1))}
    (hs : ∀ i : Fin (n+1), res i.castSucc = a ≫ r₁ i) (hb : res (Fin.last (n+1)) = b)
    (step : bigJFixed_based_cut s (L (Fin.last n)) p t l ψ p₁ t₁ l₁ ψ₁
      (τ (Fin.last (n+1))) (li (Fin.last (n+1))) (ψi (Fin.last (n+1))) (mi (Fin.last (n+1))) a b)
    (ih : bigJFixed_based_chain src (fun i => B i.castSucc) (fun i => Pi i.castSucc)
      (fun i => Gi i.castSucc) (fun i => τ i.castSucc) (fun i => li i.castSucc)
      (fun i => ψi i.castSucc) (fun i => pi i.castSucc) (fun i => mi i.castSucc)
      p₁ t₁ l₁ ψ₁ s (fun j => L j.castSucc) r₁) :
    bigJFixed_based_chain src B Pi Gi τ li ψi pi mi p t l ψ s L res := by
  obtain ⟨G',P',R,V,e,f,t',l',k,u,c,r,j,c₁,c₂,ht,hl,hcut,hj,hl₁,hl₂,h₁,h₂,hp,hv⟩ :=
    (bigJFixed_based_cut_iff ..).mp step
  obtain ⟨_,hr,ext⟩ := (bigJFixed_domain_transition_iff ..).mp hcut
  refine (bigJFixed_based_chain_iff ..).mpr fun ι => ?_
  obtain ⟨d,hd,path⟩ := (bigJFixed_based_chain_iff ..).mp ih ι
  obtain ⟨ch,eq⟩ := (bigJFixed_coupled_iff ..).mp hd
  obtain ⟨Ξ,hΞ,hL,chain⟩ := ext Pi Gi τ li last j hj hl₁ hl₂ ι ch
  refine ⟨f.hom ≫ ((r ≫ j.inv ≫ biprod.map d (𝟙 _)) ≫ Ξ.hom),?_,fun hsrc => ?_⟩
  · rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    obtain ⟨ha,hb'⟩ := bigJFixed_domain_cut_pair hr hj h₁ h₂
    have he := bigJFixed_domain_attach Pi ((ψ ≫ e.hom) ≫ t') (ψ₁ ≫ t₁)
      (fun i => ψi i ≫ τ i) hs hb eq ha hb' hΞ hL
    refine (bigJFixed_coupled_iff ..).mpr
      ⟨bigJFixed_domainChain_restart (nat ι) chain e f ht hl, fun i => ?_⟩
    rw [Category.assoc ψ, reassoc_of% ht, ← Category.assoc ψ, ← Category.assoc (ψ ≫ e.hom), he]
  · obtain ⟨K,a',b',δ,ha',hr',orth,htr,hk₁,hk₂⟩ := bigJFixed_split_transition hcut hj
    obtain ⟨v,hv⟩ := hv (reg hsrc)
    have hzero : res 0 = a ≫ r₁ 0 := hs 0
    have hw : (complexDualMap (res 0) ≫ (ψ ≫ e.hom)) ≫ c =
        (complexDualMap (r₁ 0) ≫ ψ₁) ≫ c₁ := by
      have aux {Z : D[Q]} (z : U ⟶ Z) (z₁ : A ⟶ Z) (hz : z = a ≫ z₁) :
          (complexDualMap z ≫ (ψ ≫ e.hom)) ≫ c = (complexDualMap z₁ ≫ ψ₁) ≫ c₁ := by
        rw [hz, complexDualMap_comp, Category.assoc, Category.assoc, h₁, Category.assoc]
      exact aux _ (r₁ 0) hzero
    refine bigJFixed_extension_restart _ Pi mi (pi 0) (ψi 0) e f rfl ht
      (Category.assoc _ _ _) ?_
    rw [← Category.assoc r]
    exact bigJFixed_extension_step _ good Pi mi (pi 0) (ψi 0) (path hsrc)
      (k ≫ j.inv) ha' hr' hv orth first last htr hk₁ hp hw c₂ tr hk₂ Ξ hΞ hL

end HodgeAtoms.Stack
