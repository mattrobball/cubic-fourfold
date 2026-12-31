module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import Mathlib.Topology.Connected.Basic
import TauCeti.AlgebraicGeometry.Limits.Coproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.h1_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.h1_pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.two_colour_pushout

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Stack

/-- Over a field `K`, gluing a nonempty finite connected tree of connected schemes with vanishing
`H¹(O)` along pairwise disjoint `K`-rational sections yields a connected scheme with vanishing
`H¹(O)`. -/
theorem gluedOverField_D1 {K : Type u} [Field K] {m : ℕ} (X : Fin m → Scheme.{u})
    (π : ∀ i, X i ⟶ Spec (.of K))
    (hm : Nonempty (Fin m))
    {W : Type u} [Finite W]
    (src tgt : W → Fin m)
    (s : ∀ w, Spec (.of K) ⟶ X (src w)) (t : ∀ w, Spec (.of K) ⟶ X (tgt w))
    (hs : ∀ w, s w ≫ π (src w) = 𝟙 (Spec (.of K)))
    (ht : ∀ w, t w ≫ π (tgt w) = 𝟙 (Spec (.of K)))
    [∀ w, IsClosedImmersion (s w)] [∀ w, IsClosedImmersion (t w)]
    (hss : ∀ w w' (p p' : Spec (.of K)), (⟨src w, s w p⟩ : Σ i, X i) = ⟨src w', s w' p'⟩ → w = w')
    (htt : ∀ w w' (p p' : Spec (.of K)), (⟨tgt w, t w p⟩ : Σ i, X i) = ⟨tgt w', t w' p'⟩ → w = w')
    (hst : ∀ w w' (p p' : Spec (.of K)), (⟨src w, s w p⟩ : Σ i, X i) ≠ ⟨tgt w', t w' p'⟩)
    (hconn : ∀ i j : Fin m, Relation.ReflTransGen
      (fun a b => ∃ w, (src w = a ∧ tgt w = b) ∨ (src w = b ∧ tgt w = a)) i j)
    (htree : ∀ (κ : Type u) [Field κ] (b : W → κ),
      ∃ a : Fin m → κ, ∀ w, a (src w) - a (tgt w) = b w)
    (hXconn : ∀ i, ConnectedSpace (X i))
    (hXH1 : ∀ i, Subsingleton (Cohomology (SheafOfModules.unit (X i).ringCatSheaf) 1))
    (Q : Scheme.{u}) (πQ : Q ⟶ Spec (.of K)) (ι : ∀ i, X i ⟶ Q)
    (_hover : ∀ i, ι i ≫ πQ = π i)
    (hident : ∀ w, s w ≫ ι (src w) = t w ≫ ι (tgt w))
    (hdesc : ∀ (Z : Scheme.{u}) (f : ∀ i, X i ⟶ Z),
      (∀ w, s w ≫ f (src w) = t w ≫ f (tgt w)) → ∃ φ : Q ⟶ Z, ∀ i, ι i ≫ φ = f i)
    (hunique : ∀ (Z : Scheme.{u}) (φ ψ : Q ⟶ Z), (∀ i, ι i ≫ φ = ι i ≫ ψ) → φ = ψ) :
    ConnectedSpace Q ∧
    Subsingleton (Cohomology (SheafOfModules.unit Q.ringCatSheaf) 1) := by
  classical
  obtain ⟨c, hc⟩ := twoColourPushout_C0 src tgt htree
  obtain ⟨σ, hσclosed, hpo, hσ_src, hσ_tgt⟩ :=
    twoColourPushout_C1 X src tgt s t c hc hss htt hst Q ι hident hdesc hunique
  have : IsClosedImmersion (σ true) := hσclosed true
  have : IsClosedImmersion (σ false) := hσclosed false
  obtain ⟨_, _, _, hcov⟩ := pushoutBasic_A4 (S := Spec (.of K)) hpo
  constructor
  · -- Connectedness of `Q`
    have huniv : (⋃ i : Fin m, Set.range (ι i)) = Set.univ := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases hcov q with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨k, x, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective
          (fun k : {k : Fin m // c k = true} => X k.1) y
        refine ⟨k.1, x, ?_⟩
        rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
      · obtain ⟨k, x, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective
          (fun k : {k : Fin m // c k = false} => X k.1) y
        refine ⟨k.1, x, ?_⟩
        rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    have hSpecNE : Nonempty ↥(Spec (CommRingCat.of K)) :=
      ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)⟩
    obtain ⟨p0⟩ := hSpecNE
    have hci : ∀ i : Fin m, _root_.IsConnected (Set.range (ι i)) := fun i => by
      have := hXconn i
      exact isConnected_range (ι i).base.hom.continuous
    have hstep : ∀ a b : Fin m,
        (∃ w, (src w = a ∧ tgt w = b) ∨ (src w = b ∧ tgt w = a)) →
        (Set.range (ι a) ∩ Set.range (ι b)).Nonempty := by
      rintro a b ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨(s w ≫ ι (src w)) p0, ⟨s w p0, rfl⟩, ⟨t w p0, ?_⟩⟩
        exact (congrArg (fun f : Spec (.of K) ⟶ Q => f p0) (hident w)).symm
      · refine ⟨(t w ≫ ι (tgt w)) p0, ⟨t w p0, rfl⟩, ⟨s w p0, ?_⟩⟩
        exact congrArg (fun f : Spec (.of K) ⟶ Q => f p0) (hident w)
    have hrel : ∀ i j : Fin m,
        Relation.ReflTransGen (fun a b : Fin m => (Set.range (ι a) ∩ Set.range (ι b)).Nonempty)
          i j := fun i j => Relation.ReflTransGen.mono hstep i j (hconn i j)
    have hUnionConn : _root_.IsConnected (⋃ i : Fin m, Set.range (ι i)) :=
      IsConnected.iUnion_of_reflTransGen hci hrel
    rw [huniv] at hUnionConn
    exact connectedSpace_iff_univ.mpr hUnionConn
  · -- Vanishing of `H¹(Q, O_Q)`
    have hEtrue : Subsingleton
        (Cohomology (SheafOfModules.unit (∐ fun k : {k : Fin m // c k = true} => X k.1).ringCatSheaf) 1) :=
      h1Pieces_B2 (fun k : {k : Fin m // c k = true} => X k.1) (fun k => π k.1) (fun k => hXH1 k.1)
    have hEfalse : Subsingleton
        (Cohomology (SheafOfModules.unit (∐ fun k : {k : Fin m // c k = false} => X k.1).ringCatSheaf) 1) :=
      h1Pieces_B2 (fun k : {k : Fin m // c k = false} => X k.1) (fun k => π k.1) (fun k => hXH1 k.1)
    have hZ : ∀ c0 : Γ(∐ fun _ : W => Spec (.of K), ⊤),
        ∃ (x : Γ(∐ fun k : {k : Fin m // c k = true} => X k.1, ⊤))
          (y : Γ(∐ fun k : {k : Fin m // c k = false} => X k.1, ⊤)),
          (σ true).appTop x = c0 + (σ false).appTop y := by
      intro c0
      let eK := Scheme.ΓSpecIso (CommRingCat.of K)
      let β : W → K := fun w => eK.hom ((Sigma.ι (fun _ : W => Spec (.of K)) w).appTop c0)
      let b : W → K := fun w => if c (src w) = true then β w else -β w
      obtain ⟨a, ha⟩ := htree K b
      obtain ⟨x, hx⟩ := h1Pieces_B4 (fun k : {k : Fin m // c k = true} => X k.1)
        (fun k => π k.1) (fun k => (π k.1).appTop (eK.inv (a k.1)))
      obtain ⟨y, hy⟩ := h1Pieces_B4 (fun k : {k : Fin m // c k = false} => X k.1)
        (fun k => π k.1) (fun k => (π k.1).appTop (eK.inv (a k.1)))
      refine ⟨x, y, ?_⟩
      apply Scheme.OpenCover.ext_elem _ _
        (AlgebraicGeometry.sigmaOpenCover (fun _ : W => Spec (.of K)))
      intro w
      change (Sigma.ι (fun _ : W => Spec (.of K)) w).appTop ((σ true).appTop x) =
        (Sigma.ι (fun _ : W => Spec (.of K)) w).appTop (c0 + (σ false).appTop y)
      rw [map_add]
      have hcomp_app : ∀ (b0 : Bool)
          (z : Γ(∐ fun k : {k : Fin m // c k = b0} => X k.1, ⊤)),
          (Sigma.ι (fun _ : W => Spec (.of K)) w).appTop ((σ b0).appTop z) =
            (Sigma.ι (fun _ : W => Spec (.of K)) w ≫ σ b0).appTop z := by
        intro b0 z
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      rw [hcomp_app true x, hcomp_app false y]
      have hc0 : (Sigma.ι (fun _ : W => Spec (.of K)) w).appTop c0 = eK.inv (β w) := by
        dsimp only [β]
        simp
      have hsec : ∀ {X₀ : Scheme.{u}} (p₀ : X₀ ⟶ Spec (.of K)) (u : Spec (.of K) ⟶ X₀),
          u ≫ p₀ = 𝟙 (Spec (.of K)) → ∀ r : K, u.appTop (p₀.appTop (eK.inv r)) = eK.inv r := by
        intro X₀ p₀ u hu r
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hu, Scheme.Hom.id_appTop]
        rfl
      rw [hc0]
      cases hsrc : c (src w)
      · have htgt : c (tgt w) = true := by rw [hc w, hsrc]; rfl
        rw [hσ_tgt true w htgt, hσ_src false w hsrc]
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          CommRingCat.comp_apply, hx ⟨tgt w, htgt⟩, hy ⟨src w, hsrc⟩]
        rw [hsec (π (tgt w)) (t w) (ht w), hsec (π (src w)) (s w) (hs w)]
        have hbw : a (tgt w) = β w + a (src w) := by
          have hw := ha w
          dsimp only [b] at hw
          simp only [hsrc, Bool.false_eq_true, ↓reduceIte] at hw
          have hsub : a (tgt w) - a (src w) = β w :=
            (neg_sub (a (src w)) (a (tgt w))).symm.trans
              ((congrArg Neg.neg hw).trans (neg_neg (β w)))
          exact eq_add_of_sub_eq hsub
        rw [hbw, map_add]
      · have htgt : c (tgt w) = false := by rw [hc w, hsrc]; rfl
        rw [hσ_src true w hsrc, hσ_tgt false w htgt]
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          CommRingCat.comp_apply, hx ⟨src w, hsrc⟩, hy ⟨tgt w, htgt⟩]
        rw [hsec (π (src w)) (s w) (hs w), hsec (π (tgt w)) (t w) (ht w)]
        have hbw : a (src w) = β w + a (tgt w) := by
          have hw := ha w
          dsimp only [b] at hw
          simp only [hsrc, ↓reduceIte] at hw
          exact eq_add_of_sub_eq hw
        rw [hbw, map_add]
    exact h1Pushout_B3 hpo πQ hEtrue hEfalse hZ

end HodgeAtoms.Stack
