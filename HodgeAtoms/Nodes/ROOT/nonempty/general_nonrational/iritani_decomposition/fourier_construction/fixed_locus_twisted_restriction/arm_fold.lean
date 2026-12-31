module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_sum_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_stabilize

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "Arr" => StackInGroupoids.Hom
local notation "Cell(" f "," g ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory f g
local notation "PB(" f "," B ")" => stackFiniteLocallyFree_pullback f B
local notation "Et(" F ")" => stackFiniteLocallyFree_toEtale F
local notation "Vec" => StackFiniteLocallyFreeModule

/-- After any pullback, the recursive bundle on an ordered product realizes
the sum of the projected bundles, with the seed arm in the last position. -/
theorem bigJFixed_arm_fold {m : ℕ} (Y : Fin (m+1) → StackInGroupoids.{0})
    (B : ∀ i, Vec (Y i))
    (H : ∀ k : ℕ, (Fin k → Fin m) → StackInGroupoids.{0})
    (W : ∀ k e, Vec (H k e)) :
    let l := Fin.last m
    ∀ (c : ∀ k e, Arr (H k e) (Y l))
      (w : ∀ k e (i : Fin k), Arr (H k e) (Y (e i).castSucc))
      (p : ∀ k (e : Fin (k+1) → Fin m), Arr (H (k+1) e) (H k (fun i => e i.succ)))
      (q : ∀ k (e : Fin (k+1) → Fin m), Arr (H (k+1) e) (Y (e 0).castSucc)),
    (∀ e, H 0 e = Y l ∧ HEq (c 0 e) (𝟙 (Y l).toSchPseudofunctor) ∧ HEq (W 0 e) (B l)) →
    (∀ k (e : Fin (k+1) → Fin m),
      let t := fun i : Fin k => e i.succ
      W (k+1) e = stackFiniteLocallyFree_biprod (PB(p k e,W k t)) (PB(q k e,B (e 0).castSucc)) ∧
      Nonempty Cell((p k e).vcomp (c k t),c (k+1) e) ∧
      Nonempty Cell(q k e,w (k+1) e 0) ∧
      ∀ i : Fin k, Nonempty Cell((p k e).vcomp (w k t i),w (k+1) e i.succ)) →
    ∀ (D : StackInGroupoids.{0}) (k : ℕ) (e : Fin k → Fin m)
      (j : Arr D (H k e)) (a : Arr D (Y l)) (b : ∀ i, Arr D (Y (e i).castSucc)),
    Nonempty Cell(j.vcomp (c k e),a) →
    (∀ i, Nonempty Cell(j.vcomp (w k e i),b i)) →
    let row := fun i => PB(b i,B (e i).castSucc)
    Nonempty (Et(PB(j,W k e)) ≅ Et(((List.ofFn row) ++ [PB(a,B l)]).foldr
      stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero D))) := by
  intro l c w p q seed step D k
  have first {X Z : StackInGroupoids.{0}} (f : Arr X Z) (U : Vec X) (V : Vec Z)
      (h : X = Z) (hf : HEq f (𝟙 Z.toSchPseudofunctor)) (hU : HEq U V) (j : Arr D X)
      (a : Arr D Z) (ha : Nonempty Cell(j.vcomp f,a)) :
      Nonempty (Et(PB(j,U)) ≅ Et(stackFiniteLocallyFree_biprod (PB(a,V)) (stackFiniteLocallyFree_zero D))) := by
    subst X
    cases eq_of_heq hf
    cases eq_of_heq hU
    obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso j
      (𝟙 Z.toSchPseudofunctor) a ha.some V
    rw [stackFiniteLocallyFree_pullback_id_eq] at e
    obtain ⟨s⟩ := toEtale_biprod_iso (PB(a,V)) (stackFiniteLocallyFree_zero D)
    have u : Et(PB(a,V)) ≅ Et(PB(a,V)) ⊞ Et(stackFiniteLocallyFree_zero D) :=
      ⟨biprod.inl,biprod.fst,biprod.inl_fst,by
        apply biprod.hom_ext
        · rw [Category.assoc,biprod.inl_fst,Category.comp_id,Category.id_comp]
        · exact (bigJFixed_zero_etale D).1.eq_of_tgt _ _⟩
    exact ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIso e ≪≫ u ≪≫ s.symm⟩
  induction k with
  | zero =>
    intro e j a b ha hb row
    rw [List.ofFn_zero,List.nil_append,List.foldr_cons,List.foldr_nil]
    exact first _ _ _ (seed e).1 (seed e).2.1 (seed e).2.2 j a ha
  | succ k ih =>
    intro e j a b ha hb row
    let t := fun i : Fin k => e i.succ
    obtain ⟨hW,⟨hc⟩,⟨hq⟩,hw⟩ := step k e
    obtain ⟨tail⟩ := ih t (j.vcomp (p k e)) a (fun i => b i.succ)
      ⟨Bicategory.associator (B := SchPseudofunctor.{0}) j (p k e) (c k t) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j hc ≪≫ ha.some⟩
      (fun i => ⟨Bicategory.associator (B := SchPseudofunctor.{0}) j (p k e) (w k t i) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j (hw i).some ≪≫ (hb i.succ).some⟩)
    obtain ⟨left⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso j (p k e)
      (j.vcomp (p k e)) (Iso.refl _) (W k t)
    obtain ⟨right⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso j (q k e)
      (b 0) (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j hq ≪≫ (hb 0).some) (B (e 0).castSucc)
    rw [hW,List.ofFn_succ,List.cons_append,List.foldr_cons]
    refine ⟨(bigJFixed_pullback_biprod_toEtale_iso j _ _).some ≪≫ biprod.braiding _ _ ≪≫
      biprod.mapIso (stackFiniteLocallyFree_toEtaleIso_of_carrierIso right)
        (stackFiniteLocallyFree_toEtaleIso_of_carrierIso left ≪≫ tail) ≪≫
      (toEtale_biprod_iso _ _).some.symm⟩

end HodgeAtoms.Stack
