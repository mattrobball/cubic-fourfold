module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_rebuild_seed
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _ f g

/-- Rebuild the product over the prestable bases with the given
reindexed virtual classes, retaining every projection and the top cycle. -/
theorem BigJAssembly.ArmCycles.rebuild {m : ℕ} (B : Fin (m+1) → StackOver S₀)
    (V : ∀ j, Σ d : ℤ, rationalChowGroup (B j).X d)
    (cyc : Σ d : ℤ, rationalChowGroup
      (bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
        (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
        (fun j => toBaseHomL (B j.castSucc))).1.X d)
    (h : BigJAssembly.ArmCycles B V cyc)
    (hB : ∀ i, IsSeparatedDMFiniteType (B i))
    {A : Fin (m+1) → StackOver S₀} {t : Fin (m+1) → ℤ}
    (hA : ∀ i, SmoothAlgebraicStackOfDimension (A i) (t i))
    (f : ∀ i, StackOver.Hom (B i) (A i))
    (E : ∀ i, RelativePerfectObstructionTheory (f i).left (hB i).1 (hA i).1)
    {s₁ s₀ : Fin (m+1) → ℕ}
    (H : ∀ i, BehrendFantechiConeWitness (hB i) (hA i) (f i) (E i) (s₁ i) (s₀ i))
    (deg : ∀ i, t i + (s₀ i : ℤ) - s₁ i = (V i).1)
    (value : ∀ i, rationalChowReindex (deg i)
      (behrendFantechiVirtualClass (hB i) (hA i) (f i) (E i) (H i)) = (V i).2) :
    let I := (Σ k : ℕ, Fin k → Fin m) ⊕ Fin (m+1)
    let u : ∀ k : ℕ, (Fin k → Fin m) → I := fun k e => Sum.inl ⟨k,e⟩
    let v : Fin (m+1) → I := Sum.inr
    let l := Fin.last m
    let model := fun (k : ℕ) (e : Fin k → Fin m) =>
      bigJFixedOrderedMatching (C := B l) (F := baseStackL S₀) (fun j => B (e j).castSucc)
        (fun _ => toBaseHomL (B l)) (fun j => toBaseHomL (B (e j).castSucc))
    let X := fun k e => (model k e).1
    let w := fun k e => (model k e).2.2
    let c := fun k e => (model k e).2.1
    let M : I → StackOver S₀ := Sum.elim (fun z => X z.1 z.2) B
    ∃ (dm : ∀ i, IsSeparatedDMFiniteType (M i))
      (_pr : ∀ i, dmFiniteTypeProperStacks.IsProperStack (M i))
    (p : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (u k (fun i => e i.succ))))
    (q : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (v (e 0).castSucc)))
    (sq : ∀ k e, IsTwoCartesian (p k e).left (q k e).left
      (M (u k (fun i => e i.succ))).toBase (M (v (e 0).castSucc)).toBase),
    let C' := fun k e => Σ d : ℤ, rationalChowGroup (X k e).X d
    ∃ (D₀ : ∀ k e, C' k e),
    (∀ k e, w (k+1) e 0 = q k e ∧
      (∀ i : Fin k, w (k+1) e i.succ = cmp(p k e,w k (fun j => e j.succ) i)) ∧
      c (k+1) e = cmp(p k e,c k (fun j => e j.succ))) ∧
    D₀ m id = cyc ∧
    ∃ TH : ∀ k e, BigJProductTheory (hB l) (fun j => hB (e j).castSucc) (hA l) (E l)
        (fun j => hA (e j).castSucc) (fun j => E (e j).castSucc) (s₁ l) (s₀ l)
        (fun j => s₁ (e j).castSucc) (fun j => s₀ (e j).castSucc) (dm (u k e))
        (c k e) (w k e) (D₀ k e),
      (∀ e, IsIso (TH 0 e).seed.arrow ∧ (TH 0 e).D = A l ∧ HEq (TH 0 e).k (f l) ∧
        HEq (TH 0 e).G (E l) ∧ HEq (TH 0 e).seed (TheorySummand.refl (E l))) ∧
      ∀ k (e : Fin (k+1) → Fin m),
        ∃ (L : TheorySummand (TH k fun j => e j.succ).G (TH (k+1) e).G (p k e).left)
          (R : TheorySummand (E (e 0).castSucc) (TH (k+1) e).G (q k e).left),
          L.IsSum R ∧ L.IsProduct R := by
  intro I u v l model X w c M
  obtain ⟨dm,pr,p,q,sq,D₀,hproj,hprod,hseed,htop⟩ := h.out
  have eq (i : Fin (m+1)) : V i =
      ⟨_, behrendFantechiVirtualClass (hB i) (hA i) (f i) (E i) (H i)⟩ :=
    Sigma.ext (deg i).symm ((heq_of_eq (value i).symm).trans (rationalChowReindex_heq (deg i) _))
  refine ⟨dm,pr,p,q,sq,D₀,hproj,htop,?_⟩
  exact bigJFixed_product_rebuild_seed (fun j : Fin m => B j.castSucc) (hB l)
    (fun j => hB j.castSucc) (hA l) (f l) (E l) (H l) (fun j => hA j.castSucc)
    (fun j => f j.castSucc) (fun j => E j.castSucc) (fun j => H j.castSucc)
    (fun k e => dm (u k e)) D₀ (V l) (fun j => V j.castSucc) p q sq
    (eq l) (fun j => eq j.castSucc) hseed hproj hprod

end HodgeAtoms
