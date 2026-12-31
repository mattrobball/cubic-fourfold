module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_reindex
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
local notation "dn[" b "]" => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
local notation "tw(" Q "," π "," E "," b ")" => stackFiniteLocallyFree_tensor (PB π E)
    (PB (stackActionQuotientForget Tgrp (Q).stack (Q).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm b))


local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open MarkedCurveSections CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "G₀" => splitTorusOver Ground (ULift.{0} (Fin 1))
local notation "ρ" => (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom
local notation "mon(" Q "," z "," κ ")" => fun R u =>
    (Scheme.Γ.map ((((Q).toBase.vcomp (schemeStackMap (Over.Hom.left z))).app
      ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial Ground κ)


/-- The labels of the ordered gluing carry the survivors of the joint
recursion to the character lines and the unweighted output on the tower. -/
theorem bigJFixed_positive_survivors {Q : StackOver Ground} {A D : StackInGroupoids.{0}}
    {m n h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (inc : StackInGroupoids.Hom Q.X A) (x : St Q.X ⟶ St D) (v : x ≅ x)
    (b : St D ⟶ markedCurveStack (h+1))
    (z : Over.mk (𝟙 Ground) ⟶ (G₀).X)
    (C : Fin (m+1) → StackFiniteLocallyFreeModule A)
    (B : Fin h → StackFiniteLocallyFreeModule A) (χ : Fin h → Wt) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let count := fun j => (slots (u j)).card
    let free := (Finset.univ.map u)ᶜ
    ∀ (E : ∀ j, Fin (count j+1) → StackFiniteLocallyFreeModule A)
      (w : ∀ j, Fin (count j+1) → Wt),
    (∀ j (i : Fin (count j)), B (ord (u j) i) = E j i.castSucc ∧ χ (ord (u j) i) = w j i.castSucc) →
    (∀ i, σ i ∈ free → B i = C (σ i).castSucc ∧ χ i = 0) →
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => count j+1)
    let L := Fin.cons (α := fun l => Fin (N l) → StackFiniteLocallyFreeModule Q.X)
      (fun i => PB inc (C i)) (fun j i => PB inc (E j i))
    let r := Fin.cons (α := fun l => Fin (N l) → ∀ R : CommRingCat.{0},
        (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
      (fun _ _ _ => 1) (fun j i => mon(Q,z,dn[w j i]))
    ∀ (part : Fin (h+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h) = ⟨0,Fin.last m⟩ →
    (∀ a : Fin h, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) →
    (∀ j (a : Fin (count j)), code (ord (u j) a).castSucc = ⟨j.succ,a.castSucc⟩) →
    (∀ j, BigJFixedSurvivor x v b j (L (part j) (lab j)) (r (part j) (lab j))) →
    (∀ i : Fin h, BigJFixedSurvivor x v b i.castSucc (PB inc (B i)) (mon(Q,z,dn[χ i]))) ∧
    BigJFixedSurvivor x v b (Fin.last h) (PB inc (C (Fin.last m))) (fun _ _ => 1) := by
  intro slots ord count free E w arm cen N L r part lab code last hc he surv
  have move (i) (p : Σ j, Fin (N j)) (e : code i = p) :
      BigJFixedSurvivor x v b i (L p.1 p.2) (r p.1 p.2) := by
    subst p
    exact surv i
  refine ⟨bigJFixed_positive_reindex (Q := Q) u σ inc x v b z C B χ
    (fun j i => E j i.castSucc) (fun j i => w j i.castSucc) arm cen ?_ ?_, move _ _ last⟩
  · intro i hi
    exact move _ _ (hc i (by simpa [free,Set.mem_range] using hi))
  · intro j a
    exact move _ _ (he j a)

end HodgeAtoms.Stack
