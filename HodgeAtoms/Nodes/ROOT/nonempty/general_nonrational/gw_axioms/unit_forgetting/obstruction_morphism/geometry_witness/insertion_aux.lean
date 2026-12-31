module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- Dropping markings disjoint from the section preserves the geometry of insertion. -/
@[blueprint "HodgeAtoms.Stack.extraMarkGeometric_reindex"]
theorem extraMarkGeometric_reindex {K : Type u} [Field K] {n r : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) (r+1)}
    {Q : PointedPrestableFamily (Spec (.of K)) r}
    {c : P.total ⟶ Q.total} {δ : Spec (.of K) ⟶ Q.total}
    {extra : Set P.total → {Z : Scheme.{u}} → (Z ⟶ P.total) → Set P.total → Prop}
    (h : ExtraMarkGeometricFiberDescription P Q c δ 0 Fin.succ extra)
    (e : Fin n ↪ Fin r) (d : Fin (n+1) ↪ Fin (r+1))
    (h0 : d 0 = 0) (hs : ∀ j, d j.succ = (e j).succ)
    (ha : ∀ j, Q.marking j (IsLocalRing.closedPoint K) = δ (IsLocalRing.closedPoint K) →
      j ∈ Set.range e) :
    ExtraMarkGeometricFiberDescription (P.reindex d) (Q.reindex e) c δ 0 Fin.succ extra := by
  constructor
  · intro k p hp
    refine h.isIso_of_smooth_unmarked ⟨hp.1, ?_⟩
    rintro ⟨j,hj⟩
    obtain ⟨l,rfl⟩ := ha j hj
    exact hp.2 ⟨l,hj⟩
  · intro k p hp
    obtain ⟨E,hE,hp',hl,hi,hc,hu,hm,hn,hx⟩ :=
      h.exceptional (hp.imp_right (fun ⟨j,hj⟩ => ⟨e j,hj⟩))
    refine ⟨E,hE,hp',hl,?_,hc,hu,?_,hn,hx⟩
    · change P.marking (d 0) k ∈ E
      rwa [h0]
    · intro j hj
      refine ⟨?_, (hm (e j) hj).2⟩
      change P.marking (d j.succ) k ∈ E
      rw [hs]
      exact (hm (e j) hj).1

/-- Auxiliary sections missing the extra section may be forgotten in both
families of an extra-mark modification. -/
@[blueprint "HodgeAtoms.Stack.extraMark_reindex"]
theorem extraMark_reindex {S : Scheme.{u}} {n r : ℕ}
    (P : PointedPrestableFamily S (r+1)) (Q : PointedPrestableFamily S r)
    (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
    (δ : S ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 _)
    (h : extraMarkFiberDescription (Nat.succ_pos r)
      (PrestableMap.const (q := 𝟙 S) P (𝟙 _) (by simp))
      (PrestableMap.const (q := 𝟙 S) Q (𝟙 _) (by simp)) (Iso.refl _) c hc δ hδ)
    (e : Fin n ↪ Fin r) (d : Fin (n+1) ↪ Fin (r+1))
    (h0 : d 0 = 0) (hs : ∀ j, d j.succ = (e j).succ)
    (ha : ∀ (s : S) j, Q.marking j s = δ s → j ∈ Set.range e) :
    extraMarkFiberDescription (Nat.succ_pos n)
      (PrestableMap.const (q := 𝟙 S) (P.reindex d) (𝟙 _) (by simp))
      (PrestableMap.const (q := 𝟙 S) (Q.reindex e) (𝟙 _) (by simp)) (Iso.refl _) c hc δ hδ := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mp h
  refine (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mpr ⟨h1,h2,?_,?_,?_⟩
  · change P.marking (d 0) ≫ c = δ
    rw [h0]
    exact h3
  · intro i
    change P.marking (d i.succ) ≫ c = Q.marking (e i)
    rw [hs]
    exact h4 (e i)
  · intro K _ _ t
    refine extraMarkGeometric_reindex (h5 K t) e d h0 hs ?_
    intro j hj
    let k := IsLocalRing.closedPoint K
    apply ha (t k) j
    have hfst := congrArg (pullback.fst Q.toBase t) hj
    have a := congrArg (fun f : Spec (.of K) ⟶ Q.total => f k) (Q.pullback_marking_fst t j)
    have b := congrArg (fun f : Spec (.of K) ⟶ Q.total => f k)
      (pullback.lift_fst (f := Q.toBase) (g := t) (t ≫ δ) (𝟙 _)
        (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]))
    exact a.symm.trans (hfst.trans b)

end HodgeAtoms.Stack
