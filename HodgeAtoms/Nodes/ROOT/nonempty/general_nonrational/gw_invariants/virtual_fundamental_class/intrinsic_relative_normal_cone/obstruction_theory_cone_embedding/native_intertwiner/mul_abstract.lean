module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {A A' E E' : Type*} [Category* A] [Category* A'] [Category* E] [Category* E']
  {p a : A ⥤ E} {p' a' : A' ⥤ E'} {G : E ⥤ E'} {D : A ⥤ A'}
  {σ : ∀ y, p'.obj (D.obj y) ⟶ G.obj (p.obj y)} {σ' : ∀ y, G.obj (p.obj y) ⟶ p'.obj (D.obj y)}
  {β : ∀ y, G.obj (a.obj y) ⟶ a'.obj (D.obj y)}

/-- Multiplication data compared at one point are compared at every point isomorphic to it. -/
theorem mulTransport_square (hσ : ∀ y, σ y ≫ σ' y = 𝟙 _) (hσ' : ∀ y, σ' y ≫ σ y = 𝟙 _)
    (nσ : ∀ {y z : A} (k : y ⟶ z), p'.map (D.map k) ≫ σ z = σ y ≫ G.map (p.map k))
    (nβ : ∀ {y z : A} (k : y ⟶ z), G.map (a.map k) ≫ β z = β y ≫ a'.map (D.map k))
    {c x : A} {y : A'} (ξ : c ≅ x) (e : D.obj x ≅ y) {m n m₀ n₀ : A} {m' n' m₀' n₀' : A'}
    (j : p.obj x ≅ p.obj m) (l : a.obj x ≅ p.obj n) (s : a.obj m ⟶ a.obj n)
    (j₀ : p.obj c ≅ p.obj m₀) (l₀ : a.obj c ≅ p.obj n₀) (s₀ : a.obj m₀ ⟶ a.obj n₀)
    (j' : p'.obj y ≅ p'.obj m') (l' : a'.obj y ≅ p'.obj n') (s' : a'.obj m' ⟶ a'.obj n')
    (j₀' : p'.obj (D.obj c) ≅ p'.obj m₀') (l₀' : a'.obj (D.obj c) ≅ p'.obj n₀')
    (s₀' : a'.obj m₀' ⟶ a'.obj n₀') (v₁ : m₀ ≅ m) (i₁ : n₀ ≅ n)
    (a₁ : p.map ξ.hom ≫ j.hom = j₀.hom ≫ p.map v₁.hom)
    (a₂ : a.map ξ.hom ≫ l.hom = l₀.hom ≫ p.map i₁.hom)
    (a₃ : a.map v₁.hom ≫ s = s₀ ≫ a.map i₁.hom) (v₂ : m₀' ≅ m') (i₂ : n₀' ≅ n')
    (b₁ : p'.map (D.map ξ.hom ≫ e.hom) ≫ j'.hom = j₀'.hom ≫ p'.map v₂.hom)
    (b₂ : a'.map (D.map ξ.hom ≫ e.hom) ≫ l'.hom = l₀'.hom ≫ p'.map i₂.hom)
    (b₃ : a'.map v₂.hom ≫ s' = s₀' ≫ a'.map i₂.hom)
    (hc : ∃ (v₀ : D.obj m₀ ⟶ m₀') (i₀ : D.obj n₀ ⟶ n₀'),
      p'.map v₀ = σ m₀ ≫ G.map j₀.inv ≫ σ' c ≫ j₀'.hom ∧
      p'.map i₀ = σ n₀ ≫ G.map l₀.inv ≫ β c ≫ l₀'.hom ∧
      β m₀ ≫ a'.map v₀ ≫ s₀' = G.map s₀ ≫ β n₀ ≫ a'.map i₀) :
    ∃ (v : D.obj m ⟶ m') (i : D.obj n ⟶ n'),
      p'.map v = σ m ≫ G.map j.inv ≫ σ' x ≫ p'.map e.hom ≫ j'.hom ∧
      p'.map i = σ n ≫ G.map l.inv ≫ β x ≫ a'.map e.hom ≫ l'.hom ∧
      β m ≫ a'.map v ≫ s' = G.map s ≫ β n ≫ a'.map i := by
  obtain ⟨v₀, i₀, c₁, c₂, c₃⟩ := hc
  have nσ' : σ' c ≫ p'.map (D.map ξ.hom) = G.map (p.map ξ.hom) ≫ σ' x := by
    have h := congrArg (fun k => σ' c ≫ k ≫ σ' x) (nσ ξ.hom)
    simpa only [Category.assoc, hσ, Category.comp_id, reassoc_of% (hσ' c)] using h
  have hj : j.inv = p.map v₁.inv ≫ j₀.inv ≫ p.map ξ.hom := by
    rw [← cancel_mono j.hom]
    simp only [Category.assoc, a₁, Iso.inv_hom_id_assoc, Iso.inv_hom_id_map, Iso.inv_hom_id]
  have hl : l.inv = p.map i₁.inv ≫ l₀.inv ≫ a.map ξ.hom := by
    rw [← cancel_mono l.hom]
    simp only [Category.assoc, a₂, Iso.inv_hom_id_assoc, Iso.inv_hom_id_map, Iso.inv_hom_id]
  have hs : a.map v₁.inv ≫ s₀ = s ≫ a.map i₁.inv := by
    rw [← cancel_mono (a.map i₁.hom)]
    simp only [Category.assoc, ← a₃, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_map, Category.comp_id]
  rw [p'.map_comp, Category.assoc] at b₁
  rw [a'.map_comp, Category.assoc] at b₂
  refine ⟨D.map v₁.inv ≫ v₀ ≫ v₂.hom, D.map i₁.inv ≫ i₀ ≫ i₂.hom, ?_, ?_, ?_⟩
  · rw [p'.map_comp, p'.map_comp, c₁, hj]
    simp only [Category.assoc, G.map_comp, ← b₁, reassoc_of% nσ', reassoc_of% (nσ v₁.inv)]
  · rw [p'.map_comp, p'.map_comp, c₂, hl]
    simp only [Category.assoc, G.map_comp, ← b₂, reassoc_of% (nσ i₁.inv), reassoc_of% (nβ ξ.hom)]
  · simp only [a'.map_comp, Category.assoc, b₃]
    rw [← reassoc_of% (nβ v₁.inv), reassoc_of% c₃, ← reassoc_of% (nβ i₁.inv), ← G.map_comp_assoc, hs,
      G.map_comp_assoc]

/-- The multiplication law from compared scalar points: the comparisons of the points at three
scalars, the two multiplication clauses and the comparison of the multiplication data. -/
theorem mulLaw [p'.Faithful] (hσ' : ∀ y, σ' y ≫ σ y = 𝟙 _)
    (nσ : ∀ {y z : A} (k : y ⟶ z), p'.map (D.map k) ≫ σ z = σ y ≫ G.map (p.map k))
    (nβ : ∀ {y z : A} (k : y ⟶ z), G.map (a.map k) ≫ β z = β y ≫ a'.map (D.map k))
    {x xt xst xss : E} {y yt' yt yst ys yss nst nss : E'}
    (ut : ScalarActionComparisonAt p a x xt) (ust : ScalarActionComparisonAt p a x xst)
    (us : ScalarActionComparisonAt p a xt xss) (vt : ScalarActionComparisonAt p' a' y yt)
    (vst : ScalarActionComparisonAt p' a' y yst) (vs' : ScalarActionComparisonAt p' a' yt' ys)
    (vs : ScalarActionComparisonAt p' a' yt yss)
    (τ₀ : G.obj x ⟶ y) (τt : yt' ⟶ G.obj xt) (τt' : G.obj xt ⟶ yt') (hτt : τt' ≫ τt = 𝟙 _)
    (τst : nst ⟶ G.obj xst) (τss : nss ⟶ G.obj xss)
    (mt : yt' ⟶ yt) (mst : nst ⟶ yst) (ms : nss ⟶ ys) (κ : ys ⟶ yss)
    (α : xst ⟶ xss) (α' : yst ⟶ yss) (ν : nst ⟶ nss) (hν : ν ≫ τss = τst ≫ G.map α)
    {m n : A} {m' n' : A'} (j : p.obj ut.point ≅ p.obj m) (l : a.obj ut.point ≅ p.obj n)
    (s : a.obj m ⟶ a.obj n) (j' : p'.obj vt.point ≅ p'.obj m')
    (l' : a'.obj vt.point ≅ p'.obj n') (s' : a'.obj m' ⟶ a'.obj n')
    (hk : ∃ k : vs'.point ⟶ vs.point,
      mt ≫ vs.projection.hom = vs'.projection.hom ≫ p'.map k ∧
      κ ≫ vs.action.hom = vs'.action.hom ≫ a'.map k)
    (hP : ∃ (v : ust.point ≅ m) (u : us.point ≅ n),
      p.map v.hom = ust.projection.inv ≫ ut.projection.hom ≫ j.hom ∧
      p.map u.hom = us.projection.inv ≫ ut.action.hom ≫ l.hom ∧
      α ≫ us.action.hom ≫ a.map u.hom = ust.action.hom ≫ a.map v.hom ≫ s)
    (hQ : ∃ (v : vst.point ≅ m') (u : vs.point ≅ n'),
      p'.map v.hom = vst.projection.inv ≫ vt.projection.hom ≫ j'.hom ∧
      p'.map u.hom = vs.projection.inv ≫ vt.action.hom ≫ l'.hom ∧
      α' ≫ vs.action.hom ≫ a'.map u.hom = vst.action.hom ≫ a'.map v.hom ≫ s')
    (et : D.obj ut.point ≅ vt.point)
    (t₁ : p'.map et.hom = σ ut.point ≫ G.map ut.projection.inv ≫ τ₀ ≫ vt.projection.hom)
    (t₂ : mt ≫ vt.action.hom = τt ≫ G.map ut.action.hom ≫ β ut.point ≫ a'.map et.hom)
    (hst : ∃ e : D.obj ust.point ≅ vst.point,
      p'.map e.hom = σ ust.point ≫ G.map ust.projection.inv ≫ τ₀ ≫ vst.projection.hom ∧
      mst ≫ vst.action.hom = τst ≫ G.map ust.action.hom ≫ β ust.point ≫ a'.map e.hom)
    (hs : ∃ e : D.obj us.point ≅ vs'.point,
      p'.map e.hom = σ us.point ≫ G.map us.projection.inv ≫ τt' ≫ vs'.projection.hom ∧
      ms ≫ vs'.action.hom = τss ≫ G.map us.action.hom ≫ β us.point ≫ a'.map e.hom)
    (hsq : ∃ (v : D.obj m ⟶ m') (i : D.obj n ⟶ n'),
      p'.map v = σ m ≫ G.map j.inv ≫ σ' ut.point ≫ p'.map et.hom ≫ j'.hom ∧
      p'.map i = σ n ≫ G.map l.inv ≫ β ut.point ≫ a'.map et.hom ≫ l'.hom ∧
      β m ≫ a'.map v ≫ s' = G.map s ≫ β n ≫ a'.map i) :
    mst ≫ α' = ν ≫ ms ≫ κ := by
  obtain ⟨est, st₁, st₂⟩ := hst
  obtain ⟨es, s₁, s₂⟩ := hs
  obtain ⟨k, k₁, k₂⟩ := hk
  obtain ⟨va, ua, a₁, a₂, a₃⟩ := hP
  obtain ⟨vb, ub, b₁, b₂, b₃⟩ := hQ
  obtain ⟨v, i, c₁, c₂, c₃⟩ := hsq
  have q₁ : est.hom ≫ vb.hom = D.map va.hom ≫ v := by
    apply p'.map_injective
    rw [p'.map_comp, p'.map_comp, st₁, b₁, c₁, t₁, reassoc_of% (nσ va.hom), a₁]
    simp only [Category.assoc, G.map_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_map_assoc,
      reassoc_of% (hσ' ut.point)]
  have q₂ : es.hom ≫ k ≫ ub.hom = D.map ua.hom ≫ i := by
    apply p'.map_injective
    rw [p'.map_comp, p'.map_comp, p'.map_comp, s₁, b₂, c₂, reassoc_of% (nσ ua.hom), a₂]
    simp only [Category.assoc, G.map_comp, Iso.hom_inv_id_map_assoc]
    rw [← reassoc_of% k₁, Iso.hom_inv_id_assoc, reassoc_of% t₂, reassoc_of% hτt]
  have g₁ := congrArg a'.map q₁
  have g₂ := congrArg a'.map q₂
  have g₃ := congrArg G.map a₃
  simp only [Functor.map_comp] at g₁ g₂ g₃
  rw [← cancel_mono vs.action.hom, ← cancel_mono (a'.map ub.hom)]
  simp only [Category.assoc]
  rw [b₃, reassoc_of% st₂, reassoc_of% g₁, ← reassoc_of% (nβ va.hom), c₃, reassoc_of% k₂,
    reassoc_of% s₂, g₂, ← reassoc_of% (nβ ua.hom), reassoc_of% hν, reassoc_of% g₃]

end HodgeAtoms.Stack
