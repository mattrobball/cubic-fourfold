module

public import Mathlib.CategoryTheory.Groupoid

/-!
# Cartesian squares of groupoids, and their cancellation

A square of functors between groupoids, with a natural transformation filling it, is Cartesian if
the arrows of the apex are the compatible pairs of arrows and every compatible pair of points comes
from the apex. For squares put next to each other, if the right square and the outer rectangle are
Cartesian then so is the left square.
-/

public section

open CategoryTheory

namespace HodgeAtoms

/-- The arrows and the points of `A` are the compatible pairs of arrows and of points of `B` and `C`
over `D`. -/
def FibreCartesian {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    (F : A ⥤ B) (G : A ⥤ C) (R : B ⥤ D) (L : C ⥤ D) (θ : F ⋙ R ⟶ G ⋙ L) : Prop :=
  (∀ (x y : A) (f g : x ⟶ y), F.map f = F.map g → G.map f = G.map g → f = g) ∧
  (∀ (x y : A) (a : F.obj x ⟶ F.obj y) (b : G.obj x ⟶ G.obj y),
    R.map a ≫ θ.app y = θ.app x ≫ L.map b → ∃ f : x ⟶ y, F.map f = a ∧ G.map f = b) ∧
  ∀ (a : B) (b : C) (t : R.obj a ⟶ L.obj b), ∃ (x : A) (f : F.obj x ⟶ a) (g : G.obj x ⟶ b),
    R.map f ≫ t = θ.app x ≫ L.map g

theorem fibreCartesian_iff {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    (F : A ⥤ B) (G : A ⥤ C) (R : B ⥤ D) (L : C ⥤ D) (θ : F ⋙ R ⟶ G ⋙ L) :
    FibreCartesian F G R L θ ↔
      (∀ (x y : A) (f g : x ⟶ y), F.map f = F.map g → G.map f = G.map g → f = g) ∧
      (∀ (x y : A) (a : F.obj x ⟶ F.obj y) (b : G.obj x ⟶ G.obj y),
        R.map a ≫ θ.app y = θ.app x ≫ L.map b → ∃ f : x ⟶ y, F.map f = a ∧ G.map f = b) ∧
      ∀ (a : B) (b : C) (t : R.obj a ⟶ L.obj b), ∃ (x : A) (f : F.obj x ⟶ a) (g : G.obj x ⟶ b),
        R.map f ≫ t = θ.app x ≫ L.map g :=
  Iff.rfl

section Swap

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [IsGroupoid B] [IsGroupoid C]

/-- The square with its two factors exchanged. -/
theorem FibreCartesian.swap {F : A ⥤ B} {G : A ⥤ C} {R : B ⥤ D} {L : C ⥤ D}
    {θ : F ⋙ R ⟶ G ⋙ L} (θ' : G ⋙ L ⟶ F ⋙ R) (h₁ : ∀ x, θ.app x ≫ θ'.app x = 𝟙 _)
    (h₂ : ∀ x, θ'.app x ≫ θ.app x = 𝟙 _) [IsGroupoid D]
    (h : FibreCartesian F G R L θ) : FibreCartesian G F L R θ' := by
  obtain ⟨hf, hu, he⟩ := h
  have h₁' (x : A) {z : D} (k : R.obj (F.obj x) ⟶ z) : θ.app x ≫ θ'.app x ≫ k = k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) (h₁ x)).trans (Category.id_comp k))
  have h₂' (x : A) {z : D} (k : L.obj (G.obj x) ⟶ z) : θ'.app x ≫ θ.app x ≫ k = k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) (h₂ x)).trans (Category.id_comp k))
  refine ⟨fun x y f g a b => hf x y f g b a, fun x y a b w => ?_, fun a b t => ?_⟩
  · obtain ⟨f, h, h'⟩ := hu x y b a (by
      have hw : θ.app x ≫ (L.map a ≫ θ'.app y) ≫ θ.app y =
          θ.app x ≫ (θ'.app x ≫ R.map b) ≫ θ.app y := congrArg (fun k => θ.app x ≫ k ≫ θ.app y) w
      have hl : (L.map a ≫ θ'.app y) ≫ θ.app y = L.map a :=
        (Category.assoc _ _ _).trans ((congrArg (L.map a ≫ ·) (h₂ y)).trans (Category.comp_id _))
      have hr : θ.app x ≫ (θ'.app x ≫ R.map b) ≫ θ.app y = R.map b ≫ θ.app y :=
        (congrArg (θ.app x ≫ ·) (Category.assoc _ _ _)).trans (h₁' x _)
      exact hr.symm.trans (hw.symm.trans (congrArg (θ.app x ≫ ·) hl)))
    exact ⟨f, h', h⟩
  · obtain ⟨x, f, g, w⟩ := he b a (inv t)
    refine ⟨x, g, f, ?_⟩
    have hw : θ'.app x ≫ (R.map f ≫ inv t) ≫ t = θ'.app x ≫ (θ.app x ≫ L.map g) ≫ t :=
      congrArg (fun k => θ'.app x ≫ k ≫ t) w
    have hl : (R.map f ≫ inv t) ≫ t = R.map f :=
      (Category.assoc _ _ _).trans ((congrArg (R.map f ≫ ·) (IsIso.inv_hom_id t)).trans
        (Category.comp_id _))
    have hr : θ'.app x ≫ (θ.app x ≫ L.map g) ≫ t = L.map g ≫ t :=
      (congrArg (θ'.app x ≫ ·) (Category.assoc _ _ _)).trans (h₂' x _)
    exact hr.symm.trans (hw.symm.trans (congrArg (θ'.app x ≫ ·) hl))

end Swap

/-- The square stays Cartesian if the lower map is replaced by an isomorphic one. -/
theorem FibreCartesian.of_bottom {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [IsGroupoid D] {F : A ⥤ B} {G : A ⥤ C} {R : B ⥤ D} {L L' : C ⥤ D}
    {θ : F ⋙ R ⟶ G ⋙ L} (θ' : F ⋙ R ⟶ G ⋙ L') (σ : L ⟶ L')
    (hσ : ∀ x, θ'.app x = θ.app x ≫ σ.app (G.obj x)) (h : FibreCartesian F G R L θ) :
    FibreCartesian F G R L' θ' := by
  obtain ⟨hf, hu, he⟩ := h
  refine ⟨hf, fun x y a b w => hu x y a b ?_, fun a b t => ?_⟩
  · rw [hσ, hσ, Category.assoc, ← σ.naturality, ← Category.assoc, ← Category.assoc] at w
    exact (cancel_mono (σ.app (G.obj y))).1 w
  · obtain ⟨x, f, g, w⟩ := he a b (t ≫ inv (σ.app b))
    refine ⟨x, f, g, ?_⟩
    rw [hσ, Category.assoc, ← σ.naturality, ← Category.assoc, ← w, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

/-- **Cancellation.** The square of `N₁` over `N`, `W₁` and `W` and the square of `C₁` over `C`,
`W₁` and `W` are Cartesian. Then the square of `C₁` over `C`, `N₁` and `N` is Cartesian, for a cell
that is compatible with the other cells. -/
theorem FibreCartesian.cancel {C₁ C N N₁ W W₁ : Type*} [Category* C₁] [Category* C] [Category* N]
    [Category* N₁] [Category* W] [Category* W₁] [IsGroupoid N] [IsGroupoid N₁] [IsGroupoid W]
    [IsGroupoid W₁] {u : N₁ ⥤ N} {p₁ : N₁ ⥤ W₁} {p : N ⥤ W} {q : W₁ ⥤ W} {β : u ⋙ p ⟶ p₁ ⋙ q}
    (hβ : FibreCartesian u p₁ p q β) {c : C₁ ⥤ C} {k : C₁ ⥤ W₁} {r : C ⥤ W}
    {ρ : c ⋙ r ⟶ k ⋙ q} (hρ : FibreCartesian c k r q ρ) {e : C ⥤ N} {e₁ : C₁ ⥤ N₁}
    (ε : e ⋙ p ⟶ r) (ε₁ : e₁ ⋙ p₁ ⟶ k) (γ : c ⋙ e ⟶ e₁ ⋙ u)
    (h : ∀ x, p.map (γ.app x) ≫ β.app (e₁.obj x) ≫ q.map (ε₁.app x) = ε.app (c.obj x) ≫ ρ.app x) :
    FibreCartesian c e₁ e u γ := by
  obtain ⟨hf, hu, he⟩ := hρ
  obtain ⟨hf', hu', he'⟩ := hβ
  have n₁ {x y : C₁} (f : x ⟶ y) : p₁.map (e₁.map f) ≫ ε₁.app y = ε₁.app x ≫ k.map f :=
    ε₁.naturality f
  have nγ {x y : C₁} (f : x ⟶ y) : e.map (c.map f) ≫ γ.app y = γ.app x ≫ u.map (e₁.map f) :=
    γ.naturality f
  have nε {x y : C} (f : x ⟶ y) : p.map (e.map f) ≫ ε.app y = ε.app x ≫ r.map f :=
    ε.naturality f
  have nβ {x y : N₁} (f : x ⟶ y) : p.map (u.map f) ≫ β.app y = β.app x ≫ q.map (p₁.map f) :=
    β.naturality f
  refine ⟨fun x y f g h₁ h₂ => hf x y f g h₁ ?_, fun x y a b w => ?_, fun a b t => ?_⟩
  · exact (cancel_epi (ε₁.app x)).1 ((n₁ f).symm.trans
      ((congrArg (fun m => p₁.map m ≫ ε₁.app y) h₂).trans (n₁ g)))
  · let b' : k.obj x ⟶ k.obj y := inv (ε₁.app x) ≫ p₁.map b ≫ ε₁.app y
    have hb' : ε₁.app x ≫ b' = p₁.map b ≫ ε₁.app y := IsIso.hom_inv_id_assoc _ _
    have hq : q.map (ε₁.app x) ≫ q.map b' = q.map (p₁.map b) ≫ q.map (ε₁.app y) :=
      (q.map_comp _ _).symm.trans ((congrArg q.map hb').trans (q.map_comp _ _))
    have hw : p.map (e.map a) ≫ p.map (γ.app y) = p.map (γ.app x) ≫ p.map (u.map b) :=
      (p.map_comp _ _).symm.trans ((congrArg p.map w).trans (p.map_comp _ _))
    obtain ⟨f, h₁, h₂⟩ := hu x y a b' (by
      apply (cancel_epi (ε.app (c.obj x))).1
      calc ε.app (c.obj x) ≫ r.map a ≫ ρ.app y
          = (p.map (e.map a) ≫ ε.app (c.obj y)) ≫ ρ.app y := by rw [nε, Category.assoc]
        _ = (p.map (e.map a) ≫ p.map (γ.app y)) ≫ β.app (e₁.obj y) ≫ q.map (ε₁.app y) := by
            rw [Category.assoc, Category.assoc, h y]
        _ = p.map (γ.app x) ≫ (p.map (u.map b) ≫ β.app (e₁.obj y)) ≫ q.map (ε₁.app y) := by
            rw [hw]; simp only [Category.assoc]
        _ = (p.map (γ.app x) ≫ β.app (e₁.obj x)) ≫ q.map (p₁.map b) ≫ q.map (ε₁.app y) := by
            rw [nβ]; simp only [Category.assoc]
        _ = (p.map (γ.app x) ≫ β.app (e₁.obj x) ≫ q.map (ε₁.app x)) ≫ q.map b' := by
            rw [← hq]; simp only [Category.assoc]
        _ = ε.app (c.obj x) ≫ ρ.app x ≫ q.map b' := by rw [h x, Category.assoc])
    refine ⟨f, h₁, hf' _ _ _ _ ?_ ?_⟩
    · apply (cancel_epi (γ.app x)).1
      exact (nγ f).symm.trans ((congrArg (fun m => e.map m ≫ γ.app y) h₁).trans w)
    · apply (cancel_mono (ε₁.app y)).1
      exact (n₁ f).trans ((congrArg (ε₁.app x ≫ ·) h₂).trans hb')
  · obtain ⟨x, f, g, w⟩ := he a (p₁.obj b) (inv (ε.app a) ≫ p.map t ≫ β.app b)
    obtain ⟨m, hm, -⟩ := hu' (e₁.obj x) b (inv (γ.app x) ≫ e.map f ≫ t) (ε₁.app x ≫ g) (by
      have hγ : p.map (γ.app x) ≫ p.map (inv (γ.app x)) = 𝟙 _ :=
        (p.map_comp _ _).symm.trans ((congrArg p.map (IsIso.hom_inv_id _)).trans (p.map_id _))
      apply (cancel_epi (p.map (γ.app x))).1
      calc p.map (γ.app x) ≫ p.map (inv (γ.app x) ≫ e.map f ≫ t) ≫ β.app b
          = p.map (e.map f) ≫ p.map t ≫ β.app b := by
            rw [p.map_comp, p.map_comp, ← Category.assoc, ← Category.assoc, hγ]
            simp only [Category.id_comp, Category.assoc]
        _ = (p.map (e.map f) ≫ ε.app a) ≫ inv (ε.app a) ≫ p.map t ≫ β.app b := by
            rw [Category.assoc, IsIso.hom_inv_id_assoc]
        _ = ε.app (c.obj x) ≫ ρ.app x ≫ q.map g := by rw [nε, Category.assoc, w]
        _ = p.map (γ.app x) ≫ β.app (e₁.obj x) ≫ q.map (ε₁.app x ≫ g) := by
            rw [q.map_comp, ← Category.assoc, ← h x]; simp only [Category.assoc])
    exact ⟨x, f, m, by rw [hm]; exact (IsIso.hom_inv_id_assoc _ _).symm⟩

/-- The equation of cells that makes a map of bundles compatible with two cones, after the cell of
the bundle map has been corrected by an automorphism `t₀` of the base. -/
theorem bundle_cell_eq {D : Type*} [Category* D] [IsGroupoid D]
    {tun t₁n tec spun spec sr sqk sqpn s₁pn s₁k : D}
    (A : tun ⟶ t₁n) (cu : tun ⟶ spun) (sβ : spun ⟶ sqpn) (cn : t₁n ⟶ s₁pn) (t₀ : s₁pn ⟶ s₁pn)
    (σn : s₁pn ⟶ sqpn) (tk : s₁k ⟶ s₁k) (σk : s₁k ⟶ sqk) (sε : s₁pn ⟶ s₁k) (sqε : sqpn ⟶ sqk)
    (z : t₁n ⟶ tec) (ce : tec ⟶ spec) (se : spec ⟶ sr) (sc : sr ⟶ sqk)
    (h₁ : A ≫ cn ≫ t₀ ≫ σn = cu ≫ sβ) (h₂ : sε ≫ tk = t₀ ≫ sε) (h₃ : sε ≫ σk = σn ≫ sqε)
    (h₄ : tk = inv sε ≫ inv cn ≫ z ≫ ce ≫ se ≫ sc ≫ inv σk) :
    (inv z ≫ inv A) ≫ cu = ce ≫ se ≫ sc ≫ inv sqε ≫ inv sβ := by
  have h₅ : t₀ ≫ σn ≫ sqε = inv cn ≫ z ≫ ce ≫ se ≫ sc := by
    rw [← h₃, ← Category.assoc, ← h₂, h₄]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  have h₆ : cu = A ≫ cn ≫ t₀ ≫ σn ≫ inv sβ := by
    rw [← cancel_mono sβ, ← h₁]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h₇ : t₀ ≫ σn = (inv cn ≫ z ≫ ce ≫ se ≫ sc) ≫ inv sqε := by
    rw [← h₅]
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h₆, ← Category.assoc t₀, h₇]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]

/-- The same equation, with the inverses given. -/
theorem bundle_cell_eq_of_inverses {D : Type*} [Category* D] [IsGroupoid D]
    {tun t₁n tec spun spec sr sqk sqpn s₁pn s₁k : D}
    {A : tun ⟶ t₁n} {Ai : t₁n ⟶ tun} (hA : A ≫ Ai = 𝟙 _) {cu : tun ⟶ spun} {sβ : spun ⟶ sqpn}
    {sβi : sqpn ⟶ spun} (hsβ : sβ ≫ sβi = 𝟙 _) {cn : t₁n ⟶ s₁pn} {cni : s₁pn ⟶ t₁n}
    (hcn : cn ≫ cni = 𝟙 _) {t₀ : s₁pn ⟶ s₁pn} {σn : s₁pn ⟶ sqpn} {tk : s₁k ⟶ s₁k} {σk : s₁k ⟶ sqk}
    {σki : sqk ⟶ s₁k} (hσk : σk ≫ σki = 𝟙 _) {sε : s₁pn ⟶ s₁k} {sεi : s₁k ⟶ s₁pn}
    (hsε : sε ≫ sεi = 𝟙 _) {sqε : sqpn ⟶ sqk} {sqεi : sqk ⟶ sqpn} (hsqε : sqε ≫ sqεi = 𝟙 _)
    {z : t₁n ⟶ tec} {zi : tec ⟶ t₁n} (hz : z ≫ zi = 𝟙 _) {ce : tec ⟶ spec} {se : spec ⟶ sr}
    {sc : sr ⟶ sqk} (h₁ : A ≫ cn ≫ t₀ ≫ σn = cu ≫ sβ) (h₂ : sε ≫ tk = t₀ ≫ sε)
    (h₃ : sε ≫ σk = σn ≫ sqε) (h₄ : tk = sεi ≫ cni ≫ z ≫ ce ≫ se ≫ sc ≫ σki) :
    (zi ≫ Ai) ≫ cu = ce ≫ se ≫ sc ≫ sqεi ≫ sβi := by
  obtain rfl := IsIso.eq_inv_of_hom_inv_id hA
  obtain rfl := IsIso.eq_inv_of_hom_inv_id hsβ
  obtain rfl := IsIso.eq_inv_of_hom_inv_id hcn
  obtain rfl := IsIso.eq_inv_of_hom_inv_id hσk
  obtain rfl := IsIso.eq_inv_of_hom_inv_id hsε
  obtain rfl := IsIso.eq_inv_of_hom_inv_id hsqε
  obtain rfl := IsIso.eq_inv_of_hom_inv_id hz
  exact bundle_cell_eq A cu sβ cn t₀ σn tk σk sε sqε z ce se sc h₁ h₂ h₃ h₄

/-- A commuting square read with the inverses of three of its sides. -/
theorem inverse_square {D : Type*} [Category* D] {w x y z : D} {a : w ⟶ x} {θ : x ⟶ z} {c : w ⟶ y}
    {b : y ⟶ z} {ci : y ⟶ w} {bi : z ⟶ y} {θi : z ⟶ x} (h : a ≫ θ = c ≫ b) (hc : ci ≫ c = 𝟙 _)
    (hb : bi ≫ b = 𝟙 _) (hθ : θ ≫ θi = 𝟙 _) : bi ≫ ci ≫ a = θi := by
  have h₁ : (bi ≫ ci ≫ a) ≫ θ = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, h, reassoc_of% hc, hb]
  rw [← Category.comp_id (bi ≫ ci ≫ a), ← hθ, ← Category.assoc, h₁, Category.id_comp]

/-- Cancellation of two inverse pairs at the end of a composite. -/
theorem comp_inverses {D : Type*} [Category* D] {p q r s t : D} (a : p ⟶ q) (b : q ⟶ r)
    {ei : r ⟶ s} {bi : s ⟶ t} {β : t ⟶ s} {e : s ⟶ r} (hb : bi ≫ β = 𝟙 _) (he : ei ≫ e = 𝟙 _) :
    (𝟙 _ ≫ a ≫ b ≫ ei ≫ 𝟙 _ ≫ bi ≫ 𝟙 _) ≫ β ≫ e = a ≫ b := by
  simp only [Category.assoc, Category.id_comp, reassoc_of% hb, he, Category.comp_id]

end HodgeAtoms
