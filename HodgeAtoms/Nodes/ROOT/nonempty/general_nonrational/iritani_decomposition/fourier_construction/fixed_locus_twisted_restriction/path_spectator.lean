module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_triangle
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ZeroObject
namespace HodgeAtoms.Stack
variable {C : Type*} [Category* C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Adding an unchanged summand to the last two terms of a distinguished
triangle gives a distinguished triangle. -/
theorem bigJFixed_spectator_triangle {K B D : C} {k : K ⟶ B} {r : B ⟶ D}
    {δ : D ⟶ K⟦(1 : ℤ)⟧} (W : Triangle.mk k r δ ∈ distTriang C) (E : C) :
    Triangle.mk (k ≫ (biprod.inl : B ⟶ B ⊞ E)) (biprod.map r (𝟙 E))
      ((biprod.fst : D ⊞ E ⟶ D) ≫ δ) ∈ distTriang C := by
  have h := HodgeAtoms.bigJFixed_sum_triangle W (contractible_distinguished₁ E)
  have hz : (biprod.fst : K ⊞ (0 : C) ⟶ K) ≫ biprod.inl = 𝟙 _ := by
    apply biprod.hom_ext
    · simp
    · exact (isZero_zero C).eq_of_tgt _ _
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _
    (⟨biprod.inl, biprod.fst, biprod.inl_fst, hz⟩ : K ≅ K ⊞ (0 : C))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · simp
  · simp
  · apply biprod.hom_ext'
    · simp
    · simp

/-- An operator on the first two terms of a distinguished triangle
extends to the third term. -/
theorem bigJFixed_path_fill {K B D : C} {k : K ⟶ B} {r : B ⟶ D} {δ : D ⟶ K⟦(1 : ℤ)⟧}
    (W : Triangle.mk k r δ ∈ distTriang C) (w : K ⟶ K) (a : B ⟶ B) (hk : w ≫ k = k ≫ a) :
    ∃ v : D ⟶ D, a ≫ r = r ≫ v ∧ v ≫ δ = δ ≫ w⟦(1 : ℤ)⟧' := by
  obtain ⟨v, h₁, h₂⟩ := complete_distinguished_triangle_morphism _ _ W W w a hk.symm
  exact ⟨v, h₁.symm, h₂.symm⟩

/-- A map killed by the change of base factors through the transitivity
arrow of the rotated triangle. -/
theorem bigJFixed_boundary_factor {G R K X : C} {t : R ⟶ K} {m : K ⟶ G⟦(1 : ℤ)⟧} {cb : G ⟶ R}
    (T : Triangle.mk t m (-cb⟦(1 : ℤ)⟧') ∈ distTriang C) (ψ : R ⟶ X) (h : cb ≫ ψ = 0) :
    ∃ g : K ⟶ X, ψ = t ≫ g := by
  have T' := inv_rot_of_distTriang _ T
  have nat : (cb⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app R =
      (shiftEquiv C (1 : ℤ)).unitIso.inv.app G ≫ cb :=
    (shiftEquiv C (1 : ℤ)).unitIso.inv.naturality cb
  have e : (Triangle.invRotate (Triangle.mk t m (-cb⟦(1 : ℤ)⟧'))).mor₁ =
      (shiftEquiv C (1 : ℤ)).unitIso.inv.app G ≫ cb := by
    dsimp only [Triangle.invRotate, Triangle.mk]
    simp only [Functor.map_neg, Preadditive.neg_comp, neg_neg]
    exact nat
  refine Triangle.yoneda_exact₂ _ T' ψ ?_
  rw [e, Category.assoc, h, comp_zero]

/-- The extension of a loop operator across a cut triangle again
intertwines the transitivity arrow with the loop, when the shifted fibre
has no map to the target. -/
theorem bigJFixed_path_transfer {G R K B D : C} {t : R ⟶ K} {m : K ⟶ G⟦(1 : ℤ)⟧} {cb : G ⟶ R}
    (T : Triangle.mk t m (-cb⟦(1 : ℤ)⟧') ∈ distTriang C) (hz : ∀ φ : K ⟶ D, φ = 0)
    {tB : G ⟶ B} {tD : R ⟶ D} {r : B ⟶ D} (hr : tB ≫ r = cb ≫ tD)
    {a : B ⟶ B} {v : D ⟶ D} (hd : a ≫ r = r ≫ v)
    {lG : G ⟶ G} {lR : R ⟶ R} (hl : lG ≫ cb = cb ≫ lR) (ha : tB ≫ a = lG ≫ tB) :
    tD ≫ v = lR ≫ tD := by
  have h₀ : cb ≫ (tD ≫ v - lR ≫ tD) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, ← hr, Category.assoc, ← hd, ← Category.assoc, ha,
      Category.assoc, hr, ← Category.assoc, hl, Category.assoc, sub_self]
  obtain ⟨g, hg⟩ := bigJFixed_boundary_factor T _ h₀
  rw [hz g, comp_zero] at hg
  exact sub_eq_zero.mp hg

/-- A chain can start from an isomorphic object carrying the transported operator. -/
theorem bigJFixed_path_precomp {X B D : C} {a : B ⟶ B} {v : D ⟶ D} {d : B ⟶ D} {L : List C}
    (h : BigJFixedMovingPath L d a v) (e : X ≅ B) (a' : X ⟶ X)
    (ha : a' ≫ e.hom = e.hom ≫ a) : BigJFixedMovingPath L (e.hom ≫ d) a' v := by
  have ha' : e.inv ≫ a' = a ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ha, Category.assoc, e.hom_inv_id, Category.comp_id]
  cases h with
  | nil e₀ h₀ =>
    exact BigJFixedMovingPath.nil (e ≪≫ e₀) (by
      change a' ≫ e.hom ≫ e₀.hom = (e.hom ≫ e₀.hom) ≫ v
      rw [← Category.assoc, ha, Category.assoc, h₀, Category.assoc])
  | @cons K _ D' _ Z L' k d' j r w _ v' _ W N hk hd hj lp lr il tail =>
    have W' : Triangle.mk (k ≫ e.inv) (e.hom ≫ d') j ∈ distTriang C := by
      refine isomorphic_distinguished _ W _ (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _)
        ?_ ?_ ?_)
      · simp
      · simp
      · simp
    have p := BigJFixedMovingPath.cons W' N
      (by rw [← Category.assoc, hk, Category.assoc, Category.assoc, ha'])
      (by rw [← Category.assoc, ha, Category.assoc, hd, Category.assoc]) hj lp lr il tail
    rwa [Category.assoc] at p

/-- A chain can end at an isomorphic object carrying the transported operator. -/
theorem bigJFixed_path_postcomp {B D Y : C} {a : B ⟶ B} {v : D ⟶ D} {d : B ⟶ D} {L : List C}
    (h : BigJFixedMovingPath L d a v) (e : D ≅ Y) (v' : Y ⟶ Y)
    (hv : v ≫ e.hom = e.hom ≫ v') : BigJFixedMovingPath L (d ≫ e.hom) a v' := by
  induction h with
  | nil e₀ h₀ =>
    exact BigJFixedMovingPath.nil (e₀ ≪≫ e) (by
      change _ ≫ e₀.hom ≫ e.hom = (e₀.hom ≫ e.hom) ≫ v'
      rw [← Category.assoc, h₀, Category.assoc, hv, Category.assoc])
  | @cons K B D' E Z L' k d' j r w a v₀ t W N hk hd hj lp lr il tail ih =>
    have p := BigJFixedMovingPath.cons W N hk hd hj lp lr il (ih e hv)
    rwa [← Category.assoc] at p

/-- A map out of the third term of a distinguished triangle that vanishes
on the second term is zero when the shifted fibre has no map to the target. -/
theorem bigJFixed_cut_cancel {K B D X : C} {k : K ⟶ B} {d : B ⟶ D} {j : D ⟶ K⟦(1 : ℤ)⟧}
    (W : Triangle.mk k d j ∈ distTriang C) (hz : ∀ φ : K⟦(1 : ℤ)⟧ ⟶ X, φ = 0)
    (f : D ⟶ X) (h : d ≫ f = 0) : f = 0 := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ W) f h
  rw [hg, hz g, comp_zero]

/-- The composite of a chain intertwines its two end operators. -/
theorem bigJFixed_path_comm {B D : C} {a : B ⟶ B} {v : D ⟶ D} {d : B ⟶ D} {L : List C}
    (h : BigJFixedMovingPath L d a v) : a ≫ d = d ≫ v := by
  induction h with
  | nil e h => exact h
  | @cons K B D E Z L k d j r w a v t W N hk hd hj lp lr il tail ih =>
    rw [← Category.assoc, hd, Category.assoc, ih, Category.assoc]

end HodgeAtoms.Stack
