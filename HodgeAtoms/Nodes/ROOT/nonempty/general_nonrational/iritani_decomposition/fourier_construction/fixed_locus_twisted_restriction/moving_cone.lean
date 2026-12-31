module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_triangle_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
variable {C : Type*} [Category* C] [Preadditive C]

/-- Squaring preserves separation at the given summand. -/
theorem bigJFixed_separation_square {A X : C} (P : Retract X A) (a : A ⟶ A)
    (hi : P.i ≫ a = 0) (hr : a ≫ P.r = 0) (hu : IsIso (a + P.r ≫ P.i)) :
    IsIso ((a ≫ a) + P.r ≫ P.i) := by
  have eq : (a + P.r ≫ P.i) ≫ (a + P.r ≫ P.i) = (a ≫ a) + P.r ≫ P.i := by
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,hi,
      reassoc_of% hr,P.retract_assoc,zero_comp,comp_zero,add_zero,zero_add]
  rw [← eq]
  infer_instance

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Extend separated character summands across one triangle. The cone
operator may acquire a nilpotent part, so use its square at the next step. -/
theorem bigJFixed_moving_cone {K B D X Z : C}
    {k : K ⟶ B} {d : B ⟶ D} {j : D ⟶ K⟦(1 : ℤ)⟧}
    (W : Triangle.mk k d j ∈ distTriang C)
    (L : Retract Z K) (P : Retract X B) (w : K ⟶ K) (a : B ⟶ B) (v : D ⟶ D)
    (hk : w ≫ k = k ≫ a) (hd : a ≫ d = d ≫ v) (hj : v ≫ j = j ≫ w⟦(1 : ℤ)⟧')
    (lp : L.i ≫ w = 0) (lr : w ≫ L.r = 0) (il : IsIso (w + L.r ≫ L.i))
    (pp : P.i ≫ a = 0) (pr : a ≫ P.r = 0) (ip : IsIso (a + P.r ≫ P.i)) :
    ∃ (Y : C) (M : Retract Y D),
      d ≫ M.r ≫ M.i = P.r ≫ P.i ≫ d ∧
      M.i ≫ (v ≫ v) = 0 ∧ (v ≫ v) ≫ M.r = 0 ∧ IsIso ((v ≫ v) + M.r ≫ M.i) ∧
      Triangle.mk (L.i ≫ k ≫ P.r) (P.i ≫ d ≫ M.r) (M.i ≫ j ≫ L.r⟦(1 : ℤ)⟧') ∈ distTriang C := by
  have h := bigJFixed_projector_compatibility L P w a lp lr pp pr il ip k hk
  obtain ⟨Y,N,h₁,h₂⟩ := bigJFixed_arm_triangle_projector W L P h
  let F := shiftFunctor C (1 : ℤ)
  let p := P.r ≫ P.i
  let q := L.r ≫ L.i
  have cone (M : Retract Y D) (hdm : d ≫ M.r ≫ M.i = p ≫ d)
      (hjm : M.r ≫ M.i ≫ j = j ≫ F.map q)
      (w' : K ⟶ K) (a' : B ⟶ B) (v' : D ⟶ D)
      (hk' : w' ≫ k = k ≫ a') (hd' : a' ≫ d = d ≫ v') (hj' : v' ≫ j = j ≫ F.map w')
      (iw : IsIso (w' + q)) (ia : IsIso (a' + p)) : IsIso (v' + M.r ≫ M.i) := by
    let φ : Triangle.mk k d j ⟶ Triangle.mk k d j := {
      hom₁ := w' + q
      hom₂ := a' + p
      hom₃ := v' + M.r ≫ M.i
      comm₁ := by
        change k ≫ (a' + P.r ≫ P.i) = (w' + L.r ≫ L.i) ≫ k
        rw [Preadditive.comp_add,Preadditive.add_comp,h,Category.assoc,hk']
      comm₂ := by
        change d ≫ _ = _ ≫ d
        rw [Preadditive.comp_add,Preadditive.add_comp,hdm,hd']
      comm₃ := by
        change j ≫ F.map (w' + q) = _ ≫ j
        rw [F.map_add,Preadditive.comp_add,Preadditive.add_comp,Category.assoc M.r,hjm,hj'] }
    exact isIso₃_of_isIso₁₂ φ W W iw ia
  have h₁' : d ≫ N.r ≫ N.i = p ≫ d := h₁.trans (Category.assoc _ _ _).symm
  have h₂' : N.r ≫ N.i ≫ j = j ≫ F.map q := by
    unfold q
    rw [F.map_comp]
    exact h₂.symm
  have ib : IsIso (F.map w + F.map q) := by rw [← F.map_add]; exact F.map_isIso _
  obtain ⟨M,hm,hm',hi,hr⟩ := bigJFixed_moving_square W N v p (F.map q) h₁' h₂' a
    (F.map w) hd.symm hj (by unfold p; rw [Category.assoc,pp,comp_zero])
    (by unfold p; rw [← Category.assoc,pr,zero_comp])
    (by unfold q; rw [← F.map_comp,Category.assoc,lp,comp_zero,F.map_zero])
    (by unfold q; rw [← F.map_comp,← Category.assoc,lr,zero_comp,F.map_zero])
    ip ib (cone N h₁' h₂' w a v hk hd hj il ip)
  refine ⟨Y,M,hm.trans (Category.assoc _ _ _),hi,hr,?_,bigJFixed_retract_triangle W L P M h
    (hm.trans (Category.assoc _ _ _)) ?_⟩
  · exact cone M hm hm' (w ≫ w) (a ≫ a) (v ≫ v)
      (by rw [Category.assoc,hk,← Category.assoc,hk,Category.assoc])
      (by rw [Category.assoc,hd,← Category.assoc,hd,Category.assoc])
      (by rw [Category.assoc,hj,← Category.assoc,hj,Category.assoc,F.map_comp])
      (bigJFixed_separation_square L w lp lr il) (bigJFixed_separation_square P a pp pr ip)
  · rw [hm']
    unfold q
    rw [F.map_comp]
end HodgeAtoms.Stack
