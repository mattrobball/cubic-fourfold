module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Logic.Function.Iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_factor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

/-- A map that kills the operator of a character retract on the right
factors through the projector of the retract. -/
theorem bigJFixed_spectral_factor_right {X A W : C} {d : A ⟶ A} {P : Retract X A}
    (h : bigJFixed_spectral_retract d P) {x : W ⟶ A} (hx : x ≫ d = 0) :
    x = x ≫ P.r ≫ P.i := by
  obtain ⟨h₁, -, h₃⟩ := (bigJFixed_spectral_retract_iff d P).1 h
  have := h₃
  refine (cancel_mono (d + P.r ≫ P.i)).1 ?_
  simp only [Preadditive.comp_add, Category.assoc, hx, h₁, comp_zero, zero_add, P.retract_assoc]

/-- A map that kills an endomorphism on the right kills its repeated squares. -/
theorem bigJFixed_iterate_square_kill_right {A W : C} (d : A ⟶ A) (x : W ⟶ A) (n : ℕ)
    (h : x ≫ d = 0) : x ≫ (fun v : A ⟶ A => v ≫ v)^[n] d = 0 := by
  induction n generalizing d with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (d ≫ d) (by rw [← Category.assoc, h, zero_comp])

/-- A map intertwining two operators intertwines the projectors of their
character retracts. -/
theorem bigJFixed_spectral_commute {V Pt Vf Ptf : C} {ba : V ⟶ Pt} {dV : V ⟶ V} {dP : Pt ⟶ Pt}
    (h : dV ≫ ba = ba ≫ dP) {RV : Retract Vf V} {RP : Retract Ptf Pt}
    (hV : bigJFixed_spectral_retract dV RV) (hP : bigJFixed_spectral_retract dP RP) :
    ba ≫ RP.r ≫ RP.i = RV.r ≫ RV.i ≫ ba := by
  have hV₁ := ((bigJFixed_spectral_retract_iff dV RV).1 hV).1
  have hP₂ := ((bigJFixed_spectral_retract_iff dP RP).1 hP).2.1
  have e1 : RV.i ≫ ba = (RV.i ≫ ba) ≫ RP.r ≫ RP.i :=
    bigJFixed_spectral_factor_right hP (by rw [Category.assoc, ← h, reassoc_of% hV₁, zero_comp])
  have e2 : ba ≫ RP.r = RV.r ≫ RV.i ≫ ba ≫ RP.r :=
    bigJFixed_spectral_factor hV (by rw [reassoc_of% h, hP₂, comp_zero])
  calc ba ≫ RP.r ≫ RP.i = (ba ≫ RP.r) ≫ RP.i := (Category.assoc _ _ _).symm
    _ = (RV.r ≫ RV.i ≫ ba ≫ RP.r) ≫ RP.i := congrArg (fun z => z ≫ RP.i) e2
    _ = RV.r ≫ (RV.i ≫ ba) ≫ RP.r ≫ RP.i := by simp only [Category.assoc]
    _ = RV.r ≫ RV.i ≫ ba := (congrArg (fun z => RV.r ≫ z) e1).symm

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **Splitting the first vertex of a triangle along character retracts.**
If the second map of a distinguished triangle intertwines two operators
with character retracts, and the fixed parts are completed to a
distinguished triangle, then the first vertex has a retract onto the first
vertex of the fixed triangle and an operator compatible with the two given
ones for which this retract is the character retract. -/
theorem bigJFixed_spectral_cocone {V Pt Vf Ptf Af Ua : C} {ba : V ⟶ Pt} {aa : Ua ⟶ V}
    {ca : Pt ⟶ Ua⟦(1 : ℤ)⟧} (abs : Triangle.mk aa ba ca ∈ distTriang C)
    (dV : V ⟶ V) (dP : Pt ⟶ Pt) (h : dV ≫ ba = ba ≫ dP)
    (RV : Retract Vf V) (RP : Retract Ptf Pt)
    (hV : bigJFixed_spectral_retract dV RV) (hP : bigJFixed_spectral_retract dP RP)
    {α : Af ⟶ Vf} {γ : Ptf ⟶ Af⟦(1 : ℤ)⟧}
    (hf : Triangle.mk α (RV.i ≫ ba ≫ RP.r) γ ∈ distTriang C) :
    ∃ (RA : Retract Af Ua) (dA : Ua ⟶ Ua),
      dA ≫ aa = aa ≫ dV ∧ dP ≫ ca = ca ≫ dA⟦(1 : ℤ)⟧' ∧ bigJFixed_spectral_retract dA RA ∧
      RA.i ≫ aa = α ≫ RV.i ∧ aa ≫ RV.r = RA.r ≫ α ∧
      γ ≫ RA.i⟦(1 : ℤ)⟧' = RP.i ≫ ca ∧ ca ≫ RA.r⟦(1 : ℤ)⟧' = RP.r ≫ γ := by
  have hcomm := bigJFixed_spectral_commute h hV hP
  obtain ⟨hV₁, hV₂, hV₃⟩ := (bigJFixed_spectral_retract_iff dV RV).1 hV
  obtain ⟨hP₁, hP₂, hP₃⟩ := (bigJFixed_spectral_retract_iff dP RP).1 hP
  -- the inclusion of the fixed triangle and a first projection onto it
  obtain ⟨iA, hi₁, hi₂⟩ : ∃ iA : Af ⟶ Ua, α ≫ RV.i = iA ≫ aa ∧ γ ≫ iA⟦(1 : ℤ)⟧' = RP.i ≫ ca :=
    complete_distinguished_triangle_morphism₁ _ _ hf abs RV.i RP.i (by
      change (RV.i ≫ ba ≫ RP.r) ≫ RP.i = RV.i ≫ ba
      rw [Category.assoc, Category.assoc, hcomm, RV.retract_assoc])
  obtain ⟨rA, hr₁, hr₂⟩ : ∃ rA : Ua ⟶ Af, aa ≫ RV.r = rA ≫ α ∧ ca ≫ rA⟦(1 : ℤ)⟧' = RP.r ≫ γ :=
    complete_distinguished_triangle_morphism₁ _ _ abs hf RV.r RP.r (by
      change ba ≫ RP.r = RV.r ≫ RV.i ≫ ba ≫ RP.r
      have := congrArg (fun z => z ≫ RP.r) hcomm
      simpa only [Category.assoc, RP.retract, Category.comp_id] using this)
  -- their composite is an automorphism of the fixed triangle
  have hw₁ : (iA ≫ rA) ≫ α = α := by
    rw [Category.assoc, ← hr₁, ← Category.assoc, ← hi₁, Category.assoc, RV.retract,
      Category.comp_id]
  have hw₂ : γ ≫ (iA ≫ rA)⟦(1 : ℤ)⟧' = γ := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hi₂, Category.assoc, hr₂,
      RP.retract_assoc]
  have hwiso : IsIso (iA ≫ rA) :=
    isIso₁_of_isIso₂₃ (Triangle.homMk (Triangle.mk α (RV.i ≫ ba ≫ RP.r) γ)
      (Triangle.mk α (RV.i ≫ ba ≫ RP.r) γ) (iA ≫ rA) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hw₁.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (hw₂.trans (Category.id_comp _).symm)) hf hf
      (inferInstanceAs (IsIso (𝟙 Vf))) (inferInstanceAs (IsIso (𝟙 Ptf)))
  have hinv₁ : inv (iA ≫ rA) ≫ α = α := by
    rw [IsIso.inv_comp_eq]
    exact hw₁.symm
  have hinv₂ : γ ≫ (inv (iA ≫ rA))⟦(1 : ℤ)⟧' = γ := by
    rw [CategoryTheory.Functor.map_inv, IsIso.comp_inv_eq]
    exact hw₂.symm
  obtain ⟨rA', hrA'⟩ : ∃ r' : Ua ⟶ Af, r' = rA ≫ inv (iA ≫ rA) := ⟨_, rfl⟩
  have hret : iA ≫ rA' = 𝟙 Af := by
    rw [hrA', ← Category.assoc, IsIso.hom_inv_id]
  have hr₁' : aa ≫ RV.r = rA' ≫ α := by rw [hrA', Category.assoc, hinv₁, hr₁]
  have hr₂' : ca ≫ rA'⟦(1 : ℤ)⟧' = RP.r ≫ γ := by
    rw [hrA', CategoryTheory.Functor.map_comp, ← Category.assoc, hr₂, Category.assoc, hinv₂]
  -- the projector of the first vertex
  obtain ⟨eA, heA⟩ : ∃ e : Ua ⟶ Ua, e = rA' ≫ iA := ⟨_, rfl⟩
  have heA₁ : eA ≫ aa = aa ≫ RV.r ≫ RV.i := by
    rw [heA, Category.assoc, ← hi₁, ← Category.assoc, ← hr₁', Category.assoc]
  have heA₂ : ca ≫ eA⟦(1 : ℤ)⟧' = (RP.r ≫ RP.i) ≫ ca := by
    rw [heA, CategoryTheory.Functor.map_comp, ← Category.assoc, hr₂', Category.assoc, hi₂,
      Category.assoc]
  have s1 : iA ≫ (𝟙 Ua - eA) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, heA, ← Category.assoc, hret, Category.id_comp,
      sub_self]
  have s2 : (𝟙 Ua - eA) ≫ rA' = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, heA, Category.assoc, hret, Category.comp_id,
      sub_self]
  have k1 : (𝟙 Ua - eA) ≫ aa = aa ≫ (𝟙 V - RV.r ≫ RV.i) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, heA₁]
  have k2 : ca ≫ (𝟙 Ua - eA)⟦(1 : ℤ)⟧' = (𝟙 Pt - RP.r ≫ RP.i) ≫ ca := by
    rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.comp_sub,
      Category.comp_id, heA₂, Preadditive.sub_comp, Category.id_comp]
  have k3 : (𝟙 V - RV.r ≫ RV.i) ≫ dV = dV := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hV₁, comp_zero, sub_zero]
  have k3' : dV ≫ (𝟙 V - RV.r ≫ RV.i) = dV := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hV₂, zero_comp, sub_zero]
  have k4 : (𝟙 Pt - RP.r ≫ RP.i) ≫ dP = dP := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hP₁, comp_zero, sub_zero]
  have k4' : dP ≫ (𝟙 Pt - RP.r ≫ RP.i) = dP := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hP₂, zero_comp, sub_zero]
  -- an operator on the first vertex, cut down to the moving part
  obtain ⟨d₀, hd₁, hd₂⟩ : ∃ d₀ : Ua ⟶ Ua, aa ≫ dV = d₀ ≫ aa ∧ ca ≫ d₀⟦(1 : ℤ)⟧' = dP ≫ ca :=
    complete_distinguished_triangle_morphism₁ _ _ abs abs dV dP h.symm
  obtain ⟨dA, hdA⟩ : ∃ d : Ua ⟶ Ua, d = (𝟙 Ua - eA) ≫ d₀ ≫ (𝟙 Ua - eA) := ⟨_, rfl⟩
  have m1 : dA ≫ aa = aa ≫ dV := by
    calc dA ≫ aa = (𝟙 Ua - eA) ≫ d₀ ≫ (𝟙 Ua - eA) ≫ aa := by
          rw [hdA, Category.assoc, Category.assoc]
      _ = (𝟙 Ua - eA) ≫ (d₀ ≫ aa) ≫ (𝟙 V - RV.r ≫ RV.i) := by rw [k1, Category.assoc]
      _ = ((𝟙 Ua - eA) ≫ aa) ≫ dV ≫ (𝟙 V - RV.r ≫ RV.i) := by
          rw [← hd₁, Category.assoc, Category.assoc]
      _ = aa ≫ ((𝟙 V - RV.r ≫ RV.i) ≫ dV) := by rw [k3', k1, Category.assoc]
      _ = aa ≫ dV := by rw [k3]
  have m2 : dP ≫ ca = ca ≫ dA⟦(1 : ℤ)⟧' := by
    symm
    calc ca ≫ dA⟦(1 : ℤ)⟧'
        = (ca ≫ (𝟙 Ua - eA)⟦(1 : ℤ)⟧') ≫ d₀⟦(1 : ℤ)⟧' ≫ (𝟙 Ua - eA)⟦(1 : ℤ)⟧' := by
          rw [hdA, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            Category.assoc]
      _ = (𝟙 Pt - RP.r ≫ RP.i) ≫ (ca ≫ d₀⟦(1 : ℤ)⟧') ≫ (𝟙 Ua - eA)⟦(1 : ℤ)⟧' := by
          rw [k2, Category.assoc, Category.assoc]
      _ = (𝟙 Pt - RP.r ≫ RP.i) ≫ dP ≫ (ca ≫ (𝟙 Ua - eA)⟦(1 : ℤ)⟧') := by
          rw [hd₂, Category.assoc]
      _ = ((𝟙 Pt - RP.r ≫ RP.i) ≫ dP) ≫ (𝟙 Pt - RP.r ≫ RP.i) ≫ ca := by
          rw [k2, Category.assoc]
      _ = (dP ≫ (𝟙 Pt - RP.r ≫ RP.i)) ≫ ca := by rw [k4, Category.assoc]
      _ = dP ≫ ca := by rw [k4']
  have m3 : iA ≫ dA = 0 := by rw [hdA, ← Category.assoc, s1, zero_comp]
  have m4 : dA ≫ rA' = 0 := by rw [hdA, Category.assoc, Category.assoc, s2, comp_zero, comp_zero]
  have m5 : IsIso (dA + rA' ≫ iA) := by
    rw [← heA]
    exact isIso₁_of_isIso₂₃ (Triangle.homMk (Triangle.mk aa ba ca) (Triangle.mk aa ba ca)
      (dA + eA) (dV + RV.r ≫ RV.i) (dP + RP.r ≫ RP.i)
      (by
        change aa ≫ (dV + RV.r ≫ RV.i) = (dA + eA) ≫ aa
        rw [Preadditive.comp_add, Preadditive.add_comp, m1, heA₁])
      (by
        change ba ≫ (dP + RP.r ≫ RP.i) = (dV + RV.r ≫ RV.i) ≫ ba
        rw [Preadditive.comp_add, Preadditive.add_comp, h, hcomm, Category.assoc])
      (by
        change ca ≫ (dA + eA)⟦(1 : ℤ)⟧' = (dP + RP.r ≫ RP.i) ≫ ca
        rw [CategoryTheory.Functor.map_add, Preadditive.comp_add, Preadditive.add_comp, ← m2,
          heA₂])) abs abs hV₃ hP₃
  exact ⟨⟨iA, rA', hret⟩, dA, m1, m2,
    (bigJFixed_spectral_retract_iff _ _).2 ⟨m3, m4, m5⟩, hi₁.symm, hr₁', hi₂, hr₂'⟩

/-- **The comparison map of the split first vertex.** In the setting of
the splitting of the first vertex, a map from the first vertex of the
fixed triangle that completes the comparison to a second triangle on the
fixed parts gives, after the projection of the retract, a map completing
the comparison on the whole triangle. -/
theorem bigJFixed_spectral_cocone_map {V Pt Vf Ptf Af Ua Xc G : C}
    {ψ : V ⟶ G} {pG : Xc ⟶ G} {tG : G ⟶ Pt} {mG : Pt ⟶ Xc⟦(1 : ℤ)⟧}
    (hm : Triangle.mk pG tG mG ∈ distTriang C)
    {aa : Ua ⟶ V} {ca : Pt ⟶ Ua⟦(1 : ℤ)⟧}
    (abs : Triangle.mk aa (ψ ≫ tG) ca ∈ distTriang C)
    (dV : V ⟶ V) (dP : Pt ⟶ Pt) (dG : G ⟶ G) (hψ : dV ≫ ψ = ψ ≫ dG) (hpd : pG ≫ dG = 0)
    (hdm : dP ≫ mG = 0)
    (RV : Retract Vf V) (RP : Retract Ptf Pt) (hP : bigJFixed_spectral_retract dP RP)
    (RA : Retract Af Ua) (dA : Ua ⟶ Ua) (hdA : dA ≫ aa = aa ≫ dV)
    (hA : bigJFixed_spectral_retract dA RA)
    {α : Af ⟶ Vf} {γ : Ptf ⟶ Af⟦(1 : ℤ)⟧}
    (h₁ : RA.i ≫ aa = α ≫ RV.i) (h₂ : ca ≫ RA.r⟦(1 : ℤ)⟧' = RP.r ≫ γ)
    (φf : Af ⟶ Xc) (hφ₁ : α ≫ RV.i ≫ ψ = φf ≫ pG) (hφ₂ : γ ≫ φf⟦(1 : ℤ)⟧' = RP.i ≫ mG) :
    aa ≫ ψ = (RA.r ≫ φf) ≫ pG ∧ ca ≫ (RA.r ≫ φf)⟦(1 : ℤ)⟧' = mG := by
  obtain ⟨-, hA₂, hA₃⟩ := (bigJFixed_spectral_retract_iff dA RA).1 hA
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ : ∃ w : Ua ⟶ Xc, aa ≫ ψ = w ≫ pG :=
      Triangle.coyoneda_exact₂ _ hm (aa ≫ ψ) (by
        change (aa ≫ ψ) ≫ tG = 0
        rw [Category.assoc]
        exact comp_distTriang_mor_zero₁₂ _ abs)
    have z1 : dA ≫ (aa ≫ ψ) = 0 := by
      rw [← Category.assoc, hdA, Category.assoc, hψ, ← Category.assoc, hw, Category.assoc, hpd,
        comp_zero]
    have z2 : (RA.r ≫ RA.i) ≫ (aa ≫ ψ) = (RA.r ≫ φf) ≫ pG := by
      rw [Category.assoc, ← Category.assoc RA.i, h₁, Category.assoc, hφ₁, Category.assoc]
    have z3 : dA ≫ ((RA.r ≫ φf) ≫ pG) = 0 := by
      rw [Category.assoc, ← Category.assoc, hA₂, zero_comp]
    have z4 : (RA.r ≫ RA.i) ≫ ((RA.r ≫ φf) ≫ pG) = (RA.r ≫ φf) ≫ pG := by
      simp only [Category.assoc, RA.retract_assoc]
    have := hA₃
    refine (cancel_epi (dA + RA.r ≫ RA.i)).1 ?_
    rw [Preadditive.add_comp, Preadditive.add_comp, z1, z2, z3, z4]
  · rw [CategoryTheory.Functor.map_comp, ← Category.assoc, h₂, Category.assoc, hφ₂]
    exact (bigJFixed_spectral_factor hP hdm).symm

end HodgeAtoms.Stack
