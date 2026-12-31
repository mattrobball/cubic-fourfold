module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import Mathlib.Data.List.Chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Two consecutive chains, the first through stages projective over `X₁` and the second through
stages projective over `X₂`, give the indexed factorization of `φ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.realizes"]
theorem factorChain_realizes
    {X₁ X₂ : Over 𝐒}
    [IsIntegral X₁.left] [IsProper X₁.hom] [Smooth X₁.hom]
    [IsIntegral X₂.left] [IsProper X₂.hom] [Smooth X₂.hom]
    (φ : X₁.left.PartialIso X₂.left)
    (hφ : φ.IsOver X₁.hom X₂.hom)
    (U : X₁.left.Opens) (hU : U ≤ φ.toPartialMap.domain)
    (s : FactorStage 𝐒 X₁) (p : X₁.left.PartialIso X₂.left) (Ue : X₂.left.Opens)
    (hUe : Set.range (fun z : U.toScheme =>
      (X₁.left.homOfLE hU ≫ φ.toPartialMap.hom) z) = (Ue : Set X₂.left))
    (hp : p.toRationalMap = φ.toRationalMap)
    (h₁ : FactorChain (fun s : FactorStage 𝐒 X₁ =>
        StageProjectiveTo s.obj X₁ s.fromBase.symm.toRationalMap)
      ⟨X₁, inferInstance, inferInstance, inferInstance, U, .ofIso (Iso.refl _)⟩ s)
    (h₂ : FactorChain (fun s : FactorStage 𝐒 X₁ =>
        StageProjectiveTo s.obj X₂ (s.fromBase.symm.trans φ).toRationalMap)
      s ⟨X₂, inferInstance, inferInstance, inferInstance, Ue, p⟩) :
    ∃ (m : ℕ),
      ∃ (V : Fin (m + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom)
        (Ustage : ∀ j, (V j).left.Opens)
        (e₀ : V 0 = X₁) (eLast : V (Fin.last m) = X₂)
        (φstep : ∀ j : Fin m,
          (V j.castSucc).left.PartialIso (V j.succ).left)
        (prefixMap : ∀ j, X₁.left.PartialIso (V j).left),
        ∃ (U₂ : X₂.left.Opens),
        Set.range (fun z : U.toScheme =>
          (X₁.left.homOfLE hU ≫ φ.toPartialMap.hom) z) = (U₂ : Set X₂.left) ∧
        Ustage 0 = (eqToHom e₀).left ⁻¹ᵁ U ∧
        Ustage (Fin.last m) = (eqToHom eLast).left ⁻¹ᵁ U₂ ∧
        prefixMap 0 = Scheme.PartialIso.ofIso
          (eqToIso (congrArg Over.left e₀.symm)) ∧
        ((prefixMap (Fin.last m)).trans
          (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eLast)))).toRationalMap =
            φ.toRationalMap ∧
        (∀ j : Fin m,
          (φstep j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
          Ustage j.castSucc ≤ (φstep j).source ∧
          Ustage j.succ ≤ (φstep j).target ∧
          (φstep j).iso.hom ''ᵁ ((φstep j).source.ι ⁻¹ᵁ Ustage j.castSucc) =
            (φstep j).target.ι ⁻¹ᵁ Ustage j.succ ∧
          prefixMap j.succ = (prefixMap j.castSucc).trans (φstep j) ∧
          ((∃ e : (V j.castSucc).left ≅ (V j.succ).left,
              (φstep j).toRationalMap = e.hom.toRationalMap ∧
              e.hom ≫ (V j.succ).hom = (V j.castSucc).hom) ∨
            (∃ (C : (V j.succ).left.IdealSheafData)
                (b : (V j.castSucc).left ⟶ (V j.succ).left),
              C.support ≠ ⊤ ∧
              Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
              IrreducibleSpace C.subscheme ∧
              Disjoint (C.support : Set (V j.succ).left)
                (Ustage j.succ : Set (V j.succ).left) ∧
              (φstep j).toRationalMap = b.toRationalMap ∧
              b ≫ (V j.succ).hom = (V j.castSucc).hom ∧
              ∃ e : (V j.castSucc).left ≅ C.blowUp,
                e.hom ≫ C.blowUpπ = b) ∨
            (∃ (C : (V j.castSucc).left.IdealSheafData)
                (b : (V j.succ).left ⟶ (V j.castSucc).left),
              C.support ≠ ⊤ ∧
              Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
              IrreducibleSpace C.subscheme ∧
              Disjoint (C.support : Set (V j.castSucc).left)
                (Ustage j.castSucc : Set (V j.castSucc).left) ∧
              (φstep j).symm.toRationalMap = b.toRationalMap ∧
              b ≫ (V j.castSucc).hom = (V j.succ).hom ∧
              ∃ e : (V j.succ).left ≅ C.blowUp,
                e.hom ≫ C.blowUpπ = b))) ∧
        ∃ j₀ : Fin (m + 1),
          (∀ j : Fin (m + 1), j ≤ j₀ →
            ∃ f : (V j).left ⟶ X₁.left,
              IsGrothendieckProjective f ∧
              f ≫ X₁.hom = (V j).hom ∧
              (prefixMap j).symm.toRationalMap =
                AlgebraicGeometry.Scheme.Hom.toRationalMap f) ∧
          (∀ j : Fin (m + 1), j₀ ≤ j →
            ∃ g : (V j).left ⟶ X₂.left,
              IsGrothendieckProjective g ∧
              g ≫ X₂.hom = (V j).hom ∧
              ((prefixMap j).symm.trans φ).toRationalMap =
                AlgebraicGeometry.Scheme.Hom.toRationalMap g) ∧
          ((IsGrothendieckProjective X₁.hom ∧ IsGrothendieckProjective X₂.hom) →
            ∀ j, IsGrothendieckProjective (V j).hom) := by
  classical
  let P (t : FactorStage 𝐒 X₁) := StageProjectiveTo t.obj X₁ t.fromBase.symm.toRationalMap
  let Q (t : FactorStage 𝐒 X₁) := StageProjectiveTo t.obj X₂ (t.fromBase.symm.trans φ).toRationalMap
  let a : FactorStage 𝐒 X₁ :=
    ⟨X₁, inferInstance, inferInstance, inferInstance, U, .ofIso (Iso.refl _)⟩
  let b : FactorStage 𝐒 X₁ :=
    ⟨X₂, inferInstance, inferInstance, inferInstance, Ue, p⟩
  have indexed :
      ∃ (m : ℕ) (v : Fin (m + 1) → FactorStage 𝐒 X₁) (cut : Fin (m + 1))
        (step : ∀ j : Fin m, (v j.castSucc).obj.left.PartialIso (v j.succ).obj.left),
        v 0 = a ∧ v (Fin.last m) = b ∧
        (∀ j, IsFactorStep (v j.castSucc) (v j.succ) (step j)) ∧
        (∀ j ≤ cut, P (v j)) ∧ (∀ j ≥ cut, Q (v j)) := by
    let R (t u : FactorStage 𝐒 X₁) :=
      ∃ f : t.obj.left.PartialIso u.obj.left, IsFactorStep t u f
    let listChain (t₀ : FactorStage 𝐒 X₁) (D : FactorStage 𝐒 X₁ → Prop)
        (t₁ : FactorStage 𝐒 X₁) : Prop :=
      ∃ xs : List (FactorStage 𝐒 X₁), (t₀ :: xs).IsChain R ∧
        (t₀ :: xs).getLast (List.cons_ne_nil _ _) = t₁ ∧
        ∀ t ∈ t₀ :: xs, D t
    have toList {t₀ t₁ : FactorStage 𝐒 X₁} {D : FactorStage 𝐒 X₁ → Prop}
        (chain : FactorChain D t₀ t₁) : listChain t₀ D t₁ := by
      refine FactorChain.inductionOn (motive := listChain t₀ D) chain ?_ ?_
      · intro h
        refine ⟨[], List.IsChain.singleton _, rfl, ?_⟩
        intro t ht
        rw [List.mem_singleton.mp ht]
        exact h
      · intro t u _ hu f hf ih
        obtain ⟨xs, hChain, hLast, hAll⟩ := ih
        have hsplit : (t₀ :: xs).dropLast ++ [t] = t₀ :: xs := by
          simpa only [hLast] using List.dropLast_concat_getLast (List.cons_ne_nil t₀ xs)
        refine ⟨xs ++ [u], ?_, ?_, ?_⟩
        · change ((t₀ :: xs) ++ [u]).IsChain R
          rw [← hsplit, List.append_assoc, List.singleton_append, List.isChain_split, hsplit]
          exact ⟨hChain, List.isChain_pair.mpr ⟨f, hf⟩⟩
        · change ((t₀ :: xs) ++ [u]).getLast (by simp) = u
          simp [List.getLast_append_of_ne_nil]
        · intro v hv
          change v ∈ (t₀ :: xs) ++ [u] at hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hAll v hv
          · rw [List.mem_singleton.mp hv]
            exact hu
    obtain ⟨xs, hxs, exs, pxs⟩ := toList (show FactorChain P a s from h₁)
    obtain ⟨ys, hys, eys, qys⟩ := toList (show FactorChain Q s b from h₂)
    -- Use the shared stage once, with the first and second lists meeting at its index.
    let front := (a :: xs).dropLast
    have hfront : front ++ [s] = a :: xs := by
      simpa only [front, exs] using List.dropLast_concat_getLast (List.cons_ne_nil a xs)
    have hlen : front.length = xs.length := by simp [front]
    let stages := (a :: xs) ++ ys
    have hstages : stages = front ++ (s :: ys) := by
      change (a :: xs) ++ ys = _
      rw [← hfront, List.append_assoc, List.singleton_append]
    have hchain : stages.IsChain R := by
      rw [hstages, List.isChain_split, hfront]
      exact ⟨hxs, hys⟩
    let m := xs.length + ys.length
    have hsize : stages.length = m + 1 := by simp [stages, m]
    let v : Fin (m + 1) → FactorStage 𝐒 X₁ :=
      fun j => stages[j.val]'(by simpa only [hsize] using j.isLt)
    let cut : Fin (m + 1) := ⟨xs.length, by dsimp [m]; omega⟩
    have edge (j : Fin m) : R (v j.castSucc) (v j.succ) :=
      hchain.getElem j.val (by rw [hsize]; exact Nat.succ_lt_succ j.isLt)
    change ∀ j : Fin m, ∃ f : (v j.castSucc).obj.left.PartialIso (v j.succ).obj.left,
      IsFactorStep (v j.castSucc) (v j.succ) f at edge
    choose step hstep using edge
    refine ⟨m, v, cut, step, rfl, ?_, hstep, ?_, ?_⟩
    · have hLast : stages.getLast (by simp [stages]) = b := by
        simpa only [hstages, List.getLast_append_of_ne_nil _ (List.cons_ne_nil s ys)] using eys
      simpa only [List.getLast_eq_getElem, hsize, Nat.add_sub_cancel, v, Fin.val_last] using hLast
    · intro j hj
      have hi : j.val < (a :: xs).length := by
        change j.val ≤ xs.length at hj
        exact Nat.lt_succ_of_le hj
      dsimp only [v, stages]
      rw [List.getElem_append_left hi]
      exact pxs _ (List.getElem_mem _)
    · intro j hj
      have hi : front.length ≤ j.val := by
        change xs.length ≤ j.val at hj
        rwa [hlen]
      dsimp only [v]
      simp only [hstages, List.getElem_append_right hi]
      exact qys _ (List.getElem_mem _)
  obtain ⟨m, v, cut, step, first, last, edges, left, right⟩ := indexed
  let e₀ := congrArg FactorStage.obj first
  let eLast := congrArg FactorStage.obj last
  have marked {t u : FactorStage 𝐒 X₁} (e : t = u) :
      t.marked = (eqToHom (congrArg FactorStage.obj e)).left ⁻¹ᵁ u.marked := by
    subst u
    simp
  have startMap {t : FactorStage 𝐒 X₁} (h : t = a) :
      t.fromBase = Scheme.PartialIso.ofIso
        (eqToIso (congrArg Over.left (congrArg FactorStage.obj h).symm)) := by
    subst t
    rfl
  have endMap {t : FactorStage 𝐒 X₁} (h : t = b) :
      (t.fromBase.trans (Scheme.PartialIso.ofIso
        (eqToIso (congrArg Over.left (congrArg FactorStage.obj h))))).toRationalMap =
          φ.toRationalMap := by
    subst t
    change (p.trans (.ofIso (Iso.refl X₂.left))).toRationalMap = _
    rw [partialIso_trans_toRationalMap p _ p.toRationalMap rfl]
    have hOver : (Scheme.PartialIso.ofIso (Iso.refl X₂.left)).IsOver
        (𝟙 X₂.left) (𝟙 X₂.left) := by
      change (X₂.left.topIso ≪≫ Iso.refl _ ≪≫ X₂.left.topIso.symm).hom ≫
        (⊤ : X₂.left.Opens).ι ≫ 𝟙 X₂.left = (⊤ : X₂.left.Opens).ι ≫ 𝟙 X₂.left
      simp
    have hPartial : (Scheme.PartialIso.ofIso (Iso.refl X₂.left)).toPartialMap.IsOver
        (𝟙 X₂.left) (𝟙 X₂.left) := ⟨hOver⟩
    have hRestrict := Scheme.PartialMap.isOver_iff_eq_restrict.mp hPartial
    rw [Scheme.PartialMap.compHom_id] at hRestrict
    have hId : (Scheme.PartialIso.ofIso (Iso.refl X₂.left)).toRationalMap =
        Scheme.RationalMap.id X₂.left := by
      change (Scheme.PartialIso.ofIso (Iso.refl X₂.left)).toPartialMap.toRationalMap =
        (𝟙 X₂.left : X₂.left ⟶ X₂.left).toPartialMap.toRationalMap
      rw [hRestrict, Scheme.PartialMap.restrict_toRationalMap]
    rw [hId, Scheme.RationalMap.comp_id, hp]
  refine ⟨m, fun j => (v j).obj, fun j => (v j).integral, fun j => (v j).proper,
    fun j => (v j).smooth, fun j => (v j).marked, e₀, eLast, step,
    fun j => (v j).fromBase, Ue, hUe, marked first, marked last, startMap first, endMap last,
    fun j => (IsFactorStep.iff_conditions _ _ _).mp (edges j), cut, ?_, ?_, ?_⟩
  · intro j hj
    exact StageProjectiveTo.exists_morphism (left j hj)
  · intro j hj
    exact StageProjectiveTo.exists_morphism (right j hj)
  · rintro ⟨h₁proj, h₂proj⟩ j
    have comp {A T : Over 𝐒} {r : A.left.RationalMap T.left} (hT : IsGrothendieckProjective T.hom)
        (h : StageProjectiveTo A T r) : IsGrothendieckProjective A.hom := by
      obtain ⟨g, hg, heq, _⟩ := h.exists_morphism
      let _ := hg
      let _ := hT
      rw [← heq]
      exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 g T.hom
    rcases le_total j cut with hj | hj
    · exact comp h₁proj (left j hj)
    · exact comp h₂proj (right j hj)

end HodgeAtoms
