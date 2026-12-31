module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Complex.Basic

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

public section

@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.included_piece_internal"]
theorem included_piece_internal
    {V : ℕ → Type*}
    [∀ n, AddCommGroup (V n)]
    [∀ n, Module ℂ (V n)]
    (P : (p q : ℤ) → (n : ℕ) → Submodule ℂ (V n))
    (hP : ∀ n : ℕ,
      DirectSum.IsInternal
        (fun ab : {ab : ℕ × ℕ // ab.1 + ab.2 = n} =>
          P (Int.ofNat ab.1.1) (Int.ofNat ab.1.2) n)) :
    DirectSum.IsInternal
      (fun pq : ℤ × ℤ =>
        if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
          (P pq.1 pq.2 (Int.toNat pq.1 + Int.toNat pq.2)).map
            (DirectSum.lof ℂ ℕ V (Int.toNat pq.1 + Int.toNat pq.2))
        else ⊥) := by
  classical
  let J : ℕ → Type := fun n => {ab : ℕ × ℕ // ab.1 + ab.2 = n}
  let Q : (n : ℕ) → J n → Submodule ℂ (V n) :=
    fun n ab => P (Int.ofNat ab.1.1) (Int.ofNat ab.1.2) n
  have hQ (n : ℕ) : DirectSum.IsInternal (Q n) := by
    simpa [Q, J] using hP n
  let A : (Σ n : ℕ, J n) → Submodule ℂ (DirectSum ℕ V) :=
    fun s => (Q s.1 s.2).map (DirectSum.lof ℂ ℕ V s.1)
  have hLof (n : ℕ) : Function.Injective (DirectSum.lof ℂ ℕ V n) := by
    intro x y h
    have h' := congrArg (DirectSum.component ℂ ℕ V n) h
    simpa using h'
  let e (s : Σ n : ℕ, J n) : A s ≃ₗ[ℂ] Q s.1 s.2 :=
    (Submodule.equivMapOfInjective (DirectSum.lof ℂ ℕ V s.1) (hLof s.1)
      (Q s.1 s.2)).symm
  let d (n : ℕ) : DirectSum (J n) (fun j => ↥(Q n j)) ≃ₗ[ℂ] V n :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (Q n)) (hQ n)
  let E : DirectSum (Σ n : ℕ, J n) (fun s => ↥(A s)) ≃ₗ[ℂ] DirectSum ℕ V :=
    DirectSum.congrLinearEquiv e ≪≫ₗ
      (DirectSum.sigmaLcurryEquiv (R := ℂ) (ι := ℕ) (α := J)
        (δ := fun n j => ↥(Q n j)) ≪≫ₗ DirectSum.congrLinearEquiv d)
  have hSigma (s : Σ n : ℕ, J n) (y : ↥(Q s.1 s.2)) :
      DirectSum.sigmaLcurryEquiv (R := ℂ) (ι := ℕ) (α := J)
          (δ := fun n j => ↥(Q n j))
          (DirectSum.lof ℂ (Σ n : ℕ, J n) (fun s => ↥(Q s.1 s.2)) s y) =
        DirectSum.lof ℂ ℕ (fun n => DirectSum (J n) (fun j => ↥(Q n j))) s.1
          (DirectSum.lof ℂ (J s.1) (fun j => ↥(Q s.1 j)) s.2 y) := by
    change DirectSum.sigmaCurry (ι := ℕ) (α := J)
      (δ := fun n j => ↥(Q n j))
      (DirectSum.lof ℂ (Σ n : ℕ, J n) (fun s => ↥(Q s.1 s.2)) s y) = _
    rw [DirectSum.lof_eq_of, DirectSum.sigmaCurry_of]
    rfl
  have hEgen (s : Σ n : ℕ, J n) (x : ↥(A s)) :
      E (DirectSum.lof ℂ (Σ n : ℕ, J n) (fun s => ↥(A s)) s x) =
        DirectSum.lof ℂ ℕ V s.1 (e s x) := by
    simp only [E, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
      DirectSum.lmap_lof, hSigma]
    change DirectSum.lof ℂ ℕ V s.1
      (DirectSum.coeLinearMap (Q s.1)
        (DirectSum.lof ℂ (J s.1) (fun j => ↥(Q s.1 j)) s.2 (e s x))) = _
    rw [DirectSum.coeLinearMap_lof]
  have hEq : DirectSum.coeLinearMap A = E.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro s
    ext x n
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp x.property
    have hx : (⟨DirectSum.lof ℂ ℕ V s.1 y,
      (Submodule.mem_map).mpr ⟨y, hy, rfl⟩⟩ : A s) = x := by
      exact Subtype.ext hxy
    have he : (e s ⟨DirectSum.lof ℂ ℕ V s.1 y,
        (Submodule.mem_map).mpr ⟨y, hy, rfl⟩⟩ : Q s.1 s.2) = y := by
      apply hLof s.1
      simp [e, A, Q, Submodule.map_equivMapOfInjective_symm_apply]
    rw [← hx]
    change (DirectSum.lof ℂ ℕ V s.1 y) n =
      (E (DirectSum.lof ℂ (Σ n : ℕ, J n) (fun s => ↥(A s)) s
        ⟨DirectSum.lof ℂ ℕ V s.1 y, (Submodule.mem_map).mpr ⟨y, hy, rfl⟩⟩)) n
    rw [hEgen]
    rw [he]
  have hA : DirectSum.IsInternal A := by
    change Function.Bijective (DirectSum.coeLinearMap A)
    rw [hEq]
    exact E.bijective
  let F : (ℤ × ℤ) → Submodule ℂ (DirectSum ℕ V) := fun pq =>
    if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
      (P pq.1 pq.2 (Int.toNat pq.1 + Int.toNat pq.2)).map
        (DirectSum.lof ℂ ℕ V (Int.toNat pq.1 + Int.toNat pq.2))
    else ⊥
  let Zpos := {pq : ℤ × ℤ // 0 ≤ pq.1 ∧ 0 ≤ pq.2}
  let posEquiv : (Σ n : ℕ, J n) ≃ Zpos := {
    toFun := fun s => ⟨(Int.ofNat s.2.1.1, Int.ofNat s.2.1.2), by
      constructor <;> exact Int.natCast_nonneg _⟩
    invFun := fun z => ⟨Int.toNat z.1.1 + Int.toNat z.1.2,
      ⟨(Int.toNat z.1.1, Int.toNat z.1.2), rfl⟩⟩
    left_inv := by
      intro s
      rcases s with ⟨n, ⟨⟨a, b⟩, hab⟩⟩
      subst n
      simp
    right_inv := by
      intro z
      rcases z with ⟨⟨p, q⟩, hpq⟩
      rcases hpq with ⟨hp, hq⟩
      simp [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]
  }
  have hFam (s : Σ n : ℕ, J n) : A s = F (posEquiv s).1 := by
    rcases s with ⟨n, ⟨⟨a, b⟩, hab⟩⟩
    subst n
    simp [A, Q, F, posEquiv]
  have hPosFromNZ (pq : ℤ × ℤ) (hpq : F pq ≠ ⊥) :
      0 ≤ pq.1 ∧ 0 ≤ pq.2 := by
    by_cases h : 0 ≤ pq.1 ∧ 0 ≤ pq.2
    · exact h
    · exact False.elim (hpq (by simp [F, h]))
  let Snz := {s : (Σ n : ℕ, J n) // A s ≠ ⊥}
  let Pnz := {z : Zpos // F z.1 ≠ ⊥}
  let Tnz := {pq : ℤ × ℤ // F pq ≠ ⊥}
  have hSub (s : Σ n : ℕ, J n) : A s ≠ ⊥ ↔ F (posEquiv s).1 ≠ ⊥ := by
    rw [hFam]
  let ePos : Snz ≃ Pnz := posEquiv.subtypeEquiv hSub
  let eToFull : Pnz ≃ Tnz := {
    toFun := fun z => ⟨z.1.1, z.2⟩
    invFun := fun z => ⟨⟨z.1, hPosFromNZ z.1 z.2⟩, z.2⟩
    left_inv := by
      intro z
      cases z
      rfl
    right_inv := by
      intro z
      cases z
      rfl
  }
  let eAll : Snz ≃ Tnz := ePos.trans eToFull
  have hSnz : DirectSum.IsInternal (fun s : Snz => A s.1) :=
    DirectSum.isInternal_ne_bot_iff.mpr hA
  have hReindex (z : Tnz) : F z.1 = A (eAll.symm z).1 := by
    have hcoords : (posEquiv (eAll.symm z).1).1 = z.1 := by
      change (posEquiv (ePos.symm (eToFull.symm z)).1).1 = z.1
      calc
        (posEquiv (ePos.symm (eToFull.symm z)).1).1 = (eToFull.symm z).1.1 := by
          have h := congrArg Subtype.val (ePos.apply_symm_apply (eToFull.symm z))
          exact congrArg Subtype.val h
        _ = z.1 := rfl
    calc
      F z.1 = F (posEquiv (eAll.symm z).1).1 := congrArg F hcoords.symm
      _ = A (eAll.symm z).1 := (hFam (eAll.symm z).1).symm
  have hIndep : iSupIndep (fun z : Tnz => F z.1) := by
    have h' : iSupIndep (fun z : Tnz => A (eAll.symm z).1) :=
      hSnz.submodule_iSupIndep.comp eAll.symm.injective
    simpa only [hReindex] using h'
  have hSpan : iSup (fun z : Tnz => F z.1) = ⊤ := by
    rw [show (fun z : Tnz => F z.1) = fun z => A (eAll.symm z).1 from funext hReindex]
    calc
      iSup (fun z : Tnz => A (eAll.symm z).1) = iSup (fun s : Snz => A s.1) := by
        apply le_antisymm
        · exact iSup_le fun z => le_iSup (fun s : Snz => A s.1) (eAll.symm z)
        · apply iSup_le
          intro s
          obtain ⟨z, hz⟩ := eAll.symm.surjective s
          rw [← hz]
          exact le_iSup_of_le z le_rfl
      _ = ⊤ := hSnz.submodule_iSup_eq_top
  have hTnz : DirectSum.IsInternal (fun z : Tnz => F z.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndep hSpan
  change DirectSum.IsInternal F
  exact DirectSum.isInternal_ne_bot_iff.mp hTnz

#print axioms HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.included_piece_internal

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
