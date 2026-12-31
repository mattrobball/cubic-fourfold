module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.restricted_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.pullback_mul_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.quotient_piece_embedding

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DirectSum
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

variable {X Y : Scheme} (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
  (i : X ⟶ A.relativeProj) (p : X ⟶ Y) (hi : i ≫ A.relativeProjToBase = p)

/-- A form vanishing on the embedded scheme still vanishes after multiplication by a form. -/
theorem restrictedProjCoordinateSection_mul_eq_zero (W : Y.Opens) (d e : ℕ)
    (s : Γ(A.X d, W)) (t : Γ(A.X e, W))
    (hs : restrictedProjCoordinateSection A i p hi W d s = 0) :
    restrictedProjCoordinateSection A i p hi W (d + e)
      (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.X n, W)) s t) = 0 := by
  have hV : p ⁻¹ᵁ W ≤ i ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, hi]
  have key : ∀ (n : ℤ) (h : ((d + e : ℕ) : ℤ) = n),
      i.pullbackSectionsLE (A.relativeProjTwistingSheaf n) (A.relativeProjToBase ⁻¹ᵁ W)
        (p ⁻¹ᵁ W) hV ((A.relativeProjToTwistingSheaf h).app W
          (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.X n, W)) s t)) = 0 →
      restrictedProjCoordinateSection A i p hi W (d + e)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.X n, W)) s t) = 0 := by
    intro n h h0
    subst h
    rw [restrictedProjCoordinateSection_def]
    exact h0
  refine key ((d : ℤ) + (e : ℤ)) (by push_cast; ring) ?_
  rw [restrictedProjCoordinateSection_def] at hs
  have hm := CommMon.relativeProjTwistingSheafMul_relativeProjToTwistingSheaf_app A
    (m := (d : ℤ)) (n := (e : ℤ)) (i := d) (j := e) rfl rfl W s t
  rw [← hm]
  exact pullbackSectionsLE_relativeProjTwistingSheafMul_eq_zero A i _ _ _ _ hV _ _ hs

/-- On each open of the base the forms vanishing on the embedded scheme, taken degree by
degree, make a homogeneous ideal. -/
theorem exists_relativeProjVanishingIdeal (W : Y.Opens) :
    ∃ I : HomogeneousIdeal (A.gradedSectionsGrading W), ∀ x : ⨁ n, Γ(A.X n, W),
      x ∈ I.toIdeal ↔ ∀ d, restrictedProjCoordinateSection A i p hi W d (x d) = 0 := by
  classical
  let T : AddSubmonoid (⨁ n, Γ(A.X n, W)) :=
    { carrier := {x | ∀ d, restrictedProjCoordinateSection A i p hi W d (x d) = 0}
      zero_mem' := fun d => by
        rw [DirectSum.zero_apply]
        exact restrictedProjCoordinateSection_zero A i p hi W d
      add_mem' := fun {x y} hx hy d => by
        rw [DirectSum.add_apply, restrictedProjCoordinateSection_add, hx d, hy d, add_zero] }
  have hof : ∀ (n : ℕ) (u : Γ(A.X n, W)),
      restrictedProjCoordinateSection A i p hi W n u = 0 →
        DirectSum.of (fun n ↦ Γ(A.X n, W)) n u ∈ T := by
    intro n u hu d
    by_cases h : n = d
    · subst h
      rw [DirectSum.of_eq_same]
      exact hu
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      exact restrictedProjCoordinateSection_zero A i p hi W d
  have hmul : ∀ (n : ℕ) (u : Γ(A.X n, W)),
      restrictedProjCoordinateSection A i p hi W n u = 0 →
        ∀ r : ⨁ n, Γ(A.X n, W), r * DirectSum.of (fun n ↦ Γ(A.X n, W)) n u ∈ T := by
    intro n u hu r
    induction r using DirectSum.induction_on with
    | zero => rw [zero_mul]; exact T.zero_mem
    | of e t =>
      rw [mul_comm, DirectSum.of_mul_of]
      exact hof _ _ (restrictedProjCoordinateSection_mul_eq_zero A i p hi W n e u t hu)
    | add a b ha hb => rw [add_mul]; exact T.add_mem ha hb
  let J : Ideal (⨁ n, Γ(A.X n, W)) :=
    { carrier := T
      zero_mem' := T.zero_mem
      add_mem' := T.add_mem
      smul_mem' := fun r x hx => by
        change r * x ∈ T
        rw [← DirectSum.sum_support_of x, Finset.mul_sum]
        exact T.sum_mem fun n _ => hmul n (x n) (hx n) r }
  have hJ : J.IsHomogeneous (A.gradedSectionsGrading W) := by
    intro d r hr
    rw [DirectSum.coe_decompose_summand]
    exact hof d (r d) (hr d)
  exact ⟨⟨J, hJ⟩, fun x => Iff.rfl⟩

/-- A closed or arbitrary embedding into a relative Proj has homogeneous coordinate
quotients: on each affine open of the base, the quotient of the sections of the graded algebra
by the forms vanishing on the source. -/
theorem nonempty_relativeProjCoordinateQuotient :
    Nonempty (RelativeProjCoordinateQuotient A i p hi) := by
  classical
  choose I hI using fun W : Y.affineOpens => exists_relativeProjVanishingIdeal A i p hi W.1
  have emb : ∀ (W : Y.affineOpens) (d : ℕ),
      ∃ f : (I W).quotientGrading d ↪
        Γ((Scheme.Modules.pullback i).obj (A.relativeProjTwistingSheaf (d : ℤ)), p ⁻¹ᵁ W.1),
        ∀ (s : Γ(A.X d, W.1))
          (hs : Ideal.Quotient.mk (I W).toIdeal (DirectSum.of _ d s) ∈ (I W).quotientGrading d),
          f ⟨Ideal.Quotient.mk (I W).toIdeal (DirectSum.of _ d s), hs⟩ =
            restrictedProjCoordinateSection A i p hi W.1 d s := by
    intro W d
    let ρ : A.gradedSectionsGrading W.1 d →+
        Γ((Scheme.Modules.pullback i).obj (A.relativeProjTwistingSheaf (d : ℤ)), p ⁻¹ᵁ W.1) :=
      AddMonoidHom.mk' (fun a => restrictedProjCoordinateSection A i p hi W.1 d (a.1 d))
        fun a b => by
          rw [Submodule.coe_add, DirectSum.add_apply, restrictedProjCoordinateSection_add]
    have hρ : ∀ a : A.gradedSectionsGrading W.1 d,
        (a : ⨁ n, Γ(A.X n, W.1)) ∈ (I W).toIdeal ↔ ρ a = 0 := by
      intro a
      obtain ⟨m, hm⟩ := DirectSum.mem_summand.mp a.2
      rw [hI W]
      refine ⟨fun h => h d, fun h e => ?_⟩
      by_cases he : d = e
      · subst he
        exact h
      · rw [← hm, DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)]
        exact restrictedProjCoordinateSection_zero A i p hi W.1 e
    obtain ⟨f, hf⟩ := exists_quotientPiece_embedding (A.gradedSectionsGrading W.1)
      (I W).toIdeal d ρ hρ
    refine ⟨f, fun s hs => ?_⟩
    refine (hf ⟨_, A.of_mem_gradedSectionsGrading d s⟩ hs).trans ?_
    change restrictedProjCoordinateSection A i p hi W.1 d
      (DirectSum.of (fun n ↦ Γ(A.X n, W.1)) d s d) = _
    rw [DirectSum.of_eq_same]
  choose f hf using emb
  exact ⟨⟨I, f, fun W d s => hf W d s _⟩⟩

end HodgeAtoms
