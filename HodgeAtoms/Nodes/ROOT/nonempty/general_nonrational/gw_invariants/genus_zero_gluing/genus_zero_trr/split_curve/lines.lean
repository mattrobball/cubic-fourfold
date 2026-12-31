module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.three_point
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable

/-! # The curve of a connected part of a tree of projective lines -/

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

/-- **Gluing a tree of projective lines.** Projective lines over a field, glued along a tree of pairs of
different rational points, form a prestable curve of genus zero with the universal property of the quotient. A
rational point of a line that is not glued is a smooth point. -/
theorem exists_glued_lines {K : Type u} [Field K] {m : ℕ} (hm : Nonempty (Fin m)) {W : Type u} [Finite W]
    (a b : W → Fin m) (p q : W → (Spec (.of K) ⟶ projectiveLine K))
    (hp : ∀ n, p n ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
    (hq : ∀ n, q n ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
    (haa : ∀ n n', a n = a n' → p n = p n' → n = n') (hbb : ∀ n n', b n = b n' → q n = q n' → n = n')
    (hab : ∀ n n', a n = b n' → p n ≠ q n')
    (hconn : ∀ i j : Fin m,
      Relation.ReflTransGen (fun c d => ∃ n, (a n = c ∧ b n = d) ∨ (a n = d ∧ b n = c)) i j)
    (htree : ∀ (κ : Type u) [Field κ] (v : W → κ), ∃ c : Fin m → κ, ∀ n, c (a n) - c (b n) = v n) :
    ∃ (C : Scheme.{u}) (π : C ⟶ Spec (.of K)) (_ : PrestableFamily π) (ι : Fin m → (projectiveLine K ⟶ C)),
      GenusZero π ∧ (∀ i, ι i ≫ π = projectiveLine K ↘ Spec (.of K)) ∧
      (∀ n, p n ≫ ι (a n) = q n ≫ ι (b n)) ∧
      (∀ (Z : Scheme.{u}) (f g : C ⟶ Z), (∀ i, ι i ≫ f = ι i ≫ g) → f = g) ∧
      (∀ (Z : Scheme.{u}) (f : Fin m → (projectiveLine K ⟶ Z)),
        (∀ n, p n ≫ f (a n) = q n ≫ f (b n)) → ∃ φ : C ⟶ Z, ∀ i, ι i ≫ φ = f i) ∧
      ∀ [LocallyOfFinitePresentation π] (i : Fin m) (r : Spec (.of K) ⟶ projectiveLine K),
        r ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ → (∀ n, a n = i → r ≠ p n) → (∀ n, b n = i → r ≠ q n) →
        Set.range (r ≫ ι i) ⊆ π.smoothLocus := by
  classical
  have hcl : ∀ r : Spec (.of K) ⟶ projectiveLine K, r ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ →
      IsClosedImmersion r := by
    intro r hr
    have : IsClosedImmersion (r ≫ (projectiveLine K ↘ Spec (.of K))) := by rw [hr]; infer_instance
    exact IsClosedImmersion.of_comp r (projectiveLine K ↘ Spec (.of K))
  have hclp := fun n => hcl (p n) (hp n)
  have hclq := fun n => hcl (q n) (hq n)
  have hsec : ∀ {r r' : Spec (.of K) ⟶ projectiveLine K}, r ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ →
      r' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ → ∀ t t', r t = r' t' → r = r' := by
    intro r r' hr hr' t t' h
    refine eq_of_apply_closedPoint_eq_of_comp_eq_id hr hr' ?_
    rw [Subsingleton.elim (IsLocalRing.closedPoint K : Spec (.of K)) t]
    exact h.trans (congrArg r' (Subsingleton.elim _ _))
  have hdisj : ∀ {r r' : Spec (.of K) ⟶ projectiveLine K}, r ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ →
      r' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ → r ≠ r' → Disjoint (Set.range r) (Set.range r') := by
    intro r r' hr hr' h
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact h (hsec hr hr' t t' ht'.symm)
  have hsm : ∀ x : projectiveLine K, x ∈ (projectiveLine K ↘ Spec (.of K)).smoothLocus := by
    intro x
    rw [(Scheme.Hom.smoothLocus_eq_top_iff (f := projectiveLine K ↘ Spec (.of K))).mpr inferInstance]
    trivial
  have hne : ∀ w, a w ≠ b w := by
    intro w hw
    obtain ⟨c, hc⟩ := htree (ULift.{u} ℚ) (fun _ => 1)
    have h := hc w
    rw [hw, sub_self] at h
    exact zero_ne_one h
  have hall : (∀ (i : Fin m) (w w' : W) (hw : a w = i) (hw' : a w' = i), w ≠ w' →
        Disjoint (Set.range (p w ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw)))
          (Set.range (p w' ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : a w = i) (hw' : b w' = i),
        Disjoint (Set.range (p w ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw)))
          (Set.range (q w' ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : b w = i) (hw' : a w' = i),
        Disjoint (Set.range (q w ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw)))
          (Set.range (p w' ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : b w = i) (hw' : b w' = i), w ≠ w' →
        Disjoint (Set.range (q w ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw)))
          (Set.range (q w' ≫ eqToHom (congrArg (fun _ : Fin m => projectiveLine K) hw')))) := by
    simp only [eqToHom_refl, Category.comp_id]
    exact ⟨fun i w w' h h' hn => hdisj (hp w) (hp w') fun e => hn (haa w w' (h.trans h'.symm) e),
      fun i w w' h h' => hdisj (hp w) (hq w') (hab w w' (h.trans h'.symm)),
      fun i w w' h h' => hdisj (hq w) (hp w') (hab w' w (h'.trans h.symm)).symm,
      fun i w w' h h' hn => hdisj (hq w) (hq w') fun e => hn (hbb w w' (h.trans h'.symm) e)⟩
  obtain ⟨C, π, ι, -, hπ, hid, hu, hd, -⟩ := finiteGlueQuotient (fun _ : Fin m => projectiveLine K)
    (fun _ => projectiveLine K ↘ Spec (.of K)) a b p q hp hq hne hall
  obtain ⟨h1, h2, h3, -⟩ := gluePrestableGenusZero (fun _ : Fin m => projectiveLine K)
    (fun _ => projectiveLine K ↘ Spec (.of K)) (fun _ => genusZero_projectiveLineStruct K) hm a b p q hp hq
    (fun w => ⟨fun x _ => hsm x, fun x _ => hsm x⟩) hall hconn htree C π ι hπ hid hd hu
  refine ⟨C, π, h1, ι, h2, hπ, hid, hu, hd, ?_⟩
  rintro _ i r hr h h' _ ⟨t, rfl⟩
  refine h3 i (r t) (hsm _) ?_ ?_
  · intro w hw t'
    simp only [eqToHom_refl, Category.comp_id]
    exact fun e => h w hw (hsec hr (hp w) t t' e)
  · intro w hw t'
    simp only [eqToHom_refl, Category.comp_id]
    exact fun e => h' w hw (hsec hr (hq w) t t' e)

end HodgeAtoms.Stack
