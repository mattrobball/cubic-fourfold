module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.tree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.subtree
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale

/-! # Splitting a genus-zero prestable curve at a node -/

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

/-- Removing one edge from a tree leaves two connected parts. The vertices are labelled by `c`, which drops by
one along the edge `o` and is constant along the other edges: every vertex has the label of one end of `o`, and
is joined to that end by the other edges. -/
theorem tree_sides {V N κ : Type*} [Field κ] (a b : N → V) (o : N) (c : V → κ)
    (ho : c (a o) - c (b o) = 1) (hc : ∀ n, n ≠ o → c (a n) = c (b n))
    (hconn : ∀ i j, Relation.ReflTransGen (fun x y => ∃ n, (a n = x ∧ b n = y) ∨ (a n = y ∧ b n = x)) i j)
    (i : V) :
    (c i = c (a o) ∧ Relation.ReflTransGen
        (fun x y => ∃ n, (n ≠ o ∧ c (a n) = c (a o)) ∧ ((a n = x ∧ b n = y) ∨ (a n = y ∧ b n = x))) (a o) i) ∨
    (c i = c (b o) ∧ Relation.ReflTransGen
        (fun x y => ∃ n, (n ≠ o ∧ c (a n) = c (b o)) ∧ ((a n = x ∧ b n = y) ∨ (a n = y ∧ b n = x))) (b o) i) := by
  induction hconn (a o) i with
  | refl => exact Or.inl ⟨rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨n, h⟩ := hstep
    by_cases hn : n = o
    · subst hn
      rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact Or.inr ⟨rfl, .refl⟩
      · exact Or.inl ⟨rfl, .refl⟩
    · have h' := hc n hn
      rcases ih with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine Or.inl ?_
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h'.symm.trans h₁, h₂.tail ⟨n, ⟨hn, h₁⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨h'.trans h₁, h₂.tail ⟨n, ⟨hn, h'.trans h₁⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
      · refine Or.inr ?_
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h'.symm.trans h₁, h₂.tail ⟨n, ⟨hn, h₁⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨h'.trans h₁, h₂.tail ⟨n, ⟨hn, h'.trans h₁⟩, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- **Splitting a genus-zero curve at a node.** Over an algebraically closed field, a genus-zero prestable curve
`X` with a non-smooth point `x` is the union of two genus-zero prestable curves glued at a smooth point of each,
the glued point being `x`. Every smooth `K`-point of `X` comes from a smooth `K`-point of one of the two curves. -/
theorem exists_split_of_genusZero {K : Type u} [Field K] [IsAlgClosed K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] (hX : GenusZero (X ↘ Spec (.of K))) (x : X)
    (hx : x ∉ (X ↘ Spec (.of K)).smoothLocus) :
    ∃ (C D : Scheme.{u}) (πC : C ⟶ Spec (.of K)) (πD : D ⟶ Spec (.of K)) (_ : PrestableFamily πC)
      (_ : PrestableFamily πD) (s : Spec (.of K) ⟶ C) (t : Spec (.of K) ⟶ D) (l : C ⟶ X) (r : D ⟶ X),
      GenusZero πC ∧ GenusZero πD ∧ s ≫ πC = 𝟙 _ ∧ t ≫ πD = 𝟙 _ ∧
      Set.range s ⊆ πC.smoothLocus ∧ Set.range t ⊆ πD.smoothLocus ∧
      l ≫ (X ↘ Spec (.of K)) = πC ∧ r ≫ (X ↘ Spec (.of K)) = πD ∧ IsPushout s t l r ∧
      (∀ z, (s ≫ l) z = x) ∧
      ∀ σ : Spec (.of K) ⟶ X, σ ≫ (X ↘ Spec (.of K)) = 𝟙 _ → Set.range σ ⊆ (X ↘ Spec (.of K)).smoothLocus →
        (∃ τ : Spec (.of K) ⟶ C, τ ≫ πC = 𝟙 _ ∧ Set.range τ ⊆ πC.smoothLocus ∧ τ ≫ l = σ) ∨
        ∃ τ : Spec (.of K) ⟶ D, τ ≫ πD = 𝟙 _ ∧ Set.range τ ⊆ πD.smoothLocus ∧ τ ≫ r = σ := by
  classical
  obtain ⟨m, ν, a, b, p, q, hν, hp, hq, hpt, hid, hu, hd, hconn, htree, hσ⟩ := exists_tree_of_genusZero X hX
  have : Finite {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus} :=
    (Scheme.finite_compl_smoothLocus (K := K) X
      (inferInstance : PrestableFamily (X ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne).to_subtype
  let z₀ : Spec (.of K) := IsLocalRing.closedPoint K
  have hqt : ∀ n t, (q n ≫ ν (b n)) t = n.1 := fun n t => by rw [← hid]; exact hpt n t
  have haa : ∀ n n', a n = a n' → p n = p n' → n = n' := fun n n' h h' =>
    Subtype.ext ((hpt n z₀).symm.trans ((by rw [h, h']) : (p n ≫ ν (a n)) z₀ = _) |>.trans (hpt n' z₀))
  have hbb : ∀ n n', b n = b n' → q n = q n' → n = n' := fun n n' h h' =>
    Subtype.ext ((hqt n z₀).symm.trans ((by rw [h, h']) : (q n ≫ ν (b n)) z₀ = _) |>.trans (hqt n' z₀))
  have hne : ∀ n, a n ≠ b n := by
    intro n h
    obtain ⟨c, hc⟩ := htree K (fun _ => 1)
    have h' := hc n
    rw [h, sub_self] at h'
    exact zero_ne_one h'
  have hab : ∀ n n', a n = b n' → p n ≠ q n' := fun n n' h h' => by
    have hn : n = n' :=
      Subtype.ext ((hpt n z₀).symm.trans ((by rw [h, h']) : (p n ≫ ν (a n)) z₀ = _) |>.trans (hqt n' z₀))
    subst hn
    exact hne n h
  let o : {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus} := ⟨x, hx⟩
  obtain ⟨c, hc⟩ := htree K (fun n => if n = o then 1 else 0)
  have ho : c (a o) - c (b o) = 1 := (hc o).trans (ite_eq_left rfl)
  have hc' : ∀ n, n ≠ o → c (a n) = c (b n) := fun n hn => sub_eq_zero.mp ((hc n).trans (ite_eq_right hn))
  have hcne : c (a o) ≠ c (b o) := fun h => by
    rw [h, sub_self] at ho
    exact zero_ne_one ho
  have hside := tree_sides a b o c ho hc' hconn
  obtain ⟨C, πC, hC, ι, hgC, hιC, hidC, huC, hdC, hsC⟩ := exists_subtree_curve a b p q hp hq haa hbb hab htree
    (fun i => c i = c (a o)) (fun n => n ≠ o ∧ c (a n) = c (a o))
    (fun n hn => ⟨hn.2, (hc' n hn.1).symm.trans hn.2⟩) (a o) rfl
    (fun i hi => ((hside i).resolve_right fun h => hcne (hi.symm.trans h.1)).2)
  obtain ⟨D, πD, hD, κ, hgD, hκD, hidD, huD, hdD, hsD⟩ := exists_subtree_curve a b p q hp hq haa hbb hab htree
    (fun i => c i = c (b o)) (fun n => n ≠ o ∧ c (a n) = c (b o))
    (fun n hn => ⟨hn.2, (hc' n hn.1).symm.trans hn.2⟩) (b o) rfl
    (fun i hi => ((hside i).resolve_left fun h => hcne (h.1.symm.trans hi)).2)
  obtain ⟨l, hl⟩ := hdC X (fun i _ => ν i) (fun n _ _ _ => hid n)
  obtain ⟨r, hr⟩ := hdD X (fun i _ => ν i) (fun n _ _ _ => hid n)
  refine ⟨C, D, πC, πD, hC, hD, p o ≫ ι (a o) rfl, q o ≫ κ (b o) rfl, l, r, hgC, hgD, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [Category.assoc, hιC, hp]
  · rw [Category.assoc, hκD, hq]
  · exact hsC (a o) rfl (p o) (hp o) (fun n hn h h' => hn.1 (haa o n h.symm h').symm)
      (fun n _ h => hab o n h.symm)
  · exact hsD (b o) rfl (q o) (hq o) (fun n _ h h' => hab n o h h'.symm)
      (fun n hn h h' => hn.1 (hbb o n h.symm h').symm)
  · exact huC _ _ _ fun i h => by rw [← Category.assoc, hl, hν, hιC]
  · exact huD _ _ _ fun i h => by rw [← Category.assoc, hr, hν, hκD]
  · have hB : ∀ i, c i ≠ c (a o) → c i = c (b o) := fun i h => ((hside i).resolve_left fun h' => h h'.1).1
    have hext : ∀ (Z : Scheme.{u}) (φ ψ : X ⟶ Z), l ≫ φ = l ≫ ψ → r ≫ φ = r ≫ ψ → φ = ψ := by
      intro Z φ ψ h h'
      refine hu Z φ ψ fun i => ?_
      by_cases hi : c i = c (a o)
      · rw [← hl i hi, Category.assoc, h, Category.assoc]
      · rw [← hr i (hB i hi), Category.assoc, h', Category.assoc]
    have hdesc : ∀ (Z : Scheme.{u}) (f : C ⟶ Z) (g : D ⟶ Z),
        (p o ≫ ι (a o) rfl) ≫ f = (q o ≫ κ (b o) rfl) ≫ g → ∃ φ : X ⟶ Z, l ≫ φ = f ∧ r ≫ φ = g := by
      intro Z f g h
      let F : Fin m → (projectiveLine K ⟶ Z) := fun i =>
        if hi : c i = c (a o) then ι i hi ≫ f else κ i (hB i hi) ≫ g
      have hFa : ∀ i (hi : c i = c (a o)), F i = ι i hi ≫ f := fun i hi => dite_eq_left hi
      have hFb : ∀ i (hi : c i = c (b o)), F i = κ i hi ≫ g := fun i hi =>
        dite_eq_right fun h => hcne (h.symm.trans hi)
      obtain ⟨φ, hφ⟩ := hd Z F (by
        intro n
        by_cases hn : n = o
        · subst hn
          rw [hFa _ rfl, hFb _ rfl, ← Category.assoc, h, Category.assoc]
        · by_cases hi : c (a n) = c (a o)
          · rw [hFa _ hi, hFa _ ((hc' n hn).symm.trans hi), ← Category.assoc, hidC n ⟨hn, hi⟩, Category.assoc]
          · have hi' := hB _ hi
            rw [hFb _ hi', hFb _ ((hc' n hn).symm.trans hi'), ← Category.assoc, hidD n ⟨hn, hi'⟩, Category.assoc])
      refine ⟨φ, huC _ _ _ fun i h => ?_, huD _ _ _ fun i h => ?_⟩
      · rw [← Category.assoc, hl, hφ, hFa]
      · rw [← Category.assoc, hr, hφ, hFb]
    exact ⟨⟨by rw [Category.assoc, hl, Category.assoc, hr, hid]⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun Z => (hdesc Z.pt Z.inl Z.inr Z.condition).choose)
      (fun Z => (hdesc Z.pt Z.inl Z.inr Z.condition).choose_spec.1)
      (fun Z => (hdesc Z.pt Z.inl Z.inr Z.condition).choose_spec.2)
      (fun Z φ h h' => hext _ _ _ (h.trans (hdesc Z.pt Z.inl Z.inr Z.condition).choose_spec.1.symm)
        (h'.trans (hdesc Z.pt Z.inl Z.inr Z.condition).choose_spec.2.symm))⟩⟩
  · intro z
    rw [Category.assoc, hl]
    exact hpt o z
  · intro σ h₁ h₂
    obtain ⟨i, τ, hτ, rfl⟩ := hσ σ h₁
    have hap : ∀ n, a n = i → τ ≠ p n := by
      rintro n rfl rfl
      exact n.2 (hpt n z₀ ▸ h₂ ⟨z₀, rfl⟩)
    have hbq : ∀ n, b n = i → τ ≠ q n := by
      rintro n rfl rfl
      exact n.2 (hqt n z₀ ▸ h₂ ⟨z₀, rfl⟩)
    rcases hside i with ⟨hi, -⟩ | ⟨hi, -⟩
    · exact Or.inl ⟨τ ≫ ι i hi, by rw [Category.assoc, hιC, hτ],
        hsC i hi τ hτ (fun n _ => hap n) (fun n _ => hbq n), by rw [Category.assoc, hl]⟩
    · exact Or.inr ⟨τ ≫ κ i hi, by rw [Category.assoc, hκD, hτ],
        hsD i hi τ hτ (fun n _ => hap n) (fun n _ => hbq n), by rw [Category.assoc, hr]⟩

end HodgeAtoms.Stack
