module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.polynomial_variable
import Mathlib.Tactic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite MvPolynomial

universe v u w t

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {K : Type t} [CommRing K]

/-- Substituting `X_h + Y_h` commutes with renaming the variables. -/
theorem aeval_add_rename {X Y : Type w} (f : X → Y) (P : MvPolynomial X K) :
    aeval (fun h : Y => (MvPolynomial.X (Sum.inl h) + MvPolynomial.X (Sum.inr h) :
        MvPolynomial (Y ⊕ Y) K)) (rename f P) =
      rename (Sum.map f f) (aeval (fun h : X => (MvPolynomial.X (Sum.inl h) +
        MvPolynomial.X (Sum.inr h) : MvPolynomial (X ⊕ X) K)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; simp

/-- Substituting `X_h Y_h` commutes with renaming the variables. -/
theorem aeval_mul_rename {X Y : Type w} (f : X → Y) (P : MvPolynomial X K) :
    aeval (fun h : Y => (MvPolynomial.X (Sum.inl h) * MvPolynomial.X (Sum.inr h) :
        MvPolynomial (Y ⊕ Y) K)) (rename f P) =
      rename (Sum.map f f) (aeval (fun h : X => (MvPolynomial.X (Sum.inl h) *
        MvPolynomial.X (Sum.inr h) : MvPolynomial (X ⊕ X) K)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; simp

/-- Two sections of a separated presheaf of sets with the same image in a presheaf of rings, to
which its free ring maps locally injectively, are equal. -/
theorem eq_of_free_variable_eq [Nontrivial K]
    (H : Cᵒᵖ ⥤ Type w) (hH : Presieve.IsSeparated J H) (L : Cᵒᵖ ⥤ CommRingCat.{w})
    (u : ∀ B : C, MvPolynomial (H.obj (op B)) K →+* L.obj (op B))
    (hinj : ∀ (B : C) (P Q : MvPolynomial (H.obj (op B)) K), u B P = u B Q →
      ∃ S ∈ J B, ∀ ⦃Z : C⦄ (g : Z ⟶ B), S g → rename (H.map g.op) P = rename (H.map g.op) Q)
    {B : C} {h h' : H.obj (op B)}
    (e : u B (MvPolynomial.X h) = u B (MvPolynomial.X h')) : h = h' := by
  obtain ⟨S, hS, hloc⟩ := hinj B _ _ e
  refine (hH S hS).ext fun Z g hg => ?_
  have h1 := hloc g hg
  rw [rename_X, rename_X] at h1
  exact MvPolynomial.X_injective h1

/-- Let `H` be a sheaf of sets, and let `L` be a separated presheaf of rings that is locally the
free ring on `H`. A section of `L` that is additive, multiplicative and unital in the variables is
the variable of a section of `H`. -/
theorem exists_point_of_equations [IsDomain K] [CharZero K]
    (H : Cᵒᵖ ⥤ Type w) (hH : Presieve.IsSheaf J H) (L L₂ : Cᵒᵖ ⥤ CommRingCat.{w})
    (hL : Presieve.IsSeparated J (L ⋙ forget CommRingCat.{w}))
    (u : ∀ B : C, MvPolynomial (H.obj (op B)) K →+* L.obj (op B))
    (hu : ∀ ⦃Z B : C⦄ (g : Z ⟶ B) (P), (L.map g.op).hom (u B P) = u Z (rename (H.map g.op) P))
    (u₂ : ∀ B : C, MvPolynomial (H.obj (op B) ⊕ H.obj (op B)) K →+* L₂.obj (op B))
    (hsurj : ∀ (B : C) (x : L.obj (op B)), ∃ S ∈ J B, ∀ ⦃Z : C⦄ (g : Z ⟶ B), S g →
      ∃ P, u Z P = (L.map g.op).hom x)
    (hinj : ∀ (B : C) (P Q : MvPolynomial (H.obj (op B)) K), u B P = u B Q →
      ∃ S ∈ J B, ∀ ⦃Z : C⦄ (g : Z ⟶ B), S g → rename (H.map g.op) P = rename (H.map g.op) Q)
    (hinj₂ : ∀ (B : C) (P Q : MvPolynomial (H.obj (op B) ⊕ H.obj (op B)) K), u₂ B P = u₂ B Q →
      ∃ S ∈ J B, ∀ ⦃Z : C⦄ (g : Z ⟶ B), S g →
        rename (Sum.map (H.map g.op) (H.map g.op)) P =
          rename (Sum.map (H.map g.op) (H.map g.op)) Q)
    (A M I₁ I₂ : L ⟶ L₂) (O : L ⟶ L)
    (hA : ∀ (B : C) (P), (A.app (op B)).hom (u B P) = u₂ B (aeval (fun h =>
      (MvPolynomial.X (Sum.inl h) + MvPolynomial.X (Sum.inr h) : MvPolynomial _ K)) P))
    (hM : ∀ (B : C) (P), (M.app (op B)).hom (u B P) = u₂ B (aeval (fun h =>
      (MvPolynomial.X (Sum.inl h) * MvPolynomial.X (Sum.inr h) : MvPolynomial _ K)) P))
    (hI₁ : ∀ (B : C) (P), (I₁.app (op B)).hom (u B P) = u₂ B (rename Sum.inl P))
    (hI₂ : ∀ (B : C) (P), (I₂.app (op B)).hom (u B P) = u₂ B (rename Sum.inr P))
    (hO : ∀ (B : C) (P), (O.app (op B)).hom (u B P) =
      u B (aeval (fun _ => (1 : MvPolynomial _ K)) P))
    (V : C) (e : L.obj (op V))
    (eA : (A.app (op V)).hom e = (I₁.app (op V)).hom e + (I₂.app (op V)).hom e)
    (eM : (M.app (op V)).hom e = (I₁.app (op V)).hom e * (I₂.app (op V)).hom e)
    (eO : (O.app (op V)).hom e = 1) :
    ∃ h : H.obj (op V), u V (MvPolynomial.X h) = e := by
  -- the arrows over which `e` is a variable form a sieve
  let S : Sieve V :=
    { arrows := fun Z g => ∃ h : H.obj (op Z), u Z (MvPolynomial.X h) = (L.map g.op).hom e
      downward_closed := by
        rintro Y Z f ⟨h, hh⟩ g
        refine ⟨H.map g.op h, ?_⟩
        have h1 := hu g (MvPolynomial.X h)
        rw [rename_X, hh] at h1
        rw [← h1, op_comp, L.map_comp]
        rfl }
  have hS : S ∈ J V := by
    obtain ⟨T, hT, hloc⟩ := hsurj V e
    refine J.transitive hT S fun Z g hg => ?_
    obtain ⟨P, hP⟩ := hloc g hg
    have nat : ∀ (G : L ⟶ L₂), (G.app (op Z)).hom (u Z P) =
        (L₂.map g.op).hom ((G.app (op V)).hom e) := by
      intro G
      rw [hP]
      exact congrArg (fun k => k.hom e) (G.naturality g.op)
    have natO : (O.app (op Z)).hom (u Z P) = (L.map g.op).hom ((O.app (op V)).hom e) := by
      rw [hP]
      exact congrArg (fun k => k.hom e) (O.naturality g.op)
    have pA := nat A
    rw [eA, map_add, ← nat I₁, ← nat I₂, hA, hI₁, hI₂, ← map_add] at pA
    have pM := nat M
    rw [eM, map_mul, ← nat I₁, ← nat I₂, hM, hI₁, hI₂, ← map_mul] at pM
    have pO := natO
    rw [eO, map_one, hO, ← map_one (u Z)] at pO
    obtain ⟨S₁, hS₁, h₁⟩ := hinj₂ Z _ _ pA
    obtain ⟨S₂, hS₂, h₂⟩ := hinj₂ Z _ _ pM
    obtain ⟨S₃, hS₃, h₃⟩ := hinj Z _ _ pO
    refine J.superset_covering ?_ (J.intersection_covering hS₁ (J.intersection_covering hS₂ hS₃))
    rintro Y k ⟨k₁, k₂, k₃⟩
    have q₁ := h₁ k k₁
    have q₂ := h₂ k k₂
    have q₃ := h₃ k k₃
    rw [← aeval_add_rename, map_add, rename_rename, rename_rename] at q₁
    rw [← aeval_mul_rename, map_mul, rename_rename, rename_rename] at q₂
    have r₁ : (Sum.map (H.map k.op) (H.map k.op)) ∘ Sum.inl = Sum.inl ∘ H.map k.op := rfl
    have r₂ : (Sum.map (H.map k.op) (H.map k.op)) ∘ Sum.inr = Sum.inr ∘ H.map k.op := rfl
    rw [r₁, r₂, ← rename_rename, ← rename_rename] at q₁ q₂
    have q₃' : aeval (fun _ => (1 : MvPolynomial (H.obj (op Y)) K)) (rename (H.map k.op) P) = 1 := by
      rw [aeval_rename]
      have := comp_aeval_apply (rename (H.map k.op) : MvPolynomial _ K →ₐ[K] MvPolynomial _ K) P
        (f := fun _ => (1 : MvPolynomial (H.obj (op Z)) K))
      rw [q₃, map_one] at this
      simpa [Function.comp_def] using this.symm
    obtain ⟨h, hh⟩ := exists_eq_X_of_additive_of_multiplicative _ q₁ q₂ q₃'
    refine ⟨h, ?_⟩
    rw [← hh, ← hu, hP, op_comp, L.map_comp]
    rfl
  -- the local sections of `H` glue
  have huniq : ∀ {B : C} {h h' : H.obj (op B)}, u B (MvPolynomial.X h) = u B (MvPolynomial.X h') →
      h = h' := fun e' => eq_of_free_variable_eq J H hH.isSeparated L u hinj e'
  choose x hx using fun (Z : C) (g : Z ⟶ V) (hg : S g) => hg
  let fam : Presieve.FamilyOfElements H S.arrows := fun Z g hg => x Z g hg
  have hfam : fam.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z f g hf
    refine huniq ?_
    have h1 := hu g (MvPolynomial.X (x Y f hf))
    rw [rename_X, hx] at h1
    refine (hx Z (g ≫ f) (S.downward_closed hf g)).trans (Eq.trans ?_ h1)
    rw [op_comp, L.map_comp]
    rfl
  refine ⟨(hH S hS).amalgamate fam hfam, ?_⟩
  refine (hL S hS).ext fun Z g hg => ?_
  have h1 := hu g (MvPolynomial.X ((hH S hS).amalgamate fam hfam))
  rw [rename_X, (hH S hS).valid_glue hfam g hg] at h1
  exact h1.trans (hx Z g hg)

end HodgeAtoms.Stack
