module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions
import TauCeti.AlgebraicGeometry.Scheme.Opens
import StacksFrontier.AlgebraicGeometry.DiagonalConormal.Retraction

/-!
# Semi-invariant functions on opens

Functions on opens of a scheme with an action of the rank-one torus that the translation by `u`
multiplies by `u ^ d`: restriction, nonvanishing loci and invariant ratios.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

/-- Agreement on a section passes to composites. -/
theorem SectionsAgree.precomp {P P' X : Scheme} {a b : P ⟶ X} {a' b' : P' ⟶ X}
    (g : P' ⟶ P) (ha : a' = g ≫ a) (hb : b' = g ≫ b) {O : X.Opens} {s : Γ(X, O)}
    (hs : SectionsAgree a b s) : SectionsAgree a' b' s := by
  have h := hs.appLE (𝟙 X) g ((Category.comp_id a').trans ha) ((Category.comp_id b').trans hb)
    (O' := O) le_rfl
  have h1 : ∀ hO : O ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ O, (𝟙 X : X ⟶ X).appLE O O hO s = s := by
    intro hO
    refine (ConcreteCategory.congr_hom
      (Stacks.DiagonalConormal.id_appLE O O hO le_rfl) s).trans ?_
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (.op O)) s
  exact Eq.mp (congrArg (SectionsAgree a' b') (h1 _)) h

/-- Multiplication by a function under an endomorphism passes to smaller opens. -/
theorem appLE_restrict {X : Scheme} (e : X ⟶ X) {V V' : X.Opens} (h : V' ≤ V)
    (hV : V ≤ e ⁻¹ᵁ V) (hV' : V' ≤ e ⁻¹ᵁ V') (w : Γ(X, ⊤)) {m : Γ(X, V)}
    (hm : e.appLE V V hV m = X.presheaf.map (homOfLE le_top).op w * m) :
    e.appLE V' V' hV' (X.presheaf.map (homOfLE h).op m) =
      X.presheaf.map (homOfLE le_top).op w * X.presheaf.map (homOfLE h).op m := by
  have h1 : X.presheaf.map (homOfLE h).op ≫ e.appLE V' V' hV' =
      e.appLE V V hV ≫ X.presheaf.map (homOfLE h).op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := ConcreteCategory.congr_hom h1 m
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hm, map_mul,
    ← ConcreteCategory.comp_apply (X.presheaf.map (homOfLE le_top).op), ← Functor.map_comp] at h2
  exact h2

/-- If an endomorphism multiplies `h` by a unit, it maps the nonvanishing locus of `h` into
itself. -/
private theorem basicOpen_le_preimage {X : Scheme} (e : X ⟶ X) {V : X.Opens}
    (hV : V ≤ e ⁻¹ᵁ V) {w h : Γ(X, V)} (hw : IsUnit w) (hh : e.appLE V V hV h = w * h) :
    X.basicOpen h ≤ e ⁻¹ᵁ X.basicOpen h := by
  intro z hz
  have h1 : z ∈ X.basicOpen (e.appLE V V hV h) := by
    rw [hh, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hw]
    exact ⟨X.basicOpen_le h hz, hz⟩
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res] at h1
  rw [Scheme.preimage_basicOpen]
  exact h1.2

/-- If an endomorphism multiplies `m` and `n = s m` by the same unit and `m` is a unit, then it
fixes `s`. -/
private theorem appLE_eq_of_mul_eq {X : Scheme} (e : X ⟶ X) {O : X.Opens} (hO : O ≤ e ⁻¹ᵁ O)
    {w m n s : Γ(X, O)} (hw : IsUnit w) (hmu : IsUnit m) (hm : e.appLE O O hO m = w * m)
    (hn : e.appLE O O hO n = w * n) (hs : s * m = n) : e.appLE O O hO s = s := by
  have h1 := congrArg (e.appLE O O hO) hs
  rw [map_mul, hm, hn, ← hs] at h1
  refine (hw.mul hmu).mul_right_cancel ?_
  rw [h1]
  ring

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

variable {X : Scheme} (x : X ⟶ Spec (CommRingCat.of K))

omit [IsAlgClosed K] in
/-- The constant functions given by the units of the base field are units. -/
private theorem isUnit_const (c : Kˣ) (O : X.Opens) :
    IsUnit (X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (x.appTop (read (c : K)))) :=
  ((c.isUnit.map (read).hom).map x.appTop.hom).map (X.presheaf.map (homOfLE le_top).op).hom

omit [IsAlgClosed K] in
/-- Powers of constant functions are the constant functions of the powers. -/
private theorem const_pow (c : Kˣ) (n : ℕ) (O : X.Opens) :
    X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (x.appTop (read (c : K))) ^ n =
      X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (x.appTop (read ((c ^ n : Kˣ) : K))) := by
  rw [Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
  congr 2
  exact (map_pow (read).hom _ _).symm

variable [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]

omit [IsAlgClosed K] in
/-- The nonvanishing locus of a function that every translation by `u` multiplies by `u ^ d` is
stable under translations. -/
theorem basicOpen_le_preimage_translation {V : X.Opens}
    (hV : ∀ u : Kˣ, V ≤ (translation x u).hom.left ⁻¹ᵁ V) {d : ℤ} {h : Γ(X, V)}
    (hh : ∀ u : Kˣ, (translation x u).hom.left.appLE V V (hV u) h =
      X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d : Kˣ) : K))) * h) (u : Kˣ) :
    X.basicOpen h ≤ (translation x u).hom.left ⁻¹ᵁ X.basicOpen h :=
  basicOpen_le_preimage _ (hV u) (isUnit_const x _ _) (hh u)

/-- Let `h₁` and `h₂` be functions on opens `V₁` and `V₂` that the translation by `u` multiplies
by `u ^ d₁` and `u ^ d₂`, where `d₁` and `d₂` are nonzero of the same sign. Over a stable open `O`
of `V₂` on which `h₁` is invertible, the ratio of `h₂ ^ |d₁|` by `h₁ ^ |d₂|` is an invariant
function. -/
theorem exists_invariant_ratio [LocallyOfFiniteType x] [IsReduced X] {V₁ V₂ : X.Opens}
    (hV₁ : ∀ u : Kˣ, V₁ ≤ (translation x u).hom.left ⁻¹ᵁ V₁)
    (hV₂ : ∀ u : Kˣ, V₂ ≤ (translation x u).hom.left ⁻¹ᵁ V₂) {d₁ d₂ : ℤ} (hd : 0 < d₁ * d₂)
    {h₁ : Γ(X, V₁)} {h₂ : Γ(X, V₂)}
    (hh₁ : ∀ u : Kˣ, (translation x u).hom.left.appLE V₁ V₁ (hV₁ u) h₁ =
      X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d₁ : Kˣ) : K))) * h₁)
    (hh₂ : ∀ u : Kˣ, (translation x u).hom.left.appLE V₂ V₂ (hV₂ u) h₂ =
      X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d₂ : Kˣ) : K))) * h₂)
    {O : X.Opens} (hO₁ : O ≤ X.basicOpen h₁) (hO₂ : O ≤ V₂)
    (hO : ∀ u : Kˣ, O ≤ (translation x u).hom.left ⁻¹ᵁ O) :
    ∃ s : Γ(X, O), s * X.presheaf.map (homOfLE (hO₁.trans (X.basicOpen_le h₁))).op h₁ ^ d₂.natAbs =
        X.presheaf.map (homOfLE hO₂).op h₂ ^ d₁.natAbs ∧
      X.basicOpen s = O ⊓ X.basicOpen h₂ ∧
      SectionsAgree (γ[𝐆, Over.mk x]).left (snd 𝐆 (Over.mk x)).left s := by
  let a := X.presheaf.map (homOfLE (hO₁.trans (X.basicOpen_le h₁))).op h₁
  let b := X.presheaf.map (homOfLE hO₂).op h₂
  have hd₁ : d₁.natAbs ≠ 0 := by
    rintro h
    rw [Int.natAbs_eq_zero.mp h, zero_mul] at hd
    exact lt_irrefl _ hd
  have ha : IsUnit a := Scheme.isUnit_res_of_le_basicOpen X h₁ hO₁
  obtain ⟨a', ha'⟩ := ha.pow d₂.natAbs
  have hs : (b ^ d₁.natAbs * ((a'⁻¹ : Γ(X, O)ˣ) : Γ(X, O))) * a ^ d₂.natAbs = b ^ d₁.natAbs := by
    rw [← ha', mul_assoc, Units.inv_mul, mul_one]
  refine ⟨b ^ d₁.natAbs * ((a'⁻¹ : Γ(X, O)ˣ) : Γ(X, O)), hs, ?_, ?_⟩
  · rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (a'⁻¹).isUnit,
      X.basicOpen_pow _ (Nat.pos_of_ne_zero hd₁), Scheme.basicOpen_res]
    exact inf_eq_left.mpr inf_le_left
  · refine sectionsAgree_of_translation x _ hO fun u => ?_
    have h1 := appLE_restrict _ (hO₁.trans (X.basicOpen_le h₁)) (hV₁ u) (hO u) _ (hh₁ u)
    have h2 := appLE_restrict _ hO₂ (hV₂ u) (hO u) _ (hh₂ u)
    have h3 : (u ^ d₁) ^ d₂.natAbs = (u ^ d₂) ^ d₁.natAbs := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      congr 1
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hd with h | h
      · rw [Int.natAbs_of_nonneg h.1.le, Int.natAbs_of_nonneg h.2.le, mul_comm]
      · rw [Int.ofNat_natAbs_of_nonpos h.1.le, Int.ofNat_natAbs_of_nonpos h.2.le]
        ring
    refine appLE_eq_of_mul_eq _ (hO u) (isUnit_const x ((u ^ d₁) ^ d₂.natAbs) O)
      (ha.pow d₂.natAbs) ?_ ?_ hs
    · rw [map_pow, h1, mul_pow, const_pow]
    · rw [map_pow, h2, mul_pow, const_pow, h3]

end HodgeAtoms
