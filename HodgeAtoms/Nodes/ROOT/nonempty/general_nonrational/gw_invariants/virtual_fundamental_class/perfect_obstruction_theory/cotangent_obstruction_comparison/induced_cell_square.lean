module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.induced_cells
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The base-change equation of a map `t` between models `r₁`, `r₂` of two 2-fibre products over
`a : T₁ ⟶ T₂` says that `t` is induced by the identity of `E`, the identity of `K`, and `a`. -/
theorem IsInducedCell.of_baseChange {x₁ x₂ P₁ P₂ E K T₁ T₂ : B}
    {t : x₁ ⟶ x₂} {r₁ : x₁ ⟶ P₁} {r₂ : x₂ ⟶ P₂}
    {rP₁ : P₁ ⟶ E} {πP₁ : P₁ ⟶ T₁} {rP₂ : P₂ ⟶ E} {πP₂ : P₂ ⟶ T₂}
    {f : E ⟶ K} {g₁ : T₁ ⟶ K} {g₂ : T₂ ⟶ K} {a : T₁ ⟶ T₂}
    {κ₁ : rP₁ ≫ f ≅ πP₁ ≫ g₁} {κ₂ : rP₂ ≫ f ≅ πP₂ ≫ g₂} (αg : a ≫ g₂ ≅ g₁)
    (eE : t ≫ r₂ ≫ rP₂ ≅ r₁ ≫ rP₁) (eT : t ≫ r₂ ≫ πP₂ ≅ (r₁ ≫ πP₁) ≫ a)
    (h : (whiskerRightIso eE f ≪≫ α_ r₁ rP₁ f ≪≫ whiskerLeftIso r₁ κ₁ ≪≫
        (α_ r₁ πP₁ g₁).symm).hom =
      (α_ t (r₂ ≫ rP₂) f ≪≫ whiskerLeftIso t (α_ r₂ rP₂ f) ≪≫
        whiskerLeftIso t (whiskerLeftIso r₂ κ₂) ≪≫ whiskerLeftIso t (α_ r₂ πP₂ g₂).symm ≪≫
        (α_ t (r₂ ≫ πP₂) g₂).symm ≪≫ whiskerRightIso eT g₂ ≪≫
        α_ (r₁ ≫ πP₁) a g₂ ≪≫ whiskerLeftIso (r₁ ≫ πP₁) αg).hom) :
    IsInducedCell ((α_ r₁ rP₁ f).hom ≫ r₁ ◁ κ₁.hom ≫ (α_ r₁ πP₁ g₁).inv)
      ((α_ r₂ rP₂ f).hom ≫ r₂ ◁ κ₂.hom ≫ (α_ r₂ πP₂ g₂).inv) t
      (s := 𝟙 E) (b := 𝟙 K) (i := a) ((λ_ f).hom ≫ (ρ_ f).inv) ((ρ_ g₁).hom ≫ αg.inv)
      (eE.hom ≫ (ρ_ _).inv) eT.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  rw [isInducedCell_iff]
  calc
    _ = (eE.hom ▷ f ≫ (α_ r₁ rP₁ f).hom ≫ r₁ ◁ κ₁.hom ≫ (α_ r₁ πP₁ g₁).inv) ≫
          (r₁ ≫ πP₁) ◁ αg.inv := by bicategory
    _ = 𝟙 _ ⊗≫ t ◁ (r₂ ◁ κ₂.hom) ⊗≫ eT.hom ▷ g₂ ⊗≫ (r₁ ≫ πP₁) ◁ (αg.hom ≫ αg.inv) := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The lift-square equation of `j`, from a model of `U ×_M T` with `U = M ×_N C` to a model of
`C ×_N T'`, says that `j` is induced by the projection `s : U ⟶ C`, the map `p : M ⟶ N`, and
`i : T ⟶ T'`. -/
theorem IsInducedCell.of_liftSquare {x y P Q U M N C T T' : B}
    {j : x ⟶ y} {r : x ⟶ P} {r' : y ⟶ Q} {rP : P ⟶ U} {πP : P ⟶ T} {q₁ : Q ⟶ C} {q₂ : Q ⟶ T'}
    {f : U ⟶ M} {s : U ⟶ C} {p : M ⟶ N} {q : C ⟶ N} {g : T ⟶ M} {h' : T' ⟶ N} {i : T ⟶ T'}
    {πx : x ⟶ T} {πy : y ⟶ T'}
    (κ : f ≫ p ≅ s ≫ q) (κP : rP ≫ f ≅ πP ≫ g) (κQ : q₁ ≫ q ≅ q₂ ≫ h') (γ : g ≫ p ≅ i ≫ h')
    (eπ : r ≫ πP ≅ πx) (eπ' : r' ≫ q₂ ≅ πy) (sq : πx ≫ i ≅ j ≫ πy)
    (eC : (j ≫ r') ≫ q₁ ≅ r ≫ rP ≫ s)
    (h : (α_ (j ≫ r') q₁ q ≪≫ whiskerLeftIso (j ≫ r') κQ ≪≫ (α_ (j ≫ r') q₂ h').symm).hom =
      (whiskerRightIso eC q ≪≫ α_ r (rP ≫ s) q ≪≫ whiskerLeftIso r (α_ rP s q) ≪≫
        whiskerLeftIso r (whiskerLeftIso rP κ.symm) ≪≫ whiskerLeftIso r (α_ rP f p).symm ≪≫
        whiskerLeftIso r (whiskerRightIso κP p) ≪≫ whiskerLeftIso r (α_ πP g p) ≪≫
        whiskerLeftIso r (whiskerLeftIso πP γ) ≪≫ (α_ r πP (i ≫ h')).symm ≪≫
        whiskerRightIso eπ (i ≫ h') ≪≫ (α_ πx i h').symm ≪≫ whiskerRightIso sq h' ≪≫
        whiskerRightIso (whiskerLeftIso j eπ'.symm) h' ≪≫
        whiskerRightIso (α_ j r' q₂).symm h').hom) :
    IsInducedCell ((α_ r rP f).hom ≫ r ◁ κP.hom ≫ (α_ r πP g).inv)
      ((α_ r' q₁ q).hom ≫ r' ◁ κQ.hom ≫ (α_ r' q₂ h').inv) j
      (s := s) (b := p) (i := i) κ.inv γ.hom
      ((α_ j r' q₁).inv ≫ eC.hom ≫ (α_ r rP s).inv)
      (j ◁ eπ'.hom ≫ sq.inv ≫ eπ.inv ▷ i) := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  rw [isInducedCell_iff]
  symm
  calc
    _ = (α_ j r' q₁).inv ▷ q ≫ ((α_ (j ≫ r') q₁ q).hom ≫ (j ≫ r') ◁ κQ.hom ≫
          (α_ (j ≫ r') q₂ h').inv) ≫ (α_ j r' q₂).hom ▷ h' ≫ (j ◁ eπ'.hom) ▷ h' ≫ sq.inv ▷ h' ≫
          (eπ.inv ▷ i) ▷ h' ≫ (α_ (r ≫ πP) i h').hom := by bicategory
    _ = 𝟙 _ ⊗≫ eC.hom ▷ q ⊗≫ r ◁ (rP ◁ κ.inv) ⊗≫ r ◁ (κP.hom ▷ p) ⊗≫ r ◁ (πP ◁ γ.hom) ⊗≫
          (eπ.hom ▷ i) ▷ h' ⊗≫ (sq.hom ▷ h' ≫ (j ◁ (eπ'.inv ≫ eπ'.hom)) ▷ h' ≫ sq.inv ▷ h') ≫
          (eπ.inv ▷ i) ▷ h' ≫ (α_ (r ≫ πP) i h').hom := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ eC.hom ▷ q ⊗≫ r ◁ (rP ◁ κ.inv) ⊗≫ r ◁ (κP.hom ▷ p) ⊗≫ r ◁ (πP ◁ γ.hom) ⊗≫
          (eπ.hom ▷ i) ▷ h' ⊗≫ (sq.hom ≫ sq.inv) ▷ h' ≫
          (eπ.inv ▷ i) ▷ h' ≫ (α_ (r ≫ πP) i h').hom := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ eC.hom ▷ q ⊗≫ r ◁ (rP ◁ κ.inv) ⊗≫ r ◁ (κP.hom ▷ p) ⊗≫ r ◁ (πP ◁ γ.hom) ⊗≫
          ((eπ.hom ≫ eπ.inv) ▷ i) ▷ h' ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Let `c`, `c'` be induced by maps of the bases `a`, `a'` and let `j₁`, `j₂` be induced lift maps.
If the comparison cells of the bases commute (`hγ`), then `j₁ ≫ c'` and `c ≫ j₂` have isomorphic
projections, compatibly with the square of the target. -/
theorem exists_iso_of_inducedCell_square {x₁ x₂ y₁ y₂ Q U M N C T₁ T₂ T₁' T₂' : B}
    {f : U ⟶ M} {s : U ⟶ C} {p : M ⟶ N} {q : C ⟶ N} {g₁ : T₁ ⟶ M} {g₂ : T₂ ⟶ M}
    {h₁ : T₁' ⟶ N} {h₂ : T₂' ⟶ N} {a : T₁ ⟶ T₂} {a' : T₁' ⟶ T₂'} {i₁ : T₁ ⟶ T₁'} {i₂ : T₂ ⟶ T₂'}
    (κ : f ≫ p ≅ s ≫ q) (γ₁ : g₁ ≫ p ≅ i₁ ≫ h₁) (γ₂ : g₂ ≫ p ≅ i₂ ≫ h₂)
    (αg : a ≫ g₂ ≅ g₁) (αh : a' ≫ h₂ ≅ h₁) (θ : a ≫ i₂ ≅ i₁ ≫ a')
    (hγ : αg.hom ▷ p ≫ γ₁.hom = ((α_ a g₂ p).hom ≫ a ◁ γ₂.hom ≫ (α_ a i₂ h₂).inv ≫
      θ.hom ▷ h₂ ≫ (α_ i₁ a' h₂).hom) ≫ i₁ ◁ αh.hom)
    {p₁ : x₁ ⟶ U} {π₁ : x₁ ⟶ T₁} {p₂ : x₂ ⟶ U} {π₂ : x₂ ⟶ T₂}
    {p₁' : y₁ ⟶ C} {π₁' : y₁ ⟶ T₁'} {r : y₂ ⟶ Q} {q₁ : Q ⟶ C} {q₂ : Q ⟶ T₂'}
    {c₁ : p₁ ≫ f ⟶ π₁ ≫ g₁} {c₂ : p₂ ≫ f ⟶ π₂ ≫ g₂} {d₁ : p₁' ≫ q ⟶ π₁' ≫ h₁}
    {κQ : q₁ ≫ q ⟶ q₂ ≫ h₂}
    {c : x₁ ⟶ x₂} {j₁ : x₁ ⟶ y₁} {j₂ : x₂ ⟶ y₂} {c' : y₁ ⟶ y₂}
    {μ₁ : c ≫ p₂ ⟶ p₁ ≫ 𝟙 U} {μ₂ : c ≫ π₂ ⟶ π₁ ≫ a}
    {ν₁ : j₁ ≫ p₁' ⟶ p₁ ≫ s} {ν₂ : j₁ ≫ π₁' ⟶ π₁ ≫ i₁}
    {ξ₁ : j₂ ≫ r ≫ q₁ ⟶ p₂ ≫ s} {ξ₂ : j₂ ≫ r ≫ q₂ ⟶ π₂ ≫ i₂}
    {ζ₁ : c' ≫ r ≫ q₁ ⟶ p₁' ≫ 𝟙 C} {ζ₂ : c' ≫ r ≫ q₂ ⟶ π₁' ≫ a'}
    [IsIso μ₁] [IsIso μ₂] [IsIso ν₁] [IsIso ν₂] [IsIso ξ₁] [IsIso ξ₂] [IsIso ζ₁] [IsIso ζ₂]
    (Hc : IsInducedCell c₁ c₂ c ((λ_ f).hom ≫ (ρ_ f).inv) ((ρ_ g₁).hom ≫ αg.inv) μ₁ μ₂)
    (Hj₂ : IsInducedCell c₂ ((α_ r q₁ q).hom ≫ r ◁ κQ ≫ (α_ r q₂ h₂).inv) j₂ κ.inv γ₂.hom ξ₁ ξ₂)
    (Hj₁ : IsInducedCell c₁ d₁ j₁ κ.inv γ₁.hom ν₁ ν₂)
    (Hc' : IsInducedCell d₁ ((α_ r q₁ q).hom ≫ r ◁ κQ ≫ (α_ r q₂ h₂).inv) c'
      ((λ_ q).hom ≫ (ρ_ q).inv) ((ρ_ h₁).hom ≫ αh.inv) ζ₁ ζ₂) :
    ∃ (m₁ : ((j₁ ≫ c') ≫ r) ≫ q₁ ≅ ((c ≫ j₂) ≫ r) ≫ q₁)
      (m₂ : ((j₁ ≫ c') ≫ r) ≫ q₂ ≅ ((c ≫ j₂) ≫ r) ≫ q₂),
      m₁.hom ▷ q ≫ (α_ ((c ≫ j₂) ≫ r) q₁ q).hom ≫ ((c ≫ j₂) ≫ r) ◁ κQ ≫
          (α_ ((c ≫ j₂) ≫ r) q₂ h₂).inv =
        (α_ ((j₁ ≫ c') ≫ r) q₁ q).hom ≫ ((j₁ ≫ c') ≫ r) ◁ κQ ≫
          (α_ ((j₁ ≫ c') ≫ r) q₂ h₂).inv ≫ m₂.hom ▷ h₂ := by
  have hγ' : αg.inv ▷ p ≫ (α_ a g₂ p).hom ≫ a ◁ γ₂.hom ≫ (α_ a i₂ h₂).inv ≫ θ.hom ▷ h₂ =
      γ₁.hom ≫ i₁ ◁ αh.inv ≫ (α_ i₁ a' h₂).inv := by
    calc
      _ = αg.inv ▷ p ≫ (((α_ a g₂ p).hom ≫ a ◁ γ₂.hom ≫ (α_ a i₂ h₂).inv ≫
            θ.hom ▷ h₂ ≫ (α_ i₁ a' h₂).hom) ≫ i₁ ◁ (αh.hom ≫ αh.inv)) ≫
            (α_ i₁ a' h₂).inv := by rw [Iso.hom_inv_id]; bicategory
      _ = αg.inv ▷ p ≫ (((α_ a g₂ p).hom ≫ a ◁ γ₂.hom ≫ (α_ a i₂ h₂).inv ≫
            θ.hom ▷ h₂ ≫ (α_ i₁ a' h₂).hom) ≫ i₁ ◁ αh.hom) ≫ i₁ ◁ αh.inv ≫
            (α_ i₁ a' h₂).inv := by bicategory
      _ = (αg.inv ≫ αg.hom) ▷ p ≫ γ₁.hom ≫ i₁ ◁ αh.inv ≫ (α_ i₁ a' h₂).inv := by
          rw [← hγ]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have H₁ := (Hj₁.comp Hc').change (γ₂ := κ.inv)
    (ε₂ := γ₁.hom ≫ i₁ ◁ αh.inv ≫ (α_ i₁ a' h₂).inv)
    (ρ_ s).hom (ρ_ p).hom (𝟙 _) (by bicategory) (by bicategory)
  have H₂ := (Hc.comp Hj₂).change (γ₂ := κ.inv)
    (ε₂ := γ₁.hom ≫ i₁ ◁ αh.inv ≫ (α_ i₁ a' h₂).inv)
    (λ_ s).hom (λ_ p).hom θ.hom (by bicategory) (by rw [← hγ']; bicategory)
  exact H₁.unique H₂

/-- The two lift maps `j₁`, `j₂` and the two base-change maps `c`, `c'` commute up to isomorphic
projections, compatibly with the square of the target `C ×_N T₂'`, as soon as the comparison cells
of the bases commute (`hγ`). The hypotheses are the base-change equations of `c`, `c'` and the
lift-square equations of `j₁`, `j₂`. -/
theorem exists_iso_of_liftSquares
    {x₁ x₂ y₁ y₂ P₁ P₂ Q₁ Q₂ U M N C T₁ T₂ T₁' T₂' : B}
    {f : U ⟶ M} {s : U ⟶ C} {p : M ⟶ N} {q : C ⟶ N} {g₁ : T₁ ⟶ M} {g₂ : T₂ ⟶ M}
    {h₁ : T₁' ⟶ N} {h₂ : T₂' ⟶ N} {a : T₁ ⟶ T₂} {a' : T₁' ⟶ T₂'} {i₁ : T₁ ⟶ T₁'} {i₂ : T₂ ⟶ T₂'}
    (κ : f ≫ p ≅ s ≫ q) (γ₁ : g₁ ≫ p ≅ i₁ ≫ h₁) (γ₂ : g₂ ≫ p ≅ i₂ ≫ h₂)
    (αg : a ≫ g₂ ≅ g₁) (αh : a' ≫ h₂ ≅ h₁) (θ : a ≫ i₂ ≅ i₁ ≫ a')
    (hγ : (whiskerRightIso αg p ≪≫ γ₁).hom = (α_ a g₂ p ≪≫ whiskerLeftIso a γ₂ ≪≫
      (α_ a i₂ h₂).symm ≪≫ whiskerRightIso θ h₂ ≪≫ α_ i₁ a' h₂ ≪≫ whiskerLeftIso i₁ αh).hom)
    {rP₁ : P₁ ⟶ U} {πP₁ : P₁ ⟶ T₁} {rP₂ : P₂ ⟶ U} {πP₂ : P₂ ⟶ T₂}
    {q₁ : Q₁ ⟶ C} {t₁ : Q₁ ⟶ T₁'} {q₂ : Q₂ ⟶ C} {t₂ : Q₂ ⟶ T₂'}
    (κP₁ : rP₁ ≫ f ≅ πP₁ ≫ g₁) (κP₂ : rP₂ ≫ f ≅ πP₂ ≫ g₂)
    (κQ₁ : q₁ ≫ q ≅ t₁ ≫ h₁) (κQ₂ : q₂ ≫ q ≅ t₂ ≫ h₂)
    {r₁ : x₁ ⟶ P₁} {r₂ : x₂ ⟶ P₂} {r₁' : y₁ ⟶ Q₁} {r₂' : y₂ ⟶ Q₂}
    {πx₁ : x₁ ⟶ T₁} {πx₂ : x₂ ⟶ T₂} {πy₁ : y₁ ⟶ T₁'} {πy₂ : y₂ ⟶ T₂'}
    {c : x₁ ⟶ x₂} {j₁ : x₁ ⟶ y₁} {j₂ : x₂ ⟶ y₂} {c' : y₁ ⟶ y₂}
    (eE : c ≫ r₂ ≫ rP₂ ≅ r₁ ≫ rP₁) (eT : c ≫ r₂ ≫ πP₂ ≅ (r₁ ≫ πP₁) ≫ a)
    (hc : (whiskerRightIso eE f ≪≫ α_ r₁ rP₁ f ≪≫ whiskerLeftIso r₁ κP₁ ≪≫
        (α_ r₁ πP₁ g₁).symm).hom =
      (α_ c (r₂ ≫ rP₂) f ≪≫ whiskerLeftIso c (α_ r₂ rP₂ f) ≪≫
        whiskerLeftIso c (whiskerLeftIso r₂ κP₂) ≪≫ whiskerLeftIso c (α_ r₂ πP₂ g₂).symm ≪≫
        (α_ c (r₂ ≫ πP₂) g₂).symm ≪≫ whiskerRightIso eT g₂ ≪≫
        α_ (r₁ ≫ πP₁) a g₂ ≪≫ whiskerLeftIso (r₁ ≫ πP₁) αg).hom)
    (eE' : c' ≫ r₂' ≫ q₂ ≅ r₁' ≫ q₁) (eT' : c' ≫ r₂' ≫ t₂ ≅ (r₁' ≫ t₁) ≫ a')
    (hc' : (whiskerRightIso eE' q ≪≫ α_ r₁' q₁ q ≪≫ whiskerLeftIso r₁' κQ₁ ≪≫
        (α_ r₁' t₁ h₁).symm).hom =
      (α_ c' (r₂' ≫ q₂) q ≪≫ whiskerLeftIso c' (α_ r₂' q₂ q) ≪≫
        whiskerLeftIso c' (whiskerLeftIso r₂' κQ₂) ≪≫ whiskerLeftIso c' (α_ r₂' t₂ h₂).symm ≪≫
        (α_ c' (r₂' ≫ t₂) h₂).symm ≪≫ whiskerRightIso eT' h₂ ≪≫
        α_ (r₁' ≫ t₁) a' h₂ ≪≫ whiskerLeftIso (r₁' ≫ t₁) αh).hom)
    (eπ₁ : r₁ ≫ πP₁ ≅ πx₁) (eπ₁' : r₁' ≫ t₁ ≅ πy₁) (sq₁ : πx₁ ≫ i₁ ≅ j₁ ≫ πy₁)
    (eC₁ : (j₁ ≫ r₁') ≫ q₁ ≅ r₁ ≫ rP₁ ≫ s)
    (hj₁ : (α_ (j₁ ≫ r₁') q₁ q ≪≫ whiskerLeftIso (j₁ ≫ r₁') κQ₁ ≪≫
        (α_ (j₁ ≫ r₁') t₁ h₁).symm).hom =
      (whiskerRightIso eC₁ q ≪≫ α_ r₁ (rP₁ ≫ s) q ≪≫ whiskerLeftIso r₁ (α_ rP₁ s q) ≪≫
        whiskerLeftIso r₁ (whiskerLeftIso rP₁ κ.symm) ≪≫ whiskerLeftIso r₁ (α_ rP₁ f p).symm ≪≫
        whiskerLeftIso r₁ (whiskerRightIso κP₁ p) ≪≫ whiskerLeftIso r₁ (α_ πP₁ g₁ p) ≪≫
        whiskerLeftIso r₁ (whiskerLeftIso πP₁ γ₁) ≪≫ (α_ r₁ πP₁ (i₁ ≫ h₁)).symm ≪≫
        whiskerRightIso eπ₁ (i₁ ≫ h₁) ≪≫ (α_ πx₁ i₁ h₁).symm ≪≫ whiskerRightIso sq₁ h₁ ≪≫
        whiskerRightIso (whiskerLeftIso j₁ eπ₁'.symm) h₁ ≪≫
        whiskerRightIso (α_ j₁ r₁' t₁).symm h₁).hom)
    (eπ₂ : r₂ ≫ πP₂ ≅ πx₂) (eπ₂' : r₂' ≫ t₂ ≅ πy₂) (sq₂ : πx₂ ≫ i₂ ≅ j₂ ≫ πy₂)
    (eC₂ : (j₂ ≫ r₂') ≫ q₂ ≅ r₂ ≫ rP₂ ≫ s)
    (hj₂ : (α_ (j₂ ≫ r₂') q₂ q ≪≫ whiskerLeftIso (j₂ ≫ r₂') κQ₂ ≪≫
        (α_ (j₂ ≫ r₂') t₂ h₂).symm).hom =
      (whiskerRightIso eC₂ q ≪≫ α_ r₂ (rP₂ ≫ s) q ≪≫ whiskerLeftIso r₂ (α_ rP₂ s q) ≪≫
        whiskerLeftIso r₂ (whiskerLeftIso rP₂ κ.symm) ≪≫ whiskerLeftIso r₂ (α_ rP₂ f p).symm ≪≫
        whiskerLeftIso r₂ (whiskerRightIso κP₂ p) ≪≫ whiskerLeftIso r₂ (α_ πP₂ g₂ p) ≪≫
        whiskerLeftIso r₂ (whiskerLeftIso πP₂ γ₂) ≪≫ (α_ r₂ πP₂ (i₂ ≫ h₂)).symm ≪≫
        whiskerRightIso eπ₂ (i₂ ≫ h₂) ≪≫ (α_ πx₂ i₂ h₂).symm ≪≫ whiskerRightIso sq₂ h₂ ≪≫
        whiskerRightIso (whiskerLeftIso j₂ eπ₂'.symm) h₂ ≪≫
        whiskerRightIso (α_ j₂ r₂' t₂).symm h₂).hom) :
    ∃ (m₁ : ((j₁ ≫ c') ≫ r₂') ≫ q₂ ≅ ((c ≫ j₂) ≫ r₂') ≫ q₂)
      (m₂ : ((j₁ ≫ c') ≫ r₂') ≫ t₂ ≅ ((c ≫ j₂) ≫ r₂') ≫ t₂),
      m₁.hom ▷ q ≫ (α_ ((c ≫ j₂) ≫ r₂') q₂ q).hom ≫ ((c ≫ j₂) ≫ r₂') ◁ κQ₂.hom ≫
          (α_ ((c ≫ j₂) ≫ r₂') t₂ h₂).inv =
        (α_ ((j₁ ≫ c') ≫ r₂') q₂ q).hom ≫ ((j₁ ≫ c') ≫ r₂') ◁ κQ₂.hom ≫
          (α_ ((j₁ ≫ c') ≫ r₂') t₂ h₂).inv ≫ m₂.hom ▷ h₂ :=
  exists_iso_of_inducedCell_square κ γ₁ γ₂ αg αh θ (by simpa using hγ)
    (IsInducedCell.of_baseChange αg eE eT hc)
    (IsInducedCell.of_liftSquare κ κP₂ κQ₂ γ₂ eπ₂ eπ₂' sq₂ eC₂ hj₂)
    (IsInducedCell.of_liftSquare κ κP₁ κQ₁ γ₁ eπ₁ eπ₁' sq₁ eC₁ hj₁)
    (IsInducedCell.of_baseChange αh eE' eT' hc')

end HodgeAtoms.Stack
