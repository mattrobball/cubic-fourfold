module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Flat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_descent
import Mathlib.Tactic.LinearCombination

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite IsLocalRing

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

namespace PoleData

variable {S Y X X' : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens}
  {r' : X' ⟶ Y} {p' : S ⟶ X'} {Um' : X'.Opens} {V : Y.Opens}

/-- The relations of the pole function on an ideal of functions vanishing along the marking form
a linear map into the target. -/
theorem exists_linearMap_relation [IsClosedImmersion p] (D : PoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (I : Ideal Γ(Y, V)) (hI : ∀ f ∈ I, (p ≫ r).app V f = 0) :
    ∃ ψ : I →ₗ[Γ(Y, V)] Γ(Y, V), ∀ f : I,
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f.1 * D.h =
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] (ψ f) := by
  have hinj : ∀ m n : Γ(Y, V), pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] m =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] n → m = n := fun m n h =>
    sub_eq_zero.mp (D.eq_zero_of_appLE_eq_zero hr _ (by rw [map_sub, h, sub_self]))
  choose c hc using fun f : I => D.exists_relation hUm hr f.1 (hI f.1 f.2)
  refine ⟨{ toFun := c, map_add' := fun f g => ?_, map_smul' := fun a f => ?_ }, hc⟩
  · apply hinj
    have e1 := hc (f + g)
    have e2 := hc f
    have e3 := hc g
    rw [Submodule.coe_add, map_add] at e1
    rw [map_add]
    linear_combination (-1 : Γ(X, r ⁻¹ᵁ V ⊓ Um)) * e1 + e2 + e3
  · apply hinj
    have e1 := hc (a • f)
    have e2 := hc f
    rw [Submodule.coe_smul, smul_eq_mul, map_mul] at e1
    simp only [RingHom.id_apply, smul_eq_mul, map_mul]
    linear_combination (-1 : Γ(X, r ⁻¹ᵁ V ⊓ Um)) * e1 +
      (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a) * e2

/-- **Relations on a basic open.** If the relations of two pole functions over `V` are related by
`s ψ₂ = w ψ₁ + c`, with `s` and `w` invertible on a basic open `D(b)`, then over `D(b)` the pole
function of the second chart can be changed so that both charts have the same linear relations. -/
theorem exists_relations_basicOpen [IsClosedImmersion p] [IsClosedImmersion p']
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] [IsAffineHom (Um'.ι ≫ r')]
    [IsProper r'] (D : PoleData r p Um V) (D' : PoleData r' p' Um' V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p')
    (hr : ∀ W : Y.Opens, IsIso (r.app W)) (hr' : ∀ W : Y.Opens, IsIso (r'.app W))
    (hpp : p ≫ r = p' ≫ r')
    (ψ₁ ψ₂ : (p ≫ r).ker.ideal ⟨V, hV⟩ →ₗ[Γ(Y, V)] Γ(Y, V))
    (hψ₁ : ∀ f : (p ≫ r).ker.ideal ⟨V, hV⟩,
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f.1 * D.h =
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] (ψ₁ f))
    (hψ₂ : ∀ f : (p ≫ r).ker.ideal ⟨V, hV⟩,
      pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] f.1 * D'.h =
        pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] (ψ₂ f))
    (s w c b : Γ(Y, V))
    (hrel : ∀ f : (p ≫ r).ker.ideal ⟨V, hV⟩, s * ψ₂ f = w * ψ₁ f + c * f.1)
    (hs : IsUnit (res[Y, Y.basicOpen_le b] s)) (hw : IsUnit (res[Y, Y.basicOpen_le b] w)) :
    ∃ (E : PoleData r p Um (Y.basicOpen b)) (E' : PoleData r' p' Um' (Y.basicOpen b)),
      ∀ f : Γ(Y, Y.basicOpen b), (p ≫ r).app (Y.basicOpen b) f = 0 →
        ∃ c₀ : Γ(Y, Y.basicOpen b),
          pb[r, Y.basicOpen b, r ⁻¹ᵁ Y.basicOpen b ⊓ Um, inf_le_left] f * E.h =
            pb[r, Y.basicOpen b, r ⁻¹ᵁ Y.basicOpen b ⊓ Um, inf_le_left] c₀ ∧
          pb[r', Y.basicOpen b, r' ⁻¹ᵁ Y.basicOpen b ⊓ Um', inf_le_left] f * E'.h =
            pb[r', Y.basicOpen b, r' ⁻¹ᵁ Y.basicOpen b ⊓ Um', inf_le_left] c₀ := by
  have hWV : Y.basicOpen b ≤ V := Y.basicOpen_le b
  have hW : IsAffineOpen (Y.basicOpen b) := hV.basicOpen b
  have hmX : r ⁻¹ᵁ Y.basicOpen b ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hWV)
  have hmX' : r' ⁻¹ᵁ Y.basicOpen b ⊓ Um' ≤ r' ⁻¹ᵁ V ⊓ Um' :=
    inf_le_inf_right Um' (r'.preimage_mono hWV)
  have : IsClosedImmersion (p' ≫ r') := hpp ▸ inferInstance
  obtain ⟨E, hE⟩ := D.exists_restrict_basicOpen b
  obtain ⟨E1, hE1⟩ := D'.exists_restrict_basicOpen b
  obtain ⟨βw, hβw⟩ := hw.exists_left_inv
  have hv : IsUnit (βw * res[Y, hWV] s) :=
    (IsUnit.of_mul_eq_one _ hβw).mul hs
  obtain ⟨E', hE'⟩ := E1.exists_change hW hUm' hr' (βw * res[Y, hWV] s)
    (-(βw * res[Y, hWV] c)) hv
  refine ⟨E, E', fun f hf => ?_⟩
  have hkerW : f ∈ (p ≫ r).ker.ideal ⟨Y.basicOpen b, hW⟩ := by
    rw [Scheme.Hom.ker_apply]
    exact hf
  rw [← (p ≫ r).ker.map_ideal (U := ⟨Y.basicOpen b, hW⟩) (V := ⟨V, hV⟩) hWV] at hkerW
  clear hf
  induction hkerW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f₁, hf₁, rfl⟩ := hx
    refine ⟨res[Y, hWV] (ψ₁ ⟨f₁, hf₁⟩), ?_, ?_⟩
    · rw [hE]
      exact relation_restrict hWV hmX D.h f₁ (ψ₁ ⟨f₁, hf₁⟩) (hψ₁ ⟨f₁, hf₁⟩)
    · have e := relation_restrict hWV hmX' D'.h f₁ (ψ₂ ⟨f₁, hf₁⟩) (hψ₂ ⟨f₁, hf₁⟩)
      have hk : βw * res[Y, hWV] s * res[Y, hWV] (ψ₂ ⟨f₁, hf₁⟩) +
          (-(βw * res[Y, hWV] c)) * res[Y, hWV] f₁ = res[Y, hWV] (ψ₁ ⟨f₁, hf₁⟩) := by
        have := congrArg (res[Y, hWV]) (hrel ⟨f₁, hf₁⟩)
        simp only [map_mul, map_add] at this
        linear_combination βw * this + (res[Y, hWV] (ψ₁ ⟨f₁, hf₁⟩)) * hβw
      have e2 : pb[r', Y.basicOpen b, r' ⁻¹ᵁ Y.basicOpen b ⊓ Um', inf_le_left]
          (res[Y, hWV] f₁) * E1.h =
          pb[r', Y.basicOpen b, r' ⁻¹ᵁ Y.basicOpen b ⊓ Um', inf_le_left]
            (res[Y, hWV] (ψ₂ ⟨f₁, hf₁⟩)) := by
        rw [hE1]
        exact e
      have aux : ∀ pf pv RD pc pψ : Γ(X', r' ⁻¹ᵁ Y.basicOpen b ⊓ Um'),
          pf * RD = pψ → pf * (pv * RD + pc) = pv * pψ + pc * pf := by
        intro pf pv RD pc pψ h
        rw [← h]
        ring
      rw [hE', ← hk]
      refine (aux _ _ _ _ _ e2).trans ?_
      simp only [map_add, map_mul]
  | zero =>
    exact ⟨0, by rw [map_zero, zero_mul], by rw [map_zero, zero_mul]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨c1, h1, h1'⟩ := ihx
    obtain ⟨c2, h2, h2'⟩ := ihy
    exact ⟨c1 + c2, by rw [map_add, map_add, add_mul, h1, h2],
      by rw [map_add, map_add, add_mul, h1', h2']⟩
  | smul a x hx ihx =>
    obtain ⟨c1, h1, h1'⟩ := ihx
    refine ⟨a * c1, ?_, ?_⟩
    · rw [smul_eq_mul, map_mul, map_mul, mul_assoc, h1]
    · rw [smul_eq_mul, map_mul, map_mul, mul_assoc, h1']

/-- **Existence at a node.** Two pole charts over `V` of contractions with the same image of the
marking, both nondegenerate relative to a flat local chart at a point of the marking, are
isomorphic over the target near that point, compatibly with the marking. -/
theorem exists_iso_of_nondegenerate [IsClosedImmersion p] [IsClosedImmersion p']
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] [IsAffineHom (Um'.ι ≫ r')]
    [IsProper r'] (D : PoleData r p Um V) (D' : PoleData r' p' Um' V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p')
    (hr : ∀ W : Y.Opens, IsIso (r.app W)) (hr' : ∀ W : Y.Opens, IsIso (r'.app W))
    (hpp : p ≫ r = p' ≫ r') (y : Y) (hyV : y ∈ V) (s₀ : S) (hs₀ : (p ≫ r) s₀ = y)
    {A' : Type u} [CommRing A'] [Algebra Γ(Y, V) A'] [IsLocalRing A']
    [Module.Flat Γ(Y, V) A']
    (hQ : (maximalIdeal A').comap (algebraMap Γ(Y, V) A') =
      (hV.primeIdealOf ⟨y, hyV⟩).asIdeal)
    (hfg : ((p ≫ r).ker.ideal ⟨V, hV⟩).FG)
    (φ₀ : ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A') →ₗ[A'] A')
    (hgen : ∀ φ : ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A') →ₗ[A'] A',
      ∃ l m : A', ∀ g, φ g = l * φ₀ g + m * (g : A'))
    (hex : ∀ l m : A', (∀ g : ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A'),
        l * φ₀ g + m * (g : A') = 0) →
      ∃ hl : l ∈ ((p ≫ r).ker.ideal ⟨V, hV⟩).map (algebraMap Γ(Y, V) A'),
        φ₀ ⟨l, hl⟩ = -m)
    (hnd : ∀ l m : A', (∀ f : (p ≫ r).ker.ideal ⟨V, hV⟩, ∃ c : Γ(Y, V),
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f.1 * D.h =
          pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c ∧
        algebraMap Γ(Y, V) A' c = l * φ₀ ⟨algebraMap Γ(Y, V) A' f.1,
          Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap Γ(Y, V) A' f.1) → IsUnit l)
    (hnd' : ∀ l m : A', (∀ f : (p ≫ r).ker.ideal ⟨V, hV⟩, ∃ c : Γ(Y, V),
        pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] f.1 * D'.h =
          pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] c ∧
        algebraMap Γ(Y, V) A' c = l * φ₀ ⟨algebraMap Γ(Y, V) A' f.1,
          Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap Γ(Y, V) A' f.1) → IsUnit l) :
    ∃ W : Y.Opens, W ≤ V ∧ IsAffineOpen W ∧ y ∈ W ∧
      ∃ e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme,
        e.hom ≫ (r' ∣_ W) = (r ∣_ W) ∧
        ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ p → a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ p' := by
  have : IsClosedImmersion (p' ≫ r') := hpp ▸ inferInstance
  have hprime : (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.IsPrime := (hV.primeIdealOf ⟨y, hyV⟩).isPrime
  have hIQ : (p ≫ r).ker.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨y, hyV⟩).asIdeal := by
    intro f hf
    rw [Scheme.Hom.ker_apply] at hf
    by_contra h
    have h1 := (mem_basicOpen_iff_notMem_prime hV y hyV f).mpr h
    rw [← hs₀] at h1
    exact notMem_basicOpen_of_app_eq_zero (p ≫ r) f hf s₀ h1
  have congr : ∀ (g g' : S ⟶ Y) (f : Γ(Y, V)), g = g' → g.app V f = 0 → g'.app V f = 0 := by
    rintro g g' f rfl h
    exact h
  obtain ⟨ψ₁, hψ₁⟩ := D.exists_linearMap_relation hUm hr ((p ≫ r).ker.ideal ⟨V, hV⟩) (fun f hf => by
    rwa [Scheme.Hom.ker_apply] at hf)
  obtain ⟨ψ₂, hψ₂⟩ := D'.exists_linearMap_relation hUm' hr' ((p ≫ r).ker.ideal ⟨V, hV⟩)
    (fun f hf => by
      rw [Scheme.Hom.ker_apply] at hf
      exact congr (p ≫ r) (p' ≫ r') f hpp hf)
  obtain ⟨s, w, c, hsQ, hwQ, hrelψ⟩ := exists_relation_of_nondegenerate
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal hQ ((p ≫ r).ker.ideal ⟨V, hV⟩) hfg hIQ φ₀ hgen hex ψ₁ ψ₂
    (fun l m hlm => hnd l m (fun f => ⟨ψ₁ f, hψ₁ f, hlm f⟩))
    (fun l m hlm => hnd' l m (fun f => ⟨ψ₂ f, hψ₂ f, hlm f⟩))
  have hyb : y ∈ Y.basicOpen (s * w) := by
    rw [mem_basicOpen_iff_notMem_prime hV y hyV]
    intro h
    exact (hprime.mem_or_mem h).elim hsQ hwQ
  have hunit : IsUnit (res[Y, Y.basicOpen_le (s * w)] (s * w)) :=
    Y.toRingedSpace.isUnit_res_basicOpen (s * w)
  rw [map_mul] at hunit
  obtain ⟨E, E', hrel⟩ := exists_relations_basicOpen D D' hV hUm hUm' hr hr' hpp ψ₁ ψ₂ hψ₁ hψ₂
    s w c (s * w) hrelψ (isUnit_of_mul_isUnit_left hunit) (isUnit_of_mul_isUnit_right hunit)
  have hW : IsAffineOpen (Y.basicOpen (s * w)) := hV.basicOpen (s * w)
  obtain ⟨e, he, hep, -⟩ := E.exists_iso_of_same_relations E' hW hUm hUm' hr hr' hpp hrel
  exact ⟨Y.basicOpen (s * w), Y.basicOpen_le _, hW, hyb, e, he, hep⟩

end PoleData

end HodgeAtoms
