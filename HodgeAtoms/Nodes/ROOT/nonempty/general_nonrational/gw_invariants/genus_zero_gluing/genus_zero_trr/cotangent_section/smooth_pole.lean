module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_radical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.geometric_radical
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
open CategoryTheory.Pseudofunctor (CoGrothendieck)

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- On a smooth family space with smooth total space and at most one node in
each geometric fibre, the pole value defines the reduced separating locus. -/
theorem crossVanishing_of_smooth_total
    {s : ℕ} {B Q : Scheme.{0}} (P : PointedPrestableFamily B (s + 3))
    (gen : GenusZero P.toBase) (b : B ⟶ S₀) [Smooth b]
    (c : P.total ⟶ S₀) [Smooth c] (l : Q ⟶ B) [AlgebraicGeometry.IsClosedImmersion l]
    [IsReduced Q]
    (geo : ∀ (K : Type) [Field K] [IsAlgClosed K] (r : Spec (.of K) ⟶ B),
      ∃ (F : PointedPrestableFamily (Spec (.of K)) (s + 3)) (φ : F.total ⟶ P.total),
        IsPullback φ F.toBase P.toBase r ∧ (∀ i, F.marking i ≫ φ = r ≫ P.marking i) ∧
        (∀ x y : F.total, x ∉ F.toBase.smoothLocus → y ∉ F.toBase.smoothLocus → x = y) ∧
        ((∃ z : Spec (.of K) ⟶ Q, z ≫ l = r) ↔ crossVanishing F))
    {T : Scheme.{0}} (r : T ⟶ B) (F : PointedPrestableFamily T (s + 3))
    (φ : F.total ⟶ P.total) (sq : IsPullback φ F.toBase P.toBase r)
    (mark : ∀ i, F.marking i ≫ φ = r ≫ P.marking i) :
    (∃ z : T ⟶ Q, z ≫ l = r) ↔ crossVanishing F := by
  have h20 : (2 : Fin (s + 3)) ≠ 0 := by
    intro h
    have hh : 2 % (s + 3) = 0 % (s + 3) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hh
    contradiction
  have h10 : (1 : Fin (s + 3)) ≠ 0 := one_ne_zero
  have vanish {L : Scheme.{0}} {D : PointedPrestableFamily L (s + 3)}
      (hg : GenusZero D.toBase) (hz : crossVanishing D) {V : L.Opens} (G : NormalPole D 0 1 V) :
      G.at h20 = 0 := by
    refine function_eq_of_local _ _ fun u hu => ?_
    obtain ⟨C, hc, H, hh⟩ := (crossVanishing_iff D h20).mp hz u
    obtain ⟨N, _, hd, ε, hu', _, _, _, eq⟩ := H.exists_unit hg h10 G hc hu
    refine ⟨N, hd, hu', ?_⟩
    rw [map_zero]
    have hz := eq h20
    rw [hh, map_zero, mul_zero] at hz
    exact hz
  have localEq (U : B.affineOpens) (G : NormalPole P 0 1 U) :
      l.ker.ideal U = Ideal.span {G.at h20} := by
    have red := crossPole_isRadical P gen b c (fun K _ _ g => by
      obtain ⟨D, ψ, cart, hm, one, -⟩ := geo K g
      exact ⟨D, ψ, cart, hm, one⟩) U G h20
    refine (ideal_eq_radical_of_geometric_test l U (G.at h20) ?_).trans red.radical
    intro K _ _ g hg
    obtain ⟨D, ψ, cart, hm, _, test⟩ := geo K g
    obtain ⟨H, -, -, -, ha⟩ := NormalPole.exists_baseChange (P := P) (P' := D) cart hm G hg
    rw [test, ← ha h20]
    exact ⟨fun hz => vanish (GenusZero.of_isPullback cart gen) hz H,
      fun h => (crossVanishing_iff D h20).mpr fun _ => ⟨⊤, trivial, H, h⟩⟩
  have aff (t : T) : ∃ U : B.affineOpens, r t ∈ U.val ∧ Nonempty (NormalPole P 0 1 U) := by
    obtain ⟨V, hv, ht, -, D, -⟩ := exists_weakPoleData_le P 0 gen (B := ⊤) (s := r t)
      trivial (N := ⊤) trivial
    obtain ⟨G, -⟩ := exists_normalPole_of_weakPoleData P h10 D
    exact ⟨⟨V,hv⟩, ht, ⟨G⟩⟩
  constructor
  · rintro ⟨z, hz⟩
    have he : l.ker ≤ r.ker := hz ▸ Scheme.Hom.le_ker_comp z l
    apply (crossVanishing_iff F h20).mpr
    intro t
    obtain ⟨U, ht, ⟨G⟩⟩ := aff t
    obtain ⟨H, -, -, -, ha⟩ := NormalPole.exists_baseChange (P := P) (P' := F)
      sq mark G (B' := r ⁻¹ᵁ U.val) le_rfl
    refine ⟨_, ht, H, (ha h20).trans ?_⟩
    have h := l.ker.ideal_le_ker_appLE he U (V := r ⁻¹ᵁ U.val) le_rfl
    rw [localEq U G, Ideal.span_singleton_le_iff_mem] at h
    exact h
  · intro hz
    have he : l.ker ≤ r.ker := by
      refine l.ker.le_ker_of_forall_exists r fun t => ?_
      obtain ⟨U, ht, ⟨G⟩⟩ := aff t
      obtain ⟨H, -, -, -, ha⟩ := NormalPole.exists_baseChange (P := P) (P' := F)
        sq mark G (B' := r ⁻¹ᵁ U.val) le_rfl
      refine ⟨U, _, le_rfl, ht, ?_⟩
      rw [localEq U G, Ideal.span_singleton_le_iff_mem]
      exact (ha h20).symm.trans (vanish (GenusZero.of_isPullback sq gen) hz H)
    exact ⟨AlgebraicGeometry.IsClosedImmersion.lift l r he,
      AlgebraicGeometry.IsClosedImmersion.lift_fac l r he⟩

end HodgeAtoms
