module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_iso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
universe u
set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- Two marks lying on a genus-zero piece disjoint from the pole have the same
value. In particular the value vanishes if one of them is the normalizing mark. -/
theorem NormalPole.on_other_side {S : Scheme.{u}} {m n : ℕ}
    {P : PointedPrestableFamily S n} {i j k : Fin n} {B : S.Opens} (F : NormalPole P i j B)
    (hji : j ≠ i) (hki : k ≠ i) (Q : PointedPrestableFamily S m) (hg : Stack.GenusZero Q.toBase)
    (r : Q.total ⟶ P.total) (hr : r ≫ P.toBase = Q.toBase)
    (hoff : ∀ q, r q ∉ Set.range (P.marking i))
    (a b : Fin m) (ha : Q.marking a ≫ r = P.marking j) (hb : Q.marking b ≫ r = P.marking k) :
    F.at hki = 0 := by
  have e : Q.toBase ⁻¹ᵁ B ≤ r ⁻¹ᵁ (P.toBase ⁻¹ᵁ B ⊓ offMark P i) := by
    intro q hq
    exact ⟨show (r ≫ P.toBase) q ∈ B by rwa [hr], (mem_offMark P i _).mpr (hoff q)⟩
  let g := pb[r, _, _, e] F.h
  have := isIso_app_of_genusZero Q.toBase hg B
  let c := (inv (Q.toBase.app B)).hom g
  have hc : pb[Q.toBase, B, Q.toBase ⁻¹ᵁ B, le_rfl] c = g := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (Q.toBase.app B)) g
  have eval (t : Fin m) (l : Fin n) (hl : l ≠ i) (h : Q.marking t ≫ r = P.marking l) :
      F.at hl = c := by
    have ht := marking_appLE_toBase Q t le_rfl (le_preimage_marking Q t B) le_rfl c
    rw [hc, res_self] at ht
    rw [F.at_eq]
    exact (appLE_apply_congr h.symm (le_preimage_offMark P hl B) _ F.h).trans
      ((appLE_appLE_apply (Q.marking t) r e (le_preimage_marking Q t B) F.h).symm.trans ht)
  exact (eval b k hki hb).trans ((eval a j hji ha).symm.trans ((F.at_eq hji).trans (F.value _)))

end HodgeAtoms
