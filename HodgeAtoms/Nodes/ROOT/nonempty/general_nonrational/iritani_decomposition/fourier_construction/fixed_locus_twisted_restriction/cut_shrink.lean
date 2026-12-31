module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms

/-- A flat test missing a quasi-compact open misses its closure. -/
theorem bigJFixed_cut_germ {X Y : Scheme.{0}} (k : Y ⟶ X) [Flat k]
    (U : X.Opens) [QuasiCompact U.ι] (h : ∀ y, k y ∉ U) (y : Y) :
    k y ∉ closure (U : Set X) := by
  intro hy
  have hm : y ∈ ((U.ι.ker.comap k).support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Scheme.Hom.support_ker, U.range_ι]
    exact hy
  rw [← U.ι.ker_eq_comap_of_isPullback_of_flat (IsPullback.of_hasPullback U.ι k),
    Scheme.Hom.support_ker, Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback U.ι k).flip,
    U.range_ι] at hm
  obtain ⟨a,_,ha⟩ := mem_closure_iff.mp hm Set.univ isOpen_univ (Set.mem_univ y)
  exact h a ha

/-- A labelling of the two punctured branches seen on a flat local test
spreads to an open neighbourhood of its image. -/
theorem bigJFixed_cut_shrink {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    (k : Y ⟶ X) [Flat k] (U V : Fin 2 → X.Opens)
    (hd : Disjoint (U 0 : Set X) (U 1))
    (hc : (U 0 : Set X) ∪ U 1 = (V 0 : Set X) ∪ V 1)
    (he : ∀ w, k ⁻¹' (U w : Set X) = k ⁻¹' (V w : Set X))
    (hv : Disjoint (V 0 : Set X) (V 1)) :
    ∃ W : X.Opens, Set.range k ⊆ W ∧ ∀ w, W ⊓ U w = W ⊓ V w := by
  let M := (U 0 ⊓ V 1) ⊔ (U 1 ⊓ V 0)
  have avoid (y) : k y ∉ M := by
    have mem (w) : k y ∈ U w ↔ k y ∈ V w := Set.ext_iff.mp (he w) y
    rintro (⟨u,v⟩|⟨u,v⟩)
    · exact Set.disjoint_left.mp hv ((mem 0).mp u) v
    · exact Set.disjoint_left.mp hv v ((mem 1).mp u)
  let W : X.Opens := ⟨(closure (M : Set X))ᶜ,isClosed_closure.isOpen_compl⟩
  refine ⟨W,?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact bigJFixed_cut_germ k M avoid y
  intro w
  ext x
  have cov : x ∈ U 0 ∨ x ∈ U 1 ↔ x ∈ V 0 ∨ x ∈ V 1 := Set.ext_iff.mp hc x
  have d : ¬ (x ∈ U 0 ∧ x ∈ U 1) := fun h => Set.disjoint_left.mp hd h.1 h.2
  have no : x ∈ W → ¬ ((x ∈ U 0 ∧ x ∈ V 1) ∨ (x ∈ U 1 ∧ x ∈ V 0)) :=
    fun hx h => hx (subset_closure (show x ∈ M from h))
  change (x ∈ W ∧ x ∈ U w) ↔ x ∈ W ∧ x ∈ V w
  fin_cases w <;> simp only [Fin.zero_eta,Fin.mk_one] <;> tauto

end HodgeAtoms
