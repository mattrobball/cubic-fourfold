module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.column_homogeneous

public section
namespace HodgeAtoms

/-- A second exponent map may forget a coordinate, provided the composite
remains injective on the original exponents. -/
theorem fourierCoefficientReindex_comp_on_image {D L E M A : Type*} [AddCommMonoid A]
    {e : D → L} {v : D → M → A} {u : L → M → A} (h : FourierCoefficientReindex e v u)
    (p : L → E) (hi : Function.Injective (p ∘ e)) (w : E → M → A) :
    FourierCoefficientReindex p u w ↔ FourierCoefficientReindex (p ∘ e) v w := by
  have uniq (d : D) (l : L) (m : M) (hl : p l = p (e d)) (hn : u l m ≠ 0) : l = e d := by
    obtain ⟨b, rfl, _⟩ := frameApprox_exists_of_reindex_ne_zero h hn
    exact congrArg e (hi hl)
  obtain ⟨a, ha⟩ := fourierCoefficientReindex_exists_of_fibre_finite
    (exponent := p) (v := u) (by
      intro k m
      apply Set.Subsingleton.finite
      intro x hx y hy
      obtain ⟨d, rfl, _⟩ := frameApprox_exists_of_reindex_ne_zero h hy.2
      exact uniq d x m (hx.1.trans hy.1.symm) hx.2)
  obtain ⟨b, hb⟩ := fourierCoefficientReindex_exists_of_injective hi v
  have eq : a = b := by
    funext k m
    by_cases hk : ∃ d, p (e d) = k
    · obtain ⟨d, rfl⟩ := hk
      calc
        a (p (e d)) m = u (e d) m := (fourierCoefficientReindex_eq_fibreSum ha _ _).trans
          (fibreSum_eq_single p (fun l => u l m) rfl (fun l => uniq d l m))
        _ = v d m := fourierCoefficientReindex_apply_of_injective h hi.of_comp d m
        _ = b (p (e d)) m := (fourierCoefficientReindex_apply_of_injective hb hi d m).symm
    · have hb0 : b k m = 0 := fourierCoefficientReindex_eq_zero hb _ _ fun d hd =>
        (hk ⟨d, hd⟩).elim
      rw [hb0]
      apply fourierCoefficientReindex_eq_zero ha
      intro l hl
      exact fourierCoefficientReindex_eq_zero h _ _ fun d hd => (hk ⟨d, (congrArg p hd).trans hl⟩).elim
  subst b
  exact ⟨fun hw => fourierCoefficientReindex_unique ha hw ▸ hb,
    fun hw => fourierCoefficientReindex_unique hb hw ▸ ha⟩

end HodgeAtoms
