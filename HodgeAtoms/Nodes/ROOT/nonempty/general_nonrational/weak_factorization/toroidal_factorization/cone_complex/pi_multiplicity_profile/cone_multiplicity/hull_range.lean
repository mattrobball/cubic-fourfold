module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.closure_range_inf_comap_span_subset
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.index_exchange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive

/-!
# Multiplicity of a cone given by independent primitive generators

For a finite family `n` of primitive lattice vectors, independent over the reals, the cone they
span has multiplicity the index of the subgroup they generate in the saturated lattice. Replacing
one generator by a primitive vector `x = ∑ aₖ nₖ` multiplies the multiplicity by `|a_p|`. A cone
of `E × ℝ` whose generators project to positive multiples of the `n k` is π-independent, with
π-multiplicity the multiplicity of the cone spanned by the `n k`. These are the computations
behind the new faces of a star subdivision (Abramovich, Matsuki, Rashid, Propositions 5.5, 5.9).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N E ι : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E] [Fintype ι]
  {i : N →+ E} {n : ι → N}

omit [Fintype ι] in
/-- The multiplicity of the cone spanned by independent primitive lattice vectors is the index of
the subgroup they generate in the lattice of all lattice vectors in their real span. -/
theorem coneMultiplicity_hull_range (hi : IsIntegralLattice i)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hli : LinearIndependent ℝ fun k => i (n k)) :
    coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k => i (n k))) =
      (AddSubgroup.closure (Set.range n)).relIndex
        ((Submodule.span ℝ (Set.range fun k => i (n k))).toAddSubgroup.comap i) := by
  set σ : PointedCone ℝ E := PointedCone.hull ℝ (Set.range fun k => i (n k)) with hσ
  have hsal : (σ : ConvexCone ℝ E).Salient := PointedCone.salient_hull_range hli
  let e := toricRayEquivOfLinearIndependent (fun k => i (n k)) hli hσ
  have hgen : ∀ k, IsPrimitiveGenerator i (e.symm k) (n k) := fun k =>
    isPrimitiveGenerator_iff.2 ⟨(apply_mem_iff_toricRayEquivOfLinearIndependent _ hli hσ
      (e.symm k) k).2 (e.apply_symm_apply k).symm, hn k⟩
  have hset : {m : N | ∃ ρ : ToricRay σ, IsPrimitiveGenerator i ρ m} = Set.range n := by
    ext m
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨e ρ, ?_⟩
      have hk := hgen (e ρ)
      rw [e.symm_apply_apply] at hk
      exact hk.unique hi (fun x hx hx0 hnx =>
        hsal x (ρ.val.isFaceOf.le hx) hx0 (ρ.val.isFaceOf.le hnx)) hρ
    · rintro ⟨k, rfl⟩
      exact ⟨e.symm k, hgen k⟩
  have hspan : Submodule.span ℝ (σ : Set E) = Submodule.span ℝ (Set.range fun k => i (n k)) :=
    le_antisymm (Submodule.span_le.2 fun _ hy => PointedCone.hull_le_span ℝ _ hy)
      (Submodule.span_mono PointedCone.subset_hull)
  rw [coneMultiplicity_def, hset, hspan]

/-- The multiplicity of the cone spanned by independent primitive lattice vectors is positive. -/
theorem coneMultiplicity_hull_range_pos (hi : IsIntegralLattice i)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hli : LinearIndependent ℝ fun k => i (n k)) :
    0 < coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k => i (n k))) := by
  rw [coneMultiplicity_hull_range hi hn hli]
  obtain ⟨b, -⟩ := exists_basis_comap_span_range hi hli
  exact Nat.pos_of_ne_zero (relIndex_closure_range_ne_zero b
    (fun k => Submodule.subset_span ⟨k, rfl⟩)
    (LinearIndependent.of_comp i.toIntLinearMap (hli.restrict_scalars' ℤ)))

/-- The multiplicity of the cone spanned by a subfamily of independent primitive lattice vectors is
at most the multiplicity of the cone spanned by the whole family. -/
theorem coneMultiplicity_hull_range_subset_le (hi : IsIntegralLattice i)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hli : LinearIndependent ℝ fun k => i (n k))
    (s : Finset ι) :
    coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k : s => i (n k))) ≤
      coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k => i (n k))) := by
  have hpos := coneMultiplicity_hull_range_pos hi hn hli
  rw [coneMultiplicity_hull_range hi hn hli] at hpos ⊢
  rw [coneMultiplicity_hull_range (n := fun k : s => n k) hi (fun k => hn k)
    (hli.comp _ Subtype.val_injective), ← closure_range_inf_comap_span_subset i n hli s,
    AddSubgroup.inf_relIndex_right]
  refine AddSubgroup.relIndex_le_of_le_right (AddSubgroup.comap_mono ?_) hpos.ne'
  refine Submodule.span_mono (R := ℝ) ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, rfl⟩

/-- Replacing one of the independent primitive generators of a cone by a primitive lattice vector
`x = ∑ aₖ nₖ` with `a p ≠ 0` multiplies the multiplicity of the cone by `|a p|`. -/
@[blueprint "cone_multiplicity_generator_exchange"]
theorem coneMultiplicity_hull_range_update [DecidableEq ι] (hi : IsIntegralLattice i)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hli : LinearIndependent ℝ fun k => i (n k))
    (p : ι) {x : N} (hxp : TauCeti.IsPrimitive x) {a : ι → ℝ}
    (hx : i x = ∑ k, a k • i (n k)) (hp : a p ≠ 0) :
    (coneMultiplicity i
        (PointedCone.hull ℝ (Set.range fun k => i (Function.update n p x k))) : ℝ) =
      |a p| * coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k => i (n k))) := by
  have hli' := linearIndependent_update_of_sum hli p hx hp
  have hn' : ∀ k, TauCeti.IsPrimitive (Function.update n p x k) := fun k => by
    by_cases hk : k = p
    · subst hk; simpa using hxp
    · simpa [Function.update_of_ne hk] using hn k
  have hle : Submodule.span ℝ (Set.range fun k => i (Function.update n p x k)) ≤
      Submodule.span ℝ (Set.range fun k => i (n k)) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = p
    · subst hk
      simp only [Function.update_self, SetLike.mem_coe]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · simp only [Function.update_of_ne hk, SetLike.mem_coe]
      exact Submodule.subset_span ⟨k, rfl⟩
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun k => i (n k))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hspan := Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_eq_card hli').trans (finrank_span_eq_card hli).symm)
  rw [coneMultiplicity_hull_range hi hn' hli', coneMultiplicity_hull_range hi hn hli, hspan]
  exact relIndex_closure_range_update hi hli p hx hp

/-- A cone of `E × ℝ` whose generators project to an independent family is π-independent. -/
theorem not_isPiDependent_hull_range {g : ι → E × ℝ}
    (hg : LinearIndependent ℝ fun k => (g k).1) :
    ¬ IsPiDependent (PointedCone.hull ℝ (Set.range g)) := by
  rw [isPiDependent_iff_mem_span]
  intro h
  have hle : Submodule.span ℝ ((PointedCone.hull ℝ (Set.range g) : PointedCone ℝ (E × ℝ)) :
      Set (E × ℝ)) ≤ Submodule.span ℝ (Set.range g) :=
    Submodule.span_le.2 fun _ hy => PointedCone.hull_le_span ℝ _ hy
  have h' := hle h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h'
  have h1 : ∑ k, c k • (g k).1 = 0 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hc
  have hc0 : ∀ k, c k = 0 := Fintype.linearIndependent_iff.1 hg c h1
  have h2 : (0 : E × ℝ) = (0, 1) := by rw [← hc]; simp [hc0]
  exact zero_ne_one (congrArg Prod.snd h2)

/-- The π-multiplicity of a cone of `E × ℝ` whose generators project to positive multiples of an
independent family of lattice vectors is the multiplicity of the cone spanned by that family. -/
theorem piMultiplicity_hull_range (hli : LinearIndependent ℝ fun k => i (n k))
    {g : ι → E × ℝ} {β : ι → ℝ} (hβ : ∀ k, 0 < β k) (hg : ∀ k, i (n k) = β k • (g k).1) :
    piMultiplicity i (PointedCone.hull ℝ (Set.range g)) =
      coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k => i (n k))) := by
  have hg' : ∀ k, (g k).1 = (β k)⁻¹ • i (n k) := fun k => by
    rw [hg k, inv_smul_smul₀ (hβ k).ne']
  have hgli : LinearIndependent ℝ fun k => (g k).1 := by
    have h := hli.units_smul fun k => Units.mk0 (β k)⁻¹ (inv_ne_zero (hβ k).ne')
    convert h using 1
    funext k
    exact hg' k
  rw [piMultiplicity_of_not_isPiDependent (not_isPiDependent_hull_range hgli)]
  congr 1
  apply le_antisymm
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := PointedCone.mem_map.1 hy
    have hle : PointedCone.hull ℝ (Set.range g) ≤
        (PointedCone.hull ℝ (Set.range fun k => i (n k))).comap (LinearMap.fst ℝ E ℝ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      change (g k).1 ∈ PointedCone.hull ℝ (Set.range fun k => i (n k))
      rw [hg' k]
      exact PointedCone.smul_mem _ (inv_nonneg.2 (hβ k).le) (PointedCone.subset_hull ⟨k, rfl⟩)
    exact hle hz
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    change i (n k) ∈ (PointedCone.hull ℝ (Set.range g)).map (LinearMap.fst ℝ E ℝ)
    rw [hg k]
    exact PointedCone.smul_mem _ (hβ k).le
      (PointedCone.mem_map.2 ⟨g k, PointedCone.subset_hull ⟨k, rfl⟩, rfl⟩)

end HodgeAtoms
