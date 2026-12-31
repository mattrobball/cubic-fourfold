module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite_public.parallelepipedPoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.natAbs_det
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.pi_multiplicity_eq_one_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.exists_fract_lattice_point_of_one_lt_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.relIndex_closure_range_subset_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.toricRay_map_fst_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite.api
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# A minimal singular face has a parallelepiped point

Let `B` be a simplicial cobordism over a cone complex `K`, `γ` a `π`-independent cone in the
fan over a cell `c` with `π-mult(γ) > 1`, and `τ` an inclusion-minimal face of `γ` with
`π-mult(τ) > 1`. Then `par(π(τ))` contains a lattice point `q` (Abramovich, Matsuki, Rashid,
Step 4): if `vᵢ` are the primitive lattice generators of the projections of the rays of `τ`,
then `q = Σ aᵢ vᵢ` with `0 < aᵢ < 1`.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

open TauCeti.Toric

variable {K : ConeComplex.{u}} (B : K.Cobordism)

/-- In the fan over a cell `c`, let `γ` be a `π`-independent cone with `π-mult(γ) > 1` and let
`τ` be an inclusion-minimal face of `γ` with `π-mult(τ) > 1`. Then `par(π(τ))` contains a
lattice point `q ∈ (rays(c) → ℤ)`; in other words `q = Σ aᵢ vᵢ` where `vᵢ` are the primitive
lattice generators of the projections of the rays of `τ` and `0 < aᵢ < 1` for every `i`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.minimal_singular_face_point"]
theorem minimal_singular_face_point (c : K.Cell)
    {γ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hγ : γ ∈ (B.fan c).cones) (hτ : τ ∈ (B.fan c).cones)
    (hτγ : τ.IsFaceOf γ)
    (hγind : ¬ IsPiDependent γ)
    (hγmult : 1 < piMultiplicity (K.cellLattice c) γ)
    (hτmult : 1 < piMultiplicity (K.cellLattice c) τ)
    (hmin : ∀ σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), σ.IsFaceOf τ → σ ≠ τ →
      ¬ 1 < piMultiplicity (K.cellLattice c) σ) :
    (parallelepipedPoints K c τ ((B.fan c).isToricCone hτ).fg).Nonempty := by
  classical
  have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  have hτsimp : τ.IsSimplicial := B.isSimplicial c τ hτ
  have hτind : ¬ IsPiDependent τ := by
    have hinjγ : Set.InjOn Prod.fst (γ : Set ((K.rays c → ℝ) × ℝ)) := by
      simpa [isPiDependent_iff] using hγind
    rw [isPiDependent_iff, not_not]
    exact fun x hx y hy hxy => hinjγ (hτγ.le hx) (hτγ.le hy) hxy
  let σ : PointedCone ℝ (K.rays c → ℝ) := τ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)
  have hσsimp : σ.IsSimplicial := isSimplicial_map_fst hτsimp hτind
  have hmult : 1 < coneMultiplicity (K.cellLattice c) σ := by
    rw [← piMultiplicity_of_not_isPiDependent (i := K.cellLattice c) (η := τ) hτind]
    exact hτmult
  have hi : IsIntegralLattice (K.cellLattice c) := by
    refine isIntegralLattice_of_basis (Pi.basisFun ℤ (K.rays c)) (Pi.basisFun ℝ (K.rays c)) ?_
    intro r
    funext r'
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    obtain rfl | h := eq_or_ne r' r
    · simp
    · simp [h]
  have ht : IsToricCone (K.cellLattice c) σ := by
    have hτt := (B.fan c).isToricCone hτ
    refine ⟨hτt.rational.map (f := AddMonoidHom.fst _ _) fun n => rfl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hx0 ⟨y, hy, hxy⟩
    have hinj : Set.InjOn Prod.fst (τ : Set ((K.rays c → ℝ) × ℝ)) := by
      rw [isPiDependent_iff, not_not] at hτind
      exact hτind
    have hsum : x + y = 0 := by
      refine hinj (add_mem hx hy) (zero_mem τ) ?_
      have hxy' : y.1 = -x.1 := hxy
      simp [hxy']
    refine hτt.salient x hx (fun h => hx0 (by rw [h]; rfl)) ?_
    rw [← eq_neg_of_add_eq_zero_right hsum]
    exact hy
  let _ : Finite (ToricRay σ) := ToricRay.finite_of_fg ht.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite _
  let v₀ : ToricRay σ → K.rays c → ℤ := primitiveGenerator hi ht
  have hv₀ (ρ : ToricRay σ) : IsPrimitiveGenerator (K.cellLattice c) ρ (v₀ ρ) :=
    isPrimitiveGenerator_primitiveGenerator hi ht ρ
  have hli : LinearIndependent ℝ fun ρ => K.cellLattice c (v₀ ρ) :=
    linearIndependent_of_isPrimitiveGenerator hi.injective hσsimp (Function.Embedding.refl _) hv₀
  have hset :
      {n : K.rays c → ℤ | ∃ ρ : ToricRay σ, IsPrimitiveGenerator (K.cellLattice c) ρ n} =
        Set.range v₀ := by
    ext n
    exact ⟨fun ⟨ρ, hρ⟩ => ⟨ρ, (hρ.eq_primitiveGenerator hi ht).symm⟩,
      fun ⟨ρ, hρ⟩ => ⟨ρ, hρ ▸ hv₀ ρ⟩⟩
  have hspan :
      Submodule.span ℝ (σ : Set (K.rays c → ℝ)) =
        Submodule.span ℝ ((K.cellLattice c) '' Set.range v₀) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono ?_)
    · have hx' : x ∈ σ := hx
      rw [← ht.hull_primitiveGenerator hi] at hx'
      exact PointedCone.hull_le_span _ _ hx'
    · rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      exact ρ.val.isFaceOf.le ((hv₀ ρ).mem)
  have hindex :
      1 < (AddSubgroup.closure (Set.range v₀)).relIndex
        ((Submodule.span ℝ (Set.range fun j => K.cellLattice c (v₀ j))).toAddSubgroup.comap
          (K.cellLattice c)) := by
    have hrange : Set.range (fun j => K.cellLattice c (v₀ j)) = (K.cellLattice c) '' Set.range v₀ :=
      Set.range_comp (K.cellLattice c) v₀
    rw [hrange, ← hspan, ← hset, ← coneMultiplicity_def]
    exact hmult
  obtain ⟨q, a, ha, hqL, hqeq⟩ :=
    exists_fract_lattice_point_of_one_lt_index (K.cellLattice c) v₀ hli (ne_of_gt hindex)
  have hinjτ : Set.InjOn Prod.fst (τ : Set ((K.rays c → ℝ) × ℝ)) := by
    rw [isPiDependent_iff, not_not] at hτind
    exact hτind
  have hapos : ∀ j : ToricRay σ, 0 < a j := by
    intro j₀
    rcases (ha j₀).1.lt_or_eq with h | h
    · exact h
    · exfalso
      have haj : a j₀ = 0 := h.symm
      obtain ⟨F, hF⟩ := exists_face_rays_eq_of_isSimplicial hσsimp {ρ : ToricRay σ | ρ ≠ j₀}
      set δ : PointedCone ℝ (K.rays c → ℝ) := F.toPointedCone with hδdef
      have hδface : δ.IsFaceOf σ := F.isFaceOf
      have htδ : IsToricCone (K.cellLattice c) δ := ht.of_isFaceOf hδface
      have hδrays : ∀ ρ : ToricRay σ, ρ.toPointedCone ≤ δ ↔ ρ ≠ j₀ := fun ρ => hF ρ
      set s : Finset (ToricRay σ) := Finset.univ.erase j₀ with hsdef
      have hs : ∀ ρ : ToricRay σ, ρ ∈ s ↔ ρ ≠ j₀ := by
        intro ρ
        rw [hsdef]
        simp
      have hsetδ :
          {n : K.rays c → ℤ | ∃ ρ : ToricRay δ, IsPrimitiveGenerator (K.cellLattice c) ρ n} =
            Set.range (fun j : s => v₀ j) := by
        ext n
        constructor
        · rintro ⟨ρ, hρ⟩
          have hρσ : IsPrimitiveGenerator (K.cellLattice c) (ToricRay.faceEmbedding hδface ρ) n :=
            (isPrimitiveGenerator_faceEmbedding hδface ρ).mpr hρ
          have hn : n = v₀ (ToricRay.faceEmbedding hδface ρ) :=
            hρσ.eq_primitiveGenerator hi ht
          have hmem : ToricRay.faceEmbedding hδface ρ ∈ s := by
            rw [hs]
            intro hEq
            have hle : (ToricRay.faceEmbedding hδface ρ).toPointedCone ≤ δ := by
              simpa using ρ.val.isFaceOf.le
            rw [hEq] at hle
            exact ((hδrays j₀).mp hle) rfl
          exact ⟨⟨ToricRay.faceEmbedding hδface ρ, hmem⟩, hn.symm⟩
        · rintro ⟨⟨ρ, hρs⟩, rfl⟩
          have hρle : ρ.toPointedCone ≤ δ := (hδrays ρ).mpr ((hs ρ).mp hρs)
          obtain ⟨ρδ, rfl⟩ : ρ ∈ Set.range (ToricRay.faceEmbedding hδface) := by
            rw [ToricRay.range_faceEmbedding]
            exact hρle
          exact ⟨ρδ, (isPrimitiveGenerator_faceEmbedding hδface ρδ).mp
            (hv₀ (ToricRay.faceEmbedding hδface ρδ))⟩
      have hspanδ :
          Submodule.span ℝ (δ : Set (K.rays c → ℝ)) =
            Submodule.span ℝ (Set.range fun j : s => K.cellLattice c (v₀ j)) := by
        refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono ?_)
        · have hx' : x ∈ δ := hx
          rw [← htδ.hull_primitiveGenerator hi] at hx'
          refine Submodule.span_mono ?_ (PointedCone.hull_le_span _ _ hx')
          rintro _ ⟨_, ⟨ρδ, rfl⟩, rfl⟩
          have h1 : IsPrimitiveGenerator (K.cellLattice c)
              (ToricRay.faceEmbedding hδface ρδ) (primitiveGenerator hi htδ ρδ) :=
            (isPrimitiveGenerator_faceEmbedding hδface ρδ).mpr
              (isPrimitiveGenerator_primitiveGenerator hi htδ ρδ)
          have heq : primitiveGenerator hi htδ ρδ =
              v₀ (ToricRay.faceEmbedding hδface ρδ) := h1.eq_primitiveGenerator hi ht
          have hmem : ToricRay.faceEmbedding hδface ρδ ∈ s := by
            rw [hs]
            intro hEq
            have hle : (ToricRay.faceEmbedding hδface ρδ).toPointedCone ≤ δ := by
              simpa using ρδ.val.isFaceOf.le
            rw [hEq] at hle
            exact ((hδrays j₀).mp hle) rfl
          exact ⟨⟨ToricRay.faceEmbedding hδface ρδ, hmem⟩, congrArg (K.cellLattice c) heq.symm⟩
        · rintro _ ⟨⟨ρ, hρs⟩, rfl⟩
          exact ((hδrays ρ).mpr ((hs ρ).mp hρs)) ((hv₀ ρ).mem)
      have hδmult_eq : coneMultiplicity (K.cellLattice c) δ =
          (AddSubgroup.closure (Set.range fun j : s => v₀ j)).relIndex
            ((Submodule.span ℝ (Set.range fun j : s => K.cellLattice c (v₀ j))).toAddSubgroup.comap
              (K.cellLattice c)) := by
        rw [coneMultiplicity_def, hsetδ, hspanδ]
      have hpos : 0 < (AddSubgroup.closure (Set.range fun j : s => v₀ j)).relIndex
            ((Submodule.span ℝ (Set.range fun j : s => K.cellLattice c (v₀ j))).toAddSubgroup.comap
              (K.cellLattice c)) :=
        relIndex_closure_range_subset_pos (K.cellLattice c) v₀ hli s (zero_lt_one.trans hindex)
      have hne1 : (AddSubgroup.closure (Set.range fun j : s => v₀ j)).relIndex
            ((Submodule.span ℝ (Set.range fun j : s => K.cellLattice c (v₀ j))).toAddSubgroup.comap
              (K.cellLattice c)) ≠ 1 := by
        intro h1
        have hle := AddSubgroup.relIndex_eq_one.mp h1
        have hqmem : q ∈ ((Submodule.span ℝ (Set.range fun j : s => K.cellLattice c (v₀ j))).toAddSubgroup.comap
            (K.cellLattice c)) := by
          rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, hqeq]
          apply Submodule.sum_mem
          intro j _
          by_cases hj : j = j₀
          · subst hj
            rw [haj]
            simp
          · apply Submodule.smul_mem
            apply Submodule.subset_span
            exact ⟨⟨j, (hs j).mpr hj⟩, rfl⟩
        have hqclosure : q ∈ AddSubgroup.closure (Set.range fun j : s => v₀ j) := hle hqmem
        refine hqL (AddSubgroup.closure_mono ?_ hqclosure)
        rintro _ ⟨⟨j, _⟩, rfl⟩
        exact ⟨j, rfl⟩
      have hδmult : 1 < coneMultiplicity (K.cellLattice c) δ := by
        rw [hδmult_eq]
        exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hpos)) (Ne.symm hne1)
      set η : PointedCone ℝ ((K.rays c → ℝ) × ℝ) :=
        τ ⊓ PointedCone.comap (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) δ with hηdef
      have hηface : η.IsFaceOf τ := by
        refine ⟨inf_le_left, ?_⟩
        intro x y a hx hy ha hxy
        refine ⟨hx, ?_⟩
        have hfx : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) x ∈ σ :=
          (PointedCone.mem_map).mpr ⟨x, hx, rfl⟩
        have hfy : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) y ∈ σ :=
          (PointedCone.mem_map).mpr ⟨y, hy, rfl⟩
        have hxyδ : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) (a • x + y) ∈ δ :=
          PointedCone.mem_comap.mp hxy.2
        have hxz : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) x ∈ δ :=
          F.isFaceOf.mem_of_smul_add_mem hfx hfy ha (by
            rw [hδdef] at hxyδ
            simpa using hxyδ)
        exact PointedCone.mem_comap.mpr hxz
      have hηne : η ≠ τ := by
        intro hη
        have hyσ : K.cellLattice c (v₀ j₀) ∈ σ := j₀.val.isFaceOf.le (hv₀ j₀).mem
        obtain ⟨x, hxτ, hx⟩ := PointedCone.mem_map.mp hyσ
        have hxη : x ∈ η := by
          rw [hη]
          exact hxτ
        have hfstδ : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) x ∈ δ :=
          PointedCone.mem_comap.mp hxη.2
        rw [hx] at hfstδ
        have hyne : K.cellLattice c (v₀ j₀) ≠ 0 := by
          simpa using hi.injective.ne (primitiveGenerator_ne_zero hi ht j₀)
        have hle : j₀.toPointedCone ≤ δ :=
          j₀.toPointedCone_le_of_mem (ht.salient.anti j₀.val.isFaceOf.le) (hv₀ j₀).mem hyne hfstδ
        exact ((hδrays j₀).mp hle) rfl
      have hηmap : η.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = δ := by
        apply le_antisymm
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := PointedCone.mem_map.mp hy
          exact PointedCone.mem_comap.mp hx.2
        · intro y hy
          have hyσ : y ∈ σ := hδface.le hy
          obtain ⟨x, hxτ, hx⟩ := PointedCone.mem_map.mp hyσ
          refine PointedCone.mem_map.mpr ⟨x, ⟨hxτ, ?_⟩, hx⟩
          apply PointedCone.mem_comap.mpr
          rw [hx]
          exact hy
      have hηind : ¬ IsPiDependent η := by
        rw [isPiDependent_iff, not_not]
        intro x hx y hy hxy
        exact hinjτ (hηface.le hx) (hηface.le hy) hxy
      have hηmult : 1 < piMultiplicity (K.cellLattice c) η := by
        rw [piMultiplicity_of_not_isPiDependent hηind, hηmap]
        exact hδmult
      exact hmin η hηface hηne hηmult
  obtain ⟨e, he⟩ := toricRay_map_fst_equiv hτind
  letI : Finite (ToricRay τ) := ToricRay.finite_of_fg ((B.fan c).isToricCone hτ).fg
  letI : Fintype (ToricRay τ) := Fintype.ofFinite _
  rw [parallelepipedPoints_def]
  refine ⟨q, v₀ ∘ e, fun ρ => a (e ρ), ?_, ?_, ?_⟩
  · intro ρ
    refine ⟨(hv₀ (e ρ)).isPrimitive, ?_⟩
    have hmem : K.cellLattice c (v₀ (e ρ)) ∈ (e ρ).toPointedCone := (hv₀ (e ρ)).mem
    rw [he ρ] at hmem
    obtain ⟨x, hx, hfx⟩ := PointedCone.mem_map.mp hmem
    refine ⟨x.2, ?_⟩
    show (K.cellLattice c (v₀ (e ρ)), x.2) ∈ ρ.toPointedCone
    rw [← hfx]
    exact hx
  · intro ρ
    exact ⟨hapos (e ρ), (ha (e ρ)).2⟩
  · exact hqeq.trans (Equiv.sum_comp e (fun ρσ => a ρσ • K.cellLattice c (v₀ ρσ))).symm

end ConeComplex.Cobordism

end HodgeAtoms
