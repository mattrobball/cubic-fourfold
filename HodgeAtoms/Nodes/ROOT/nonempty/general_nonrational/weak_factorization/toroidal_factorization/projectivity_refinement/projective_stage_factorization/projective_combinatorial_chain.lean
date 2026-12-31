module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.heightLattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_preserves_cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization.tie_group_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
import TauCeti.LinearAlgebra.ExtendByZero

public section

namespace HodgeAtoms

universe u
/-- A regular projective subdivision is the lower boundary of a projective simplicial
cobordism whose upper boundary is the trivial subdivision and whose support in each
cell is the prism between the graph of a nonpositive strictly convex support function
of the subdivision and the zero section. -/
private theorem ConeComplex.exists_prismCobordism {K : ConeComplex.{u}} (Δ : K.Subdivision)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (hproj : Δ.IsProjective) :
    ∃ (B : K.Cobordism) (ψΔ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ),
      B.IsProjective ∧ B.lower = Δ ∧
      (∀ c, (B.upper.fan c).cones =
        {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))}) ∧
      (∀ c, (B.fan c).support =
        {p : (K.rays c → ℝ) × ℝ | 0 ≤ p.1 ∧ ψΔ c p.1 ≤ p.2 ∧ p.2 ≤ 0}) ∧
      (∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ,
        (∀ n : K.rays c → ℤ, ∃ k : ℤ, m (K.cellLattice c n) = k) ∧
        ∀ v : K.rays c → ℝ, 0 ≤ v → m v ≤ ψΔ c v ∧ (m v = ψΔ c v ↔ v ∈ σ)) ∧
      ∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v → ψΔ c v ≤ 0 := by
  obtain ⟨ψ, hψcompat, hψpieces, hψle, Bfan, hsimp, hsupp, hface, hprism, hbndlow,
      hbndup, ⟨Ψ₀, hΨ₀compat, hΨ₀pieces⟩, U, hU⟩ :=
    ConeComplex.projectiveCobordismGraphFan Δ hΔ hproj
  obtain ⟨hlow, hup, hlowmem, hupmem⟩ :=
    ConeComplex.projectiveCobordismGraphFanBoundary Δ ψ hψpieces hψle Bfan hsupp hprism
      ⟨hbndlow, hbndup⟩
  refine ⟨{ fan := Bfan
            isSimplicial := hsimp
            image_support := ?_
            fiber_segment := ?_
            face_compat := hface
            lower_mem_of_isFaceOf := hlowmem
            upper_mem_of_isFaceOf := hupmem
            lower := Δ
            lower_cones := fun c => (hlow c).symm
            upper := U
            upper_cones := fun c => (hU c).trans (hup c).symm },
    ψ, ?_, rfl, hU, hsupp, hψpieces, hψle⟩
  · intro c
    rw [hsupp c]
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.1
    · intro hv
      have hv' : 0 ≤ v := hv
      exact ⟨(v, ψ c v), ⟨hv', le_refl _, hψle c v hv'⟩, rfl⟩
  · intro c v hv
    refine ⟨ψ c v, 0, hψle c v hv, ?_⟩
    ext t
    rw [hsupp c]
    constructor
    · intro ht
      exact ⟨ht.2.1, ht.2.2⟩
    · intro ht
      exact ⟨hv, ht.1, ht.2⟩
  · rw [ConeComplex.Cobordism.isProjective_iff]
    exact ⟨Ψ₀, hΨ₀compat, hΨ₀pieces⟩

/-- Rational star steps of cobordisms preserve the fan support in every cell. -/
private theorem ConeComplex.Cobordism.support_eq_of_isRationalStarSubdivision_path
    {K : ConeComplex.{u}} {X Y : K.Cobordism}
    (hXY : Relation.ReflTransGen
      (fun C D : K.Cobordism =>
        ∃ (F : ∀ c, TauCeti.Toric.Fan (K.heightLattice c)) (a : K.Cell)
          (σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (v : (K.rays a → ℝ) × ℝ),
          (∀ c, D.fan c = F c) ∧ C.IsRationalStarSubdivision F a σ v ∧
            v ∈ σ ∧ (∀ τ, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧ v ≠ 0 ∧
            σ ∉ fanBoundaryCones (C.fan a) (0, -1) ∧
            σ ∉ fanBoundaryCones (C.fan a) (0, 1)) X Y) :
    ∀ c, (Y.fan c).support = (X.fan c).support := by
  induction hXY with
  | refl => intro c; rfl
  | tail hab hbc ih =>
    intro c
    obtain ⟨F, a, σ, v, hF, hsub, hvmem, hvrel, hvne, -, -⟩ := hbc
    obtain ⟨c₀, hsub0, δ, v₀, -, -, hδmap, hvmap, hAt⟩ :=
      ConeComplex.Cobordism.isRationalStarSubdivision_iff.1 hsub
    have hEapply : ∀ x : K.rays c₀ → ℝ,
        (Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion (Set.Subset.refl (K.rays c₀)))) x = x := by
      intro x
      funext i
      rw [Function.ExtendByZero.linearMap_apply]
      unfold Function.extend
      rw [dif_pos ⟨i, Subtype.ext rfl⟩]
      congr 1
      apply Subtype.ext
      exact congrArg Subtype.val
        (Classical.choose_spec (⟨i, Subtype.ext rfl⟩ :
          ∃ j, Set.inclusion (Set.Subset.refl (K.rays c₀)) j = i))
    have hEid : (Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion (Set.Subset.refl (K.rays c₀)))).prodMap
          (LinearMap.id : ℝ →ₗ[ℝ] ℝ) =
        (LinearMap.id : ((K.rays c₀ → ℝ) × ℝ) →ₗ[ℝ] ((K.rays c₀ → ℝ) × ℝ)) :=
      LinearMap.ext fun ⟨x, y⟩ => Prod.ext (hEapply x) rfl
    have hfan0 := isFanRationalStarSubdivision_iff.1
      ((ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.1 hAt).2.1 c₀
        (Set.Subset.refl _) ((PreConeComplex.isRegular_iff.1 K.isRegular).2.2.1 c₀))
    have hδmem := hfan0.1
    rw [hEid, PointedCone.map_id] at hδmem
    have hv₀mem := hfan0.2.1
    simp only [hEid, LinearMap.id_apply, PointedCone.map_id] at hv₀mem
    have hv₀rel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
        τ.IsFaceOf δ → τ ≠ δ → v₀ ∉ τ := by
      intro τ hτ hne hvτ
      have h1 := hfan0.2.2.1
        (τ.map ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion (Set.Subset.refl (K.rays c₀)))).prodMap LinearMap.id))
        (by rw [hEid, PointedCone.map_id, PointedCone.map_id]; exact hτ)
        (by rw [hEid, PointedCone.map_id, PointedCone.map_id]; exact hne)
      exact h1 ⟨v₀, hvτ, by rw [hEid]; rfl⟩
    have hv₀ne : v₀ ≠ 0 := by
      intro h0
      apply hvne
      have hz : ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hsub0)).prodMap LinearMap.id) v₀ = 0 := by
        rw [h0]
        exact map_zero _
      rw [hvmap] at hz
      exact hz
    have hsupp_step_c :=
      (ConeComplex.Cobordism.star_preserves_cobordism hAt hδmem hv₀mem hv₀rel
        hv₀ne).2.2.1 c
    rw [hF c, hsupp_step_c]
    exact ih c

/-- The prism hypotheses for the circuit ordering of a cobordism whose support is the
prism over a nonpositive strictly convex support function. -/
private theorem ConeComplex.Cobordism.prismHypotheses_of_support_eq {K : ConeComplex.{u}}
    {B : K.Cobordism} {Δ : K.Subdivision} {ψΔ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ}
    (hsupp : ∀ c, (B.fan c).support =
      {p : (K.rays c → ℝ) × ℝ | 0 ≤ p.1 ∧ ψΔ c p.1 ≤ p.2 ∧ p.2 ≤ 0})
    (hpieces : ∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ,
      (∀ n : K.rays c → ℤ, ∃ k : ℤ, m (K.cellLattice c n) = k) ∧
      ∀ v : K.rays c → ℝ, 0 ≤ v → m v ≤ ψΔ c v ∧ (m v = ψΔ c v ↔ v ∈ σ))
    (hle : ∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v → ψΔ c v ≤ 0) :
    (∀ c, ∀ p ∈ (B.fan c).support, p.2 ≤ 0) ∧
    (∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v → (v, 0) ∈ (B.fan c).support) ∧
    ∀ c, ConvexOn ℝ (PointedCone.positive ℝ (K.rays c → ℝ) : Set _)
      (fun v => sInf {t : ℝ | (v, t) ∈ (B.fan c).support}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c p hp
    rw [hsupp c] at hp
    exact hp.2.2
  · intro c v hv
    rw [hsupp c]
    exact ⟨hv, hle c v hv, le_refl 0⟩
  · intro c
    have hfiber : ∀ v : K.rays c → ℝ, 0 ≤ v →
        {t : ℝ | (v, t) ∈ (B.fan c).support} = Set.Icc (ψΔ c v) 0 := by
      intro v hv
      ext t
      rw [hsupp c]
      exact ⟨fun ht => ⟨ht.2.1, ht.2.2⟩, fun ht => ⟨hv, ht.1, ht.2⟩⟩
    have hsInf : ∀ v : K.rays c → ℝ, 0 ≤ v →
        sInf {t : ℝ | (v, t) ∈ (B.fan c).support} = ψΔ c v := by
      intro v hv
      rw [hfiber v hv]
      exact csInf_Icc (hle c v hv)
    choose mΔ _ hmΔ using hpieces
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha0 hb0 hab
      exact (PointedCone.mem_positive _ _).2
        (add_nonneg (smul_nonneg ha0 ((PointedCone.mem_positive _ _).1 hx))
          (smul_nonneg hb0 ((PointedCone.mem_positive _ _).1 hy)))
    intro x hx y hy a b ha0 hb0 hab
    have hx0 : 0 ≤ x := (PointedCone.mem_positive _ _).1 hx
    have hy0 : 0 ≤ y := (PointedCone.mem_positive _ _).1 hy
    have hw0 : 0 ≤ a • x + b • y :=
      add_nonneg (smul_nonneg ha0 hx0) (smul_nonneg hb0 hy0)
    have hwsupp : a • x + b • y ∈ (Δ.fan c).support := by
      rw [Δ.support_eq]
      exact (PointedCone.mem_positive _ _).2 hw0
    obtain ⟨σw, hσw, hwσw⟩ := (Δ.fan c).mem_support.1 hwsupp
    have hψw : ψΔ c (a • x + b • y) = mΔ c σw hσw (a • x + b • y) :=
      ((hmΔ c σw hσw _ hw0).2.mpr hwσw).symm
    simp only [hsInf _ hw0, hsInf _ hx0, hsInf _ hy0, hψw, map_add, map_smul,
      smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmΔ c σw hσw x hx0).1 ha0)
      (mul_le_mul_of_nonneg_left (hmΔ c σw hσw y hy0).1 hb0)


/-- Combinatorial weak factorization of a regular projective subdivision `Δ` of a regular cone
complex into smooth star subdivisions and their inverses, ending at the trivial subdivision,
with every intermediate subdivision projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization.projective_combinatorial_chain"]
theorem ConeComplex.complex_weak_factorization_projective {K : ConeComplex.{u}}
    (Δ : K.Subdivision) (hΔ : ∀ c, (Δ.fan c).IsRegular) (hproj : Δ.IsProjective) :
    ∃ (ℓ : ℕ) (Γ : Fin (ℓ + 1) → K.Subdivision) (hΓ : ∀ j c, ((Γ j).fan c).IsRegular),
      Γ 0 = Δ ∧
      (∀ c, ((Γ (Fin.last ℓ)).fan c).cones =
        {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))}) ∧
      (∀ j : Fin ℓ,
        (Γ j.succ).IsSmoothStarSubdivision (Γ j.castSucc) (hΓ j.castSucc) ∨
        (Γ j.castSucc).IsSmoothStarSubdivision (Γ j.succ) (hΓ j.succ)) ∧
      ∀ j, (Γ j).IsProjective := by
  classical
  -- Subdivisions with the same cones in every cell are equal.
  have hext : ∀ Δ₁ Δ₂ : K.Subdivision, (∀ c, (Δ₁.fan c).cones = (Δ₂.fan c).cones) → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h
    cases Δ₁
    cases Δ₂
    congr 1
    funext c
    exact TauCeti.Toric.Fan.ext_iff.mpr (h c)
  -- A fan whose cones are the faces of the positive orthant is regular.
  have htriv : ∀ (Δ₁ : K.Subdivision) (c : K.Cell),
      (Δ₁.fan c).cones = {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))} →
      (Δ₁.fan c).IsRegular := by
    intro Δ₁ c h
    have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
    have : Fintype (K.rays c) := Fintype.ofFinite _
    have hi : TauCeti.Toric.IsIntegralLattice (K.cellLattice c) := by
      refine TauCeti.Toric.isIntegralLattice_of_basis (Pi.basisFun ℤ (K.rays c))
        (Pi.basisFun ℝ (K.rays c)) ?_
      intro r
      funext r'
      rw [Pi.basisFun_apply, Pi.basisFun_apply]
      obtain rfl | h := eq_or_ne r' r
      · simp
      · simp [h]
    have hreg := TauCeti.Toric.Fan.isRegular_affineSpace (b := Pi.basisFun ℤ (K.rays c)) hi
    rw [TauCeti.Toric.Fan.isRegular_iff] at hreg ⊢
    intro σ hσ
    apply hreg
    rw [TauCeti.Toric.Fan.mem_affineSpace_cones]
    have hh : PointedCone.hull ℝ (Set.range fun j => K.cellLattice c (Pi.basisFun ℤ (K.rays c) j)) =
        PointedCone.positive ℝ (K.rays c → ℝ) := hull_range_basisFun_eq_positive (ι := K.rays c)
    rw [hh]
    rw [h] at hσ
    exact hσ
  -- Step 1: a projective simplicial cobordism from `Δ` to the trivial subdivision,
  -- built directly from the graph fan so that its support is the prism
  -- `{(v,t) | ψΔ c v ≤ t ≤ 0}` in each cell.
  obtain ⟨B, ψΔ, hBproj, hBlow, hBup, hsuppB, hψΔpieces, hψΔle⟩ :=
    ConeComplex.exists_prismCobordism Δ hΔ hproj
  have hlow_reg : ∀ c, (B.lower.fan c).IsRegular := by
    rw [hBlow]
    exact hΔ
  have hup_reg : ∀ c, (B.upper.fan c).IsRegular := fun c => htriv _ c (hBup c)
  -- Step 2: π-desingularization, keeping both boundaries.
  obtain ⟨B', hpi, hproj', hbd, -, hpath⟩ :=
    ConeComplex.Cobordism.pi_desingularization hBproj hlow_reg hup_reg
  -- Rational star steps preserve the fan support, so `B'` has the same prism support.
  have hsuppB' : ∀ c, (B'.fan c).support =
      {p : (K.rays c → ℝ) × ℝ | 0 ≤ p.1 ∧ ψΔ c p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
    intro c
    rw [ConeComplex.Cobordism.support_eq_of_isRationalStarSubdivision_path hpath c]
    exact hsuppB c
  obtain ⟨hb0, hbtop, -⟩ :=
    ConeComplex.Cobordism.prismHypotheses_of_support_eq hsuppB' hψΔpieces hψΔle
  have hB'low : B'.lower = Δ := by
    rw [← hBlow]
    apply hext
    intro c
    rw [B'.lower_cones, B.lower_cones, (hbd c).1]
  have hB'up : ∀ c, (B'.upper.fan c).cones =
      {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))} := by
    intro c
    rw [B'.upper_cones, (hbd c).2, ← B.upper_cones]
    exact hBup c
  -- Lower boundary cones of `B'` lie on the graph of `ψΔ`, supported by the forms of `Δ`.
  have hbot : ∀ c, ∀ γ ∈ fanBoundaryCones (B'.fan c) (0, -1),
      ∃ ℓ : (K.rays c → ℝ) →ₗ[ℝ] ℝ, (∀ n : K.rays c → ℤ, ∃ z : ℤ, ℓ (K.cellLattice c n) = z) ∧
        (∀ p ∈ (B'.fan c).support, ℓ p.1 ≤ p.2) ∧ ∀ p ∈ γ, ℓ p.1 = p.2 := by
    intro c γ hγ
    have hσΔ : γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ (Δ.fan c).cones := by
      rw [← hB'low, B'.lower_cones c]
      exact ⟨γ, hγ, rfl⟩
    obtain ⟨ℓ, hℓint, hℓ⟩ := hψΔpieces c _ hσΔ
    obtain ⟨hγmem, p, hp, hrel, hev⟩ := mem_fanBoundaryCones.1 hγ
    have hle : ∀ q ∈ (B'.fan c).support, ℓ q.1 ≤ q.2 := by
      intro q hq
      rw [hsuppB' c] at hq
      exact ((hℓ q.1 hq.1).1).trans hq.2.1
    refine ⟨ℓ, hℓint, hle, ?_⟩
    have hpsupp : p ∈ (B'.fan c).support := (B'.fan c).subset_support hγmem hp
    rw [hsuppB' c] at hpsupp
    obtain ⟨hv, hψp, hp0⟩ := hpsupp
    have hpeq : p.2 = ψΔ c p.1 := by
      by_contra hne
      have hlt : ψΔ c p.1 < p.2 := lt_of_le_of_ne hψp (Ne.symm hne)
      have hev' : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          p + ε • ((0 : K.rays c → ℝ), (-1 : ℝ)) ∈ (B'.fan c).support := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < p.2 - ψΔ c p.1 by linarith)] with ε hε
        rw [hsuppB' c]
        have heq : p + ε • ((0 : K.rays c → ℝ), (-1 : ℝ)) = (p.1, p.2 - ε) := by
          ext <;> simp [sub_eq_add_neg]
        rw [heq]
        exact ⟨hv, by linarith [hε.2], by linarith [hε.1]⟩
      obtain ⟨ε, h1, h2⟩ := (hev.and hev').exists
      exact h1 h2
    have hℓp : ℓ p.1 = ψΔ c p.1 := ((hℓ p.1 hv).2).2 ⟨p, hp, rfl⟩
    intro q hq
    have h := ConeComplex.Cobordism.eq_zero_of_mem_relint
      (LinearMap.snd ℝ (K.rays c → ℝ) ℝ - ℓ.comp (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))
      (fun x hx => by
        simp only [LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, sub_nonneg]
        exact hle x ((B'.fan c).subset_support hγmem hx))
      hp hrel (by simp [hℓp, hpeq]) q hq
    simp only [LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.comp_apply,
      LinearMap.fst_apply] at h
    linarith
  -- Step 3: the circuit ordering, its regular cuts, and slopes whose gaps give projective cuts.
  obtain ⟨m, σ, Γ, hcov, hdisj, h0, hlast, hcut, hlowS, hupS, hstep, hreg, s, hmono, hsepF,
    hΓproj⟩ := ConeComplex.Cobordism.cobordism_ordering_projective hproj' hb0 hbtop hbot
  have hΓ : ∀ k c, ((Γ k).fan c).IsRegular := hreg hpi
  -- Step 4: a common smooth star refinement of consecutive cuts, changing only the cells
  -- above the cell `c₀ i` that carries the circuit.
  have hex := fun i => ConeComplex.Cobordism.ordering_step_refinement hpi hproj' σ Γ hcov hdisj
    h0 hlast hcut hlowS hupS hstep hΓ i
  choose Γ'' c₀ τm τp hm hp hm₀ hp₀ hmpos hppos hΓ''reg hat1 hat2 hcopy using hex
  -- Step 5: the chain through groups of tied circuits, indexed by natural numbers.
  obtain ⟨Γn, hΓn, hΓnreg⟩ : ∃ Γn : ℕ → K.Subdivision,
      (∀ k (h : k < m + 1), Γn k = Γ ⟨k, h⟩) ∧ ∀ k c, ((Γn k).fan c).IsRegular := by
    refine ⟨fun k => if h : k < m + 1 then Γ ⟨k, h⟩ else Γ 0, fun k h => dif_pos h,
      fun k c => ?_⟩
    dsimp only
    split
    · exact hΓ _ c
    · exact hΓ 0 c
  obtain ⟨Γ''n, hΓ''n, hΓ''nreg⟩ : ∃ Γ''n : ℕ → K.Subdivision,
      (∀ i (h : i < m), Γ''n i = Γ'' ⟨i, h⟩) ∧ ∀ i c, ((Γ''n i).fan c).IsRegular := by
    refine ⟨fun i => if h : i < m then Γ'' ⟨i, h⟩ else Γ 0, fun i h => dif_pos h,
      fun i c => ?_⟩
    dsimp only
    split
    · exact hΓ''reg _ c
    · exact hΓ 0 c
  obtain ⟨Vn, hVn⟩ : ∃ Vn : ℕ → Set K.Cell,
      ∀ i (h : i < m), Vn i = {c | K.faceLE (c₀ ⟨i, h⟩) c} :=
    ⟨fun i => if h : i < m then {c | K.faceLE (c₀ ⟨i, h⟩) c} else ∅, fun i h => dif_pos h⟩
  obtain ⟨sn, hsn⟩ : ∃ sn : ℕ → ℝ, ∀ i (h : i < m), sn i = s ⟨i, h⟩ :=
    ⟨fun i => if h : i < m then s ⟨i, h⟩ else 0, fun i h => dif_pos h⟩
  have key1 : ∀ (X Y : K.Subdivision) (hY : ∀ c, (Y.fan c).IsRegular) (i : Fin m),
      X = Γ'' i → Y = Γ i.castSucc →
      ∃ (τ : PointedCone ℝ (K.rays (c₀ i) → ℝ)) (hτ : τ ∈ (Y.fan (c₀ i)).cones) (hne : τ ≠ ⊥)
        (hpos : ∃ v ∈ τ, ∀ r, 0 < v r), X.IsSmoothStarSubdivisionAt Y hY (c₀ i) τ hτ hne hpos := by
    rintro X Y hY i rfl rfl
    exact ⟨τm i, hm i, hm₀ i, hmpos i, hat1 i⟩
  have key2 : ∀ (X Y : K.Subdivision) (hY : ∀ c, (Y.fan c).IsRegular) (i : Fin m),
      X = Γ'' i → Y = Γ i.succ →
      ∃ (τ : PointedCone ℝ (K.rays (c₀ i) → ℝ)) (hτ : τ ∈ (Y.fan (c₀ i)).cones) (hne : τ ≠ ⊥)
        (hpos : ∃ v ∈ τ, ∀ r, 0 < v r), X.IsSmoothStarSubdivisionAt Y hY (c₀ i) τ hτ hne hpos := by
    rintro X Y hY i rfl rfl
    exact ⟨τp i, hp i, hp₀ i, hppos i, hat2 i⟩
  have h1 : ∀ i < m, ∃ (c : K.Cell) (τ : PointedCone ℝ (K.rays c → ℝ))
      (hτ : τ ∈ ((Γn i).fan c).cones) (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      (Γ''n i).IsSmoothStarSubdivisionAt (Γn i) (hΓnreg i) c τ hτ hne hpos ∧
        ∀ c', c' ∈ Vn i ↔ K.faceLE c c' := by
    intro i hi
    obtain ⟨τ, hτ, hne, hpos, hAt⟩ := key1 (Γ''n i) (Γn i) (hΓnreg i) ⟨i, hi⟩ (hΓ''n i hi)
      (hΓn i (by omega))
    exact ⟨c₀ ⟨i, hi⟩, τ, hτ, hne, hpos, hAt, fun c' => by
      simp only [hVn i hi, Set.mem_setOf_eq]⟩
  have h2 : ∀ i < m, ∃ (c : K.Cell) (τ : PointedCone ℝ (K.rays c → ℝ))
      (hτ : τ ∈ ((Γn (i + 1)).fan c).cones) (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      (Γ''n i).IsSmoothStarSubdivisionAt (Γn (i + 1)) (hΓnreg (i + 1)) c τ hτ hne hpos ∧
        ∀ c', c' ∈ Vn i ↔ K.faceLE c c' := by
    intro i hi
    obtain ⟨τ, hτ, hne, hpos, hAt⟩ := key2 (Γ''n i) (Γn (i + 1)) (hΓnreg (i + 1)) ⟨i, hi⟩
      (hΓ''n i hi) (hΓn (i + 1) (by omega))
    exact ⟨c₀ ⟨i, hi⟩, τ, hτ, hne, hpos, hAt, fun c' => by
      simp only [hVn i hi, Set.mem_setOf_eq]⟩
  have hmonoN : ∀ i j, i ≤ j → j < m → sn i ≤ sn j := by
    intro i j hij hj
    rw [hsn i (by omega), hsn j hj]
    exact hmono (show (⟨i, by omega⟩ : Fin m) ≤ ⟨j, hj⟩ from hij)
  have hsepN : ∀ i j, i < m → j < m → i ≠ j → sn i = sn j → ∀ c, c ∈ Vn i → c ∉ Vn j := by
    intro i j hi hj hij hs c hci hcj
    rw [hVn i hi] at hci
    rw [hVn j hj] at hcj
    rw [hsn i hi, hsn j hj] at hs
    exact hsepF ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h)) hs c
      ⟨(hcopy _ c).1 hci, (hcopy _ c).1 hcj⟩
  have hprojN : ∀ k ≤ m, (∀ i j, i < k → k ≤ j → j < m → sn i < sn j) →
      (Γn k).IsProjective := by
    intro k hk hg
    rw [hΓn k (by omega)]
    refine hΓproj ⟨k, by omega⟩ fun i j hik hkj => ?_
    have h := hg i.val j.val hik hkj j.isLt
    rwa [hsn _ i.isLt, hsn _ j.isLt] at h
  obtain ⟨ℓ, G, hG, hG0, hGl, hGst, hGp⟩ :=
    ConeComplex.Subdivision.exists_chain_of_tieGroups m Γn Γ''n Vn sn hΓnreg hΓ''nreg h1 h2
      hmonoN hsepN hprojN
  refine ⟨ℓ, G, hG, ?_, ?_, hGst, hGp⟩
  · rw [hG0, hΓn 0 (by omega)]
    exact (congrArg Γ (Fin.ext rfl)).trans (h0.trans hB'low)
  · intro c
    rw [hGl, hΓn m (by omega)]
    have e' : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [e', hlast]
    exact hB'up c

end HodgeAtoms
