module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.heightLattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.face_rays
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.trivial_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.fan_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.lower_hull_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.negative_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.prism_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.prism_fan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.prism_heights
import Mathlib.Algebra.Order.Pi

/-!
# The graph fan of a projective subdivision

Morelli's cobordism fan (Morelli, J. Algebraic Geom. 5 (1996), Section 2; see the node file
for the held expositions in Abramovich-Matsuki-Rashid, Wlodarczyk and AKMW): for a regular
projective subdivision, after normalising a strictly convex support function to be
nonpositive on each orthant, the prism between its graph and the zero section, in each cell,
carries a simplicial face-compatible fan refining the prism cones over pairs consisting of a
cone of the subdivision and a face of the orthant containing it.
-/

public section

namespace HodgeAtoms

universe u

section Generators

open TauCeti TauCeti.Toric

variable {K : ConeComplex.{u}} {Δ : K.Subdivision} [∀ c : K.Cell, Fintype (K.rays c)]
  [∀ c : K.Cell, DecidableEq (K.rays c)]

/-- The primitive ray generators of a subdivision over a cell. -/
private abbrev FanGen (Δ : K.Subdivision) (c : K.Cell) : Type u :=
  {a : K.rays c → ℤ // IsPrimitive a ∧ PointedCone.hull ℝ {K.cellLattice c a} ∈ (Δ.fan c).cones}

/-- The generators of the prism over a cell: the graph vectors over the primitive ray generators
and the unit vectors at height zero. -/
private noncomputable def genVec (Δ : K.Subdivision) (ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ)
    (c : K.Cell) : FanGen Δ c ⊕ K.rays c → (K.rays c → ℝ) × ℝ :=
  Sum.elim (fun a => (K.cellLattice c a.1, ψ c (K.cellLattice c a.1)))
    fun r => (Pi.single r 1, 0)

/-- The extension by zero of a lattice vector of a cell to all rays. -/
private noncomputable def extendAll {c : K.Cell} (a : K.rays c → ℤ) : K.Ray → ℤ :=
  Function.extend Subtype.val a 0

omit [∀ c : K.Cell, Fintype (K.rays c)] [∀ c : K.Cell, DecidableEq (K.rays c)] in
private theorem extendAll_of_mem {c : K.Cell} (a : K.rays c → ℤ) {r : K.Ray} (h : r ∈ K.rays c) :
    extendAll a r = a ⟨r, h⟩ :=
  Subtype.val_injective.extend_apply a 0 (⟨r, h⟩ : K.rays c)

omit [∀ c : K.Cell, Fintype (K.rays c)] [∀ c : K.Cell, DecidableEq (K.rays c)] in
private theorem extendAll_of_notMem {c : K.Cell} (a : K.rays c → ℤ) {r : K.Ray}
    (h : r ∉ K.rays c) : extendAll a r = 0 :=
  Function.extend_apply' (f := (Subtype.val : K.rays c → K.Ray)) (g := a) (e' := 0) r
    (fun ⟨s, hs⟩ => h (hs ▸ s.2))

/-- The label of a generator: its extension by zero to all rays, or its ray. -/
private noncomputable def genLabel (Δ : K.Subdivision) (c : K.Cell) :
    FanGen Δ c ⊕ K.rays c → (K.Ray → ℤ) ⊕ K.Ray :=
  Sum.map (fun a => extendAll a.1) Subtype.val

/-- The height of a generator: a multiple of the coordinate sum plus a value of the label. -/
private noncomputable def genHeight (Δ : K.Subdivision) (N : ℕ) (F : (K.Ray → ℤ) ⊕ K.Ray → ℤ)
    (c : K.Cell) (j : FanGen Δ c ⊕ K.rays c) : ℝ :=
  Sum.elim (fun a => N * ∑ r, K.cellLattice c a.1 r) (fun _ => 0) j + F (genLabel Δ c j)

/-- The sum of the coordinates outside a face. -/
private noncomputable def offFace (c d : K.Cell) : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ :=
  open Classical in
  (∑ r : K.rays c, if r.1 ∈ K.rays d then 0 else LinearMap.proj r).comp
    (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)

omit [∀ c : K.Cell, Fintype (K.rays c)] [∀ c : K.Cell, DecidableEq (K.rays c)] in
private theorem genLabel_injective (c : K.Cell) : Function.Injective (genLabel Δ c) := by
  refine Sum.map_injective.2 ⟨fun a b hab => Subtype.ext (funext fun r => ?_),
    Subtype.val_injective⟩
  have h : extendAll a.1 r.1 = extendAll b.1 r.1 := congrFun hab r.1
  rwa [extendAll_of_mem _ r.2, extendAll_of_mem _ r.2] at h

omit [∀ c : K.Cell, DecidableEq (K.rays c)] in
private theorem offFace_nonneg_and_eq_zero_iff (c d : K.Cell) {p : (K.rays c → ℝ) × ℝ}
    (hp : 0 ≤ p.1) : 0 ≤ offFace c d p ∧
      (offFace c d p = 0 ↔ ∀ r : K.rays c, r.1 ∉ K.rays d → p.1 r = 0) := by
  classical
  have h1 : offFace c d p = ∑ r : K.rays c, if r.1 ∈ K.rays d then 0 else p.1 r := by
    rw [offFace, LinearMap.comp_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> rfl
  have h2 : ∀ r ∈ Finset.univ, 0 ≤ if (r : K.rays c).1 ∈ K.rays d then 0 else p.1 r := by
    intro r _
    split_ifs
    · exact le_rfl
    · exact hp r
  rw [h1]
  refine ⟨Finset.sum_nonneg h2, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg h2]
  refine ⟨fun h r hr => ?_, fun h r _ => ?_⟩
  · have h3 := h r (Finset.mem_univ r)
    rwa [ite_eq_right hr] at h3
  · split_ifs with hr
    · rfl
    · exact h r hr

omit [∀ c : K.Cell, DecidableEq (K.rays c)] in
private theorem offFace_eq_zero_of_supported (c d : K.Cell) {p : (K.rays c → ℝ) × ℝ}
    (hp : ∀ r : K.rays c, r.1 ∉ K.rays d → p.1 r = 0) : offFace c d p = 0 := by
  classical
  rw [offFace, LinearMap.comp_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact hp r hr

omit [∀ c : K.Cell, Fintype (K.rays c)] [∀ c : K.Cell, DecidableEq (K.rays c)] in
private theorem cellLattice_gen_nonneg {c : K.Cell} (a : FanGen Δ c) :
    0 ≤ K.cellLattice c a.1 := fun r => Int.cast_nonneg (nonneg_of_hull_mem a.2.2 r)

omit [∀ c : K.Cell, Fintype (K.rays c)] in
private theorem genVec_nonneg (ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ) (c : K.Cell)
    (j : FanGen Δ c ⊕ K.rays c) : 0 ≤ (genVec Δ ψ c j).1 := by
  rcases j with a | r
  · exact cellLattice_gen_nonneg a
  · exact Pi.single_nonneg.2 zero_le_one

omit [∀ c : K.Cell, DecidableEq (K.rays c)] in
private theorem sum_faceExtend {c d : K.Cell} (h : K.rays d ⊆ K.rays c) (v : K.rays d → ℝ) :
    ∑ r, ConeComplex.faceExtend h v r = ∑ r, v r := by
  refine (Fintype.sum_of_injective (Set.inclusion h) (Set.inclusion_injective h) _ _
    (fun r hr => ?_) fun r => ?_).symm
  · rw [ConeComplex.faceExtend_apply]
    exact dite_eq_right fun hrd => hr ⟨⟨r.1, hrd⟩, rfl⟩
  · rw [ConeComplex.faceExtend_apply]
    symm
    exact dite_eq_left r.2

/-- A generator over a face cell and its extension by zero have corresponding vectors and equal
heights. -/
private theorem genVec_inl_face {ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ}
    (hface : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v))
    {c d : K.Cell} (h : K.rays d ⊆ K.rays c) (hdc : K.faceLE d c) (N : ℕ)
    (F : (K.Ray → ℤ) ⊕ K.Ray → ℤ) {a : FanGen Δ c} {a' : FanGen Δ d}
    (ha : a.1 = ConeComplex.faceExtendInt h a'.1) :
    genVec Δ ψ c (.inl a) =
        (ConeComplex.faceExtend h).prodMap LinearMap.id (genVec Δ ψ d (.inl a')) ∧
      genHeight Δ N F c (.inl a) = genHeight Δ N F d (.inl a') := by
  classical
  have h1 : K.cellLattice c a.1 = ConeComplex.faceExtend h (K.cellLattice d a'.1) := by
    rw [ha, cellLattice_faceExtendInt]
  have h2 : ψ c (K.cellLattice c a.1) = ψ d (K.cellLattice d a'.1) := by
    rw [hface c d h hdc _ (cellLattice_gen_nonneg a) fun r hr => ?_, h1,
      ConeComplex.funLeft_faceExtend]
    rw [h1, ConeComplex.faceExtend_apply]
    exact dite_eq_right hr
  have h3 : genLabel Δ c (.inl a) = genLabel Δ d (.inl a') := by
    refine congrArg Sum.inl (funext fun r => ?_)
    change extendAll a.1 r = extendAll a'.1 r
    by_cases hrd : r ∈ K.rays d
    · rw [extendAll_of_mem _ (h hrd), extendAll_of_mem _ hrd, ha, ConeComplex.faceExtendInt_apply]
      exact dite_eq_left hrd
    · rw [extendAll_of_notMem _ hrd]
      by_cases hrc : r ∈ K.rays c
      · rw [extendAll_of_mem _ hrc, ha, ConeComplex.faceExtendInt_apply]
        exact dite_eq_right hrd
      · exact extendAll_of_notMem _ hrc
  refine ⟨Prod.ext h1 h2, ?_⟩
  change N * ∑ r, K.cellLattice c a.1 r + (F _ : ℝ) = N * ∑ r, K.cellLattice d a'.1 r + (F _ : ℝ)
  rw [h3, h1, sum_faceExtend]

/-- A unit vector over a face cell and the corresponding unit vector have corresponding vectors and
equal heights. -/
private theorem genVec_inr_face (ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ) {c d : K.Cell}
    (h : K.rays d ⊆ K.rays c) (N : ℕ) (F : (K.Ray → ℤ) ⊕ K.Ray → ℤ) (r : K.rays d) :
    genVec Δ ψ c (.inr (Set.inclusion h r)) =
        (ConeComplex.faceExtend h).prodMap LinearMap.id (genVec Δ ψ d (.inr r)) ∧
      genHeight Δ N F c (.inr (Set.inclusion h r)) = genHeight Δ N F d (.inr r) := by
  refine ⟨Prod.ext (funext fun s => ?_) rfl, rfl⟩
  change (Pi.single (Set.inclusion h r) 1 : K.rays c → ℝ) s =
    ConeComplex.faceExtend h (Pi.single r 1) s
  rw [ConeComplex.faceExtend_apply, Pi.single_apply]
  by_cases hs : s.1 ∈ K.rays d
  · rw [dite_eq_left hs, Pi.single_apply]
    refine ite_congr (propext ⟨fun h' => ?_, fun h' => ?_⟩) (fun _ => rfl) fun _ => rfl
    · have h2 : s.1 = r.1 := congrArg Subtype.val h'
      exact Subtype.ext h2
    · have h2 : s.1 = r.1 := congrArg Subtype.val h'
      exact Subtype.ext h2
  · rw [dite_eq_right hs]
    refine ite_eq_right fun h' => hs ?_
    have h2 : s.1 = r.1 := congrArg Subtype.val h'
    exact h2 ▸ r.2

/-- Every generator over a face cell comes from a generator over the larger cell. -/
private theorem exists_gen_of_face {ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ}
    (hface : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v))
    {c d : K.Cell} (h : K.rays d ⊆ K.rays c) (hdc : K.faceLE d c) (N : ℕ)
    (F : (K.Ray → ℤ) ⊕ K.Ray → ℤ) (j : FanGen Δ d ⊕ K.rays d) :
    ∃ i, genVec Δ ψ c i = (ConeComplex.faceExtend h).prodMap LinearMap.id (genVec Δ ψ d j) ∧
      genHeight Δ N F c i = genHeight Δ N F d j := by
  rcases j with a | r
  · exact ⟨.inl ⟨ConeComplex.faceExtendInt h a.1, (isPrimitive_faceExtendInt_iff h _).2 a.2.1,
      (hull_faceExtendInt_mem_iff h hdc _).2 a.2.2⟩, genVec_inl_face hface h hdc N F rfl⟩
  · exact ⟨_, genVec_inr_face ψ h N F r⟩

/-- A generator over a cell with coordinates in a face comes from a generator over the face. -/
private theorem exists_face_gen {ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ}
    (hface : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v))
    {c d : K.Cell} (h : K.rays d ⊆ K.rays c) (hdc : K.faceLE d c) (N : ℕ)
    (F : (K.Ray → ℤ) ⊕ K.Ray → ℤ) (i : FanGen Δ c ⊕ K.rays c)
    (hi : ∀ r : K.rays c, r.1 ∉ K.rays d → (genVec Δ ψ c i).1 r = 0) :
    ∃ j, genVec Δ ψ c i = (ConeComplex.faceExtend h).prodMap LinearMap.id (genVec Δ ψ d j) ∧
      genHeight Δ N F c i = genHeight Δ N F d j := by
  rcases i with a | r
  · have ha : a.1 = ConeComplex.faceExtendInt h fun r => a.1 (Set.inclusion h r) := by
      funext r
      rw [ConeComplex.faceExtendInt_apply]
      by_cases hr : r.1 ∈ K.rays d
      · symm
        exact dite_eq_left hr
      · rw [dite_eq_right hr]
        exact Int.cast_injective (α := ℝ) ((hi r hr).trans Int.cast_zero.symm)
    have h2 := a.2
    rw [ha] at h2
    exact ⟨.inl ⟨_, (isPrimitive_faceExtendInt_iff h _).1 h2.1,
      (hull_faceExtendInt_mem_iff h hdc _).1 h2.2⟩, genVec_inl_face hface h hdc N F ha⟩
  · have hr : r.1 ∈ K.rays d := by
      by_contra hr
      have h1 : (Pi.single r 1 : K.rays c → ℝ) r = 0 := hi r hr
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    exact ⟨.inr ⟨r.1, hr⟩, genVec_inr_face ψ h N F ⟨r.1, hr⟩⟩

end Generators

/-- Normalised support function and simplicial graph fan for a regular projective subdivision:
there is a compatible strictly convex integral support function `ψ`, nonpositive on every
orthant, and a simplicial face-compatible family of fans in the height spaces whose support in
each cell is the prism between the graph of `ψ` and the zero section, every cone lying in a
prism cone over a subdivision cone and an orthant face containing it, and no cone in the graph
of `ψ` projecting outside the subdivision and no cone in `t = 0` projecting outside the
orthant faces; moreover an exhibited face-compatible integral support function `Ψ₀` on the
height spaces has exactly the cones of this fan as its maximal domains of linearity on the
support; the trivial subdivision (faces of each orthant) also exists. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists"]
theorem ConeComplex.projectiveCobordismGraphFan {K : ConeComplex.{u}} (Δ : K.Subdivision)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (hproj : Δ.IsProjective) :
    ∃ ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ,
      (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
          ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v)) ∧
      (∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ,
        (∀ n : K.rays c → ℤ, ∃ k : ℤ, m (K.cellLattice c n) = k) ∧
        ∀ v : K.rays c → ℝ, 0 ≤ v → m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ)) ∧
      (∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v → ψ c v ≤ 0) ∧
      ∃ Bfan : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c),
        (∀ c, ∀ σ ∈ (Bfan c).cones, σ.IsSimplicial) ∧
        (∀ c, (Bfan c).support =
          {p : (K.rays c → ℝ) × ℝ | 0 ≤ p.1 ∧ ψ c p.1 ≤ p.2 ∧ p.2 ≤ 0}) ∧
        (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
          (Bfan d).cones =
            (fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id)) ''
              {σ | σ ∈ (Bfan c).cones ∧
                ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0}) ∧
        (∀ c, ∀ σ ∈ (Bfan c).cones, ∃ σΔ ∈ (Δ.fan c).cones,
          ∃ τ : PointedCone ℝ (K.rays c → ℝ),
            τ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ)) ∧
            (σΔ : Set (K.rays c → ℝ)) ⊆ (τ : Set (K.rays c → ℝ)) ∧
            σ ≤ PointedCone.hull ℝ
              ((fun v => (v, ψ c v)) '' (σΔ : Set (K.rays c → ℝ)) ∪
                (fun v => (v, (0 : ℝ))) '' (τ : Set (K.rays c → ℝ)))) ∧
        (∀ c, ∀ σ ∈ (Bfan c).cones, (∀ p ∈ σ, p.2 = ψ c p.1) →
          σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ (Δ.fan c).cones) ∧
        (∀ c, ∀ σ ∈ (Bfan c).cones, (∀ p ∈ σ, p.2 = 0) →
          (σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsFaceOf
            (PointedCone.positive ℝ (K.rays c → ℝ))) ∧
        (∃ Ψ₀ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ,
          (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
            ∀ v ∈ (Bfan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
              Ψ₀ c v = Ψ₀ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id v)) ∧
          ∀ c, ∀ σ ∈ (Bfan c).cones, ∃ m : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ,
            (∀ n : (K.rays c → ℤ) × ℤ, ∃ k : ℤ, m (K.heightLattice c n) = k) ∧
            ∀ v ∈ (Bfan c).support, m v ≤ Ψ₀ c v ∧ (m v = Ψ₀ c v ↔ v ∈ σ)) ∧
      ∃ U : K.Subdivision, ∀ c, (U.fan c).cones =
        {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))} := by
  classical
  obtain ⟨hcell, hray, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have := Fintype.ofFinite K.Cell
  let _ : ∀ c : K.Cell, Fintype (K.rays c) := fun c => Fintype.ofFinite _
  obtain ⟨ψ, hface, hψ, hneg⟩ := hproj.exists_negative
  have : ∀ c, Finite (FanGen Δ c) := fun c => (fanGenerators_finite (Δ.fan c)).to_subtype
  have hS : ∀ c (v : K.rays c → ℝ), 0 ≤ v → ∃ σ ∈ (Δ.fan c).cones, v ∈ σ := fun c v hv => by
    refine ((Δ.fan c).mem_support).1 ?_
    rw [Δ.support_eq c]
    exact (PointedCone.mem_positive ℝ _).2 hv
  have hSnn : ∀ c, ∀ σ ∈ (Δ.fan c).cones, ∀ v ∈ σ, 0 ≤ v := fun c σ hσ v hv => by
    have h1 := (Δ.fan c).subset_support hσ hv
    rw [Δ.support_eq c] at h1
    exact (PointedCone.mem_positive ℝ _).1 h1
  have hu : ∀ c, ∀ σ ∈ (Δ.fan c).cones, σ = PointedCone.hull ℝ
      ((fun a : FanGen Δ c => K.cellLattice c a.1) '' {a | K.cellLattice c a.1 ∈ σ}) := by
    intro c σ hσ
    refine (hull_fanGenerators (hΔ c) hσ).symm.trans (congrArg _ ?_)
    ext v
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨a, h1⟩, h2, rfl⟩
    · rintro ⟨a, h1, rfl⟩
      exact ⟨a.1, ⟨a.2, h1⟩, rfl⟩
  have hψ' : ∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ, ∀ v, 0 ≤ v →
      m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ) := fun c σ hσ => (hψ c σ hσ).imp fun m hm => hm.2
  have hint : ∀ c (a : FanGen Δ c), ∃ k : ℤ, ψ c (K.cellLattice c a.1) = k := fun c a => by
    obtain ⟨m, hm1, hm2⟩ := hψ c _ a.2.2
    obtain ⟨k, hk⟩ := hm1 a.1
    exact ⟨k, ((hm2 _ (cellLattice_gen_nonneg a)).2.2 (PointedCone.subset_hull rfl)).symm.trans hk⟩
  have hune : ∀ c (a : FanGen Δ c), a.1 ≠ 0 := fun c a => a.2.1.ne_zero
  have hune' : ∀ c (a : FanGen Δ c), K.cellLattice c a.1 ≠ 0 := fun c a h =>
    hune c a ((Δ.fan c).lattice.injective (h.trans (map_zero _).symm))
  obtain ⟨N, F, hNF⟩ := exists_prism_heights (C := K.Cell) (A := FanGen Δ)
    (R := fun c => K.rays c) (u := fun c a => K.cellLattice c a.1)
    (S := fun c => (Δ.fan c).cones) (ψ := ψ) hS hu (fun c => cellLattice_gen_nonneg) hψ' hneg
    (genLabel Δ) genLabel_injective
  have hgood : ∀ c (m : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ),
      (∀ j, m (genVec Δ ψ c j) ≤ genHeight Δ N F c j) →
      LinearIndependent ℝ (fun j : {j // m (genVec Δ ψ c j) = genHeight Δ N F c j} =>
        genVec Δ ψ c j) ∧
      ∃ σ ∈ (Δ.fan c).cones, ∀ a : FanGen Δ c,
        m (genVec Δ ψ c (.inl a)) = genHeight Δ N F c (.inl a) → K.cellLattice c a.1 ∈ σ :=
    fun c m hm => hNF c m hm
  have hωint : ∀ c j, ∃ k : ℤ, genHeight Δ N F c j = k := by
    rintro c (a | r)
    · refine ⟨N * ∑ r, a.1 r + F (genLabel Δ c (.inl a)), ?_⟩
      push_cast
      rfl
    · exact ⟨F (genLabel Δ c (.inr r)), zero_add _⟩
  choose B hB1 hB2 hB3 Ψ D hD hΨ hΨint using fun c => exists_prism_fan
    (a := fun a : FanGen Δ c => a.1) (S := (Δ.fan c).cones) (ψ := ψ c) (hS c) (hu c)
    cellLattice_gen_nonneg (hune c) (hψ' c) (hneg c) (hint c)
    ((Δ.fan c).lattice.prod TauCeti.Toric.isIntegralLattice_castAddHom) (x := genVec Δ ψ c) rfl
    (ω := genHeight Δ N F c) (hωint c) fun m hm => (hgood c m hm).1
  have hBnn : ∀ c, ∀ p ∈ (B c).support, 0 ≤ p.1 := fun c p hp => by
    rw [hB3 c] at hp
    exact hp.1
  refine ⟨ψ, hface, hψ, fun c v hv => ?_, B, hB2, hB3, fun c d h hdc => ?_, fun c κ hκ => ?_,
    fun c κ hκ hgr => ?_, fun c κ hκ h0 => ?_,
    ⟨fun c p => ((∏ c, D c : ℕ) : ℝ) * Ψ c p, fun c d h hdc p hp hsupp => ?_, fun c κ hκ =>
      hΨint c _ (Finset.prod_pos fun c _ => hD c) (Finset.dvd_prod_of_mem D (Finset.mem_univ c))
        κ hκ⟩, ?_⟩
  · by_cases hv0 : v = 0
    · subst hv0
      obtain ⟨σ, hσ, h0⟩ := hS c 0 le_rfl
      obtain ⟨m, hm⟩ := hψ' c σ hσ
      rw [← (hm 0 le_rfl).2.2 h0, map_zero]
    · exact (hneg c v hv hv0).le
  · have h1 := lowerFaceCones_restrict (x := genVec Δ ψ c) (ω := genHeight Δ N F c)
      (y := genVec Δ ψ d) (ω' := genHeight Δ N F d)
      (ρ := (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
      (e := (ConeComplex.faceExtend h).prodMap LinearMap.id) (g := offFace c d)
      (fun v => Prod.ext (ConeComplex.funLeft_faceExtend h v.1) rfl)
      (fun i => (offFace_nonneg_and_eq_zero_iff c d (genVec_nonneg ψ c i)).1)
      (fun v => ?_) (exists_gen_of_face hface h hdc N F)
      fun i hi => exists_face_gen hface h hdc N F i
        ((offFace_nonneg_and_eq_zero_iff c d (genVec_nonneg ψ c i)).2.1 hi)
    · refine ((Set.ext (hB1 d) : (B d).cones = {κ' | _}).trans h1).trans (congrArg _ ?_)
      ext κ
      constructor
      · rintro ⟨hκ, h2⟩
        have hκ' := (hB1 c κ).2 hκ
        exact ⟨hκ', fun p hp => (offFace_nonneg_and_eq_zero_iff c d
          (hBnn c p ((B c).subset_support hκ' hp))).2.1 (h2 p hp)⟩
      · rintro ⟨hκ, h2⟩
        exact ⟨(hB1 c κ).1 hκ, fun p hp => (offFace_nonneg_and_eq_zero_iff c d
          (hBnn c p ((B c).subset_support hκ hp))).2.2 (h2 p hp)⟩
    · refine (offFace_eq_zero_of_supported c d fun r hr => ?_)
      change ConeComplex.faceExtend h v.1 r = 0
      rw [ConeComplex.faceExtend_apply]
      exact dite_eq_right hr
  · obtain ⟨m, hm, rfl⟩ := (hB1 c κ).1 hκ
    obtain ⟨-, σ, hσ, hmσ⟩ := hgood c m hm
    exact ⟨σ, hσ, _, PointedCone.IsFaceOf.refl _,
      fun v hv => (PointedCone.mem_positive ℝ _).2 (hSnn c σ hσ v hv),
      hull_prismGen_le (u := fun a : FanGen Δ c => K.cellLattice c a.1) hmσ⟩
  · obtain ⟨m, hm, rfl⟩ := (hB1 c κ).1 hκ
    obtain ⟨-, σ, hσ, hmσ⟩ := hgood c m hm
    have h1 := map_fst_hull_prismGen_of_graph (u := fun a : FanGen Δ c => K.cellLattice c a.1)
      (hneg c) hgr
    refine h1 ▸ ?_
    have h2 := hull_mem_of_subset_fanGenerators (hΔ c) hσ
      (A := Subtype.val '' {a : FanGen Δ c |
        m (genVec Δ ψ c (.inl a)) = genHeight Δ N F c (.inl a)}) (by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a.2, hmσ a ha⟩)
    rw [Set.image_image] at h2
    exact h2
  · obtain ⟨m, hm, rfl⟩ := (hB1 c κ).1 hκ
    exact map_fst_hull_prismGen_of_zero (u := fun a : FanGen Δ c => K.cellLattice c a.1)
      (hneg c) cellLattice_gen_nonneg (hune' c) h0
  · obtain ⟨κ, hκ, hpκ⟩ := ((B c).mem_support).1 hp
    obtain ⟨m, hm, rfl⟩ := (hB1 c κ).1 hκ
    obtain ⟨h1, h2⟩ := admissible_restrict (x := genVec Δ ψ c) (ω := genHeight Δ N F c)
      (y := genVec Δ ψ d) (ω' := genHeight Δ N F d)
      (ρ := (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
      (e := (ConeComplex.faceExtend h).prodMap LinearMap.id) (g := offFace c d)
      (fun v => Prod.ext (ConeComplex.funLeft_faceExtend h v.1) rfl)
      (fun i => (offFace_nonneg_and_eq_zero_iff c d (genVec_nonneg ψ c i)).1)
      (exists_gen_of_face hface h hdc N F)
      (fun i hi => exists_face_gen hface h hdc N F i
        ((offFace_nonneg_and_eq_zero_iff c d (genVec_nonneg ψ c i)).2.1 hi)) hm
    obtain ⟨h3, h4⟩ := h2 p hpκ
      ((offFace_nonneg_and_eq_zero_iff c d (hBnn c p hp)).2.2 hsupp)
    have h5 := (B d).subset_support ((hB1 d _).2 ⟨_, h1, rfl⟩) h3
    have h6 := (hΨ c m hm p hp).2.2 hpκ
    have h7 := (hΨ d _ h1 _ h5).2.2 h3
    rw [LinearMap.comp_apply, h4] at h7
    exact congrArg _ (h6.symm.trans h7)
  · obtain ⟨U, -, -, hU⟩ := Δ.exists_trivial_cones
    exact ⟨U, hU⟩

end HodgeAtoms
