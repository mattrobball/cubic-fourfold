module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Algebra.Module.Primitive.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Extending cones by zero to a larger cell

Let `c₀` be a face of a cell `c` of a cone complex. Extension by zero carries vectors, lattice
points and cones over `c₀` to `c`. For the fans of a cobordism, a cone over `c` restricts to a
cone over `c₀` exactly when it is the extension of it.
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

variable {K : ConeComplex.{u}} {c₀ c : K.Cell}

/-- Extension by zero is injective. -/
theorem extendByZero_injective (h : K.rays c₀ ⊆ K.rays c) :
    Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)) := fun v w hvw =>
  funext fun r => by
    have h1 := congrFun hvw (Set.inclusion h r)
    exact ((Set.inclusion_injective h).extend_apply v 0 r).symm.trans
      (h1.trans ((Set.inclusion_injective h).extend_apply w 0 r))

/-- Extension by zero of lattice points: it keeps primitive vectors primitive and is compatible with
the lattices of the cells. -/
theorem exists_extend_lattice (h : K.rays c₀ ⊆ K.rays c) :
    ∃ J : (K.rays c₀ → ℤ) →+ (K.rays c → ℤ),
      (∀ m, TauCeti.IsPrimitive m → TauCeti.IsPrimitive (J m)) ∧
      ∀ m, K.cellLattice c (J m) =
        Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h) (K.cellLattice c₀ m) := by
  have hinc : Function.Injective (Set.inclusion h) := Set.inclusion_injective h
  refine ⟨(Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion h)).toAddMonoidHom,
    fun m hm => ?_, fun m => funext fun r => ?_⟩
  · refine TauCeti.IsPrimitive.of_map (g := LinearMap.funLeft ℤ ℤ (Set.inclusion h)) ?_
    have h1 : LinearMap.funLeft ℤ ℤ (Set.inclusion h)
        ((Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion h)).toAddMonoidHom m) = m :=
      funext fun r => hinc.extend_apply m 0 r
    rwa [h1]
  · by_cases hr : ∃ a, Set.inclusion h a = r
    · obtain ⟨a, rfl⟩ := hr
      have h1 := hinc.extend_apply m 0 a
      have h2 := hinc.extend_apply (K.cellLattice c₀ m) 0 a
      exact (congrArg (Int.cast : ℤ → ℝ) h1).trans h2.symm
    · have h1 := Function.extend_apply' m (0 : K.rays c → ℤ) r hr
      have h2 := Function.extend_apply' (K.cellLattice c₀ m) (0 : K.rays c → ℝ) r hr
      exact ((congrArg (Int.cast : ℤ → ℝ) h1).trans Int.cast_zero).trans h2.symm

/-- The points of an extended cone vanish outside `c₀`, and it restricts to the original cone. -/
theorem map_restrict_extend (h : K.rays c₀ ⊆ K.rays c)
    (y : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) :
    (∀ v ∈ y.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id),
      ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v.1 r = 0) ∧
    (y.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)).map
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = y := by
  have key : ∀ v : (K.rays c₀ → ℝ) × ℝ,
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
        (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) v) = v :=
    fun v => Prod.ext (funext fun r => (Set.inclusion_injective h).extend_apply v.1 0 r) rfl
  refine ⟨fun v hv r hr => ?_, SetLike.ext fun v => ⟨fun hv => ?_, fun hv => PointedCone.mem_map.2
    ⟨_, PointedCone.mem_map.2 ⟨v, hv, rfl⟩, key v⟩⟩⟩
  · obtain ⟨w, -, rfl⟩ := PointedCone.mem_map.1 hv
    refine Function.extend_apply' _ (0 : K.rays c → ℝ) r ?_
    rintro ⟨a, rfl⟩
    exact hr a.2
  · obtain ⟨_, hw', rfl⟩ := PointedCone.mem_map.1 hv
    obtain ⟨w, hw, rfl⟩ := PointedCone.mem_map.1 hw'
    exact (key w).symm ▸ hw

/-- Extending twice is extending once. -/
theorem map_extend_extend {c₁ : K.Cell} (h : K.rays c₀ ⊆ K.rays c) (h' : K.rays c ⊆ K.rays c₁)
    (y : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) :
    (y.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)).map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h')).prodMap LinearMap.id) =
    y.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion (h.trans h'))).prodMap
      LinearMap.id) := by
  have key : ∀ v : K.rays c₀ → ℝ, Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h')
      (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h) v) =
        Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion (h.trans h')) v := by
    intro v
    funext r
    by_cases hr : r.1 ∈ K.rays c
    · refine ((Set.inclusion_injective h').extend_apply
        (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h) v) 0 ⟨r.1, hr⟩).trans ?_
      by_cases hr' : r.1 ∈ K.rays c₀
      · exact ((Set.inclusion_injective h).extend_apply v 0 ⟨r.1, hr'⟩).trans
          ((Set.inclusion_injective (h.trans h')).extend_apply v 0 ⟨r.1, hr'⟩).symm
      · refine (Function.extend_apply' v (0 : K.rays c → ℝ) _ ?_).trans
          (Function.extend_apply' v (0 : K.rays c₁ → ℝ) _ ?_).symm
        · rintro ⟨a, ha⟩
          exact hr' ((congrArg Subtype.val ha) ▸ a.2)
        · rintro ⟨a, ha⟩
          exact hr' ((congrArg Subtype.val ha) ▸ a.2)
    · refine (Function.extend_apply' (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h) v)
        (0 : K.rays c₁ → ℝ) _ ?_).trans
        (Function.extend_apply' v (0 : K.rays c₁ → ℝ) _ ?_).symm
      · rintro ⟨a, ha⟩
        exact hr ((congrArg Subtype.val ha) ▸ a.2)
      · rintro ⟨a, ha⟩
        exact hr ((congrArg Subtype.val ha) ▸ h a.2)
  refine SetLike.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨_, hu, rfl⟩ := PointedCone.mem_map.1 hw
    obtain ⟨p, hp, rfl⟩ := PointedCone.mem_map.1 hu
    exact PointedCone.mem_map.2 ⟨p, hp, Prod.ext (key p.1).symm rfl⟩
  · obtain ⟨p, hp, rfl⟩ := PointedCone.mem_map.1 hw
    exact PointedCone.mem_map.2 ⟨_, PointedCone.mem_map.2 ⟨p, hp, rfl⟩, Prod.ext (key p.1) rfl⟩

/-- The common points of the extensions of two cones over different cells do not depend on the cell
to which both are extended. -/
theorem comap_extend_le {a b c' : K.Cell} (ha : K.rays a ⊆ K.rays c) (hb : K.rays b ⊆ K.rays c)
    (ha' : K.rays a ⊆ K.rays c') (hb' : K.rays b ⊆ K.rays c')
    (y : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) :
    (y.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion ha)).prodMap LinearMap.id)).comap
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hb)).prodMap LinearMap.id) ≤
      (y.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion ha')).prodMap
        LinearMap.id)).comap
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hb')).prodMap LinearMap.id) := by
  intro p hp
  obtain ⟨t, ht, htp⟩ := PointedCone.mem_map.1 hp
  have h1 : Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion ha) t.1 =
      Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hb) p.1 := congrArg Prod.fst htp
  have h2 : t.2 = p.2 := congrArg Prod.snd htp
  have hin : ∀ {d e : K.Cell} (h : K.rays d ⊆ K.rays e) (u : K.rays d → ℝ) (r : K.rays e)
      (hr : r.1 ∈ K.rays d), Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h) u r =
        u ⟨r.1, hr⟩ := fun h u r hr => (Set.inclusion_injective h).extend_apply u 0 ⟨r.1, hr⟩
  have hout : ∀ {d e : K.Cell} (h : K.rays d ⊆ K.rays e) (u : K.rays d → ℝ) (r : K.rays e),
      r.1 ∉ K.rays d → Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h) u r = 0 := by
    intro d e h u r hr
    refine Function.extend_apply' u (0 : K.rays e → ℝ) r ?_
    rintro ⟨q, rfl⟩
    exact hr q.2
  refine PointedCone.mem_map.2 ⟨t, ht, Prod.ext (funext fun r => ?_) h2⟩
  change Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion ha') t.1 r =
    Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hb') p.1 r
  by_cases hra : r.1 ∈ K.rays a <;> by_cases hrb : r.1 ∈ K.rays b
  · have h3 := congrFun h1 ⟨r.1, ha hra⟩
    rw [hin ha _ _ hra, hin hb _ _ hrb] at h3
    rw [hin ha' _ _ hra, hin hb' _ _ hrb, h3]
  · have h3 := congrFun h1 ⟨r.1, ha hra⟩
    rw [hin ha _ _ hra, hout hb _ _ hrb] at h3
    rw [hin ha' _ _ hra, hout hb' _ _ hrb, h3]
  · have h3 := congrFun h1 ⟨r.1, hb hrb⟩
    rw [hout ha _ _ hra, hin hb _ _ hrb] at h3
    rw [hout ha' _ _ hra, hin hb' _ _ hrb, h3]
  · rw [hout ha' _ _ hra, hout hb' _ _ hrb]

namespace ConeComplex.Cobordism

variable {B : K.Cobordism}

/-- A cell cone restricts to another one exactly when it is its extension by zero. -/
@[blueprint "cell_cone_restriction_iff_extension"]
theorem CellCone.isFaceRestriction_iff_eq_map {x y : B.CellCone} :
    x.IsFaceRestriction y ↔ K.faceLE y.cell x.cell ∧ ∃ h : K.rays y.cell ⊆ K.rays x.cell,
      x.cone = y.cone.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) := by
  rw [CellCone.isFaceRestriction_iff]
  refine and_congr_right fun _ => exists_congr fun h => ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
  · rw [h2, Eρτ_aux _ _ h _ h1]
  · rw [h1]
    exact ⟨(map_restrict_extend h y.cone).1, (map_restrict_extend h y.cone).2.symm⟩

/-- The extension of a cone of a cobordism over `c₀` is a cone of it over `c`, and a cone over `c`
is an extension only of cones of the cobordism. -/
theorem map_extend_mem_iff (hc : K.faceLE c₀ c) (h : K.rays c₀ ⊆ K.rays c)
    {y : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} :
    y.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ∈
      (B.fan c).cones ↔ y ∈ (B.fan c₀).cones := by
  rw [B.face_compat c c₀ h hc]
  constructor
  · intro hy
    exact ⟨_, ⟨hy, (map_restrict_extend h y).1⟩, (map_restrict_extend h y).2⟩
  · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
    have h1 := Eρτ_aux _ _ h _ hxv
    exact h1.symm ▸ hx

/-- Generators of a cone of a cobordism: an independent family spanning it. -/
theorem exists_generators {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hη : η ∈ (B.fan c).cones) :
    ∃ (m : ℕ) (g : Fin m → (K.rays c → ℝ) × ℝ), LinearIndependent ℝ g ∧
      η = PointedCone.hull ℝ (Set.range g) := by
  obtain ⟨s, hs, hli, hsη⟩ := B.isSimplicial c η hη
  have : Fintype s := hs.fintype
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun k => (e.symm k).1, ?_, ?_⟩
  · exact (hli : LinearIndependent ℝ fun x : s => (x : (K.rays c → ℝ) × ℝ)).comp _ e.symm.injective
  · rw [← hsη]
    congr 1
    ext v
    exact ⟨fun hv => ⟨e ⟨v, hv⟩, by simp⟩, by rintro ⟨k, rfl⟩; exact (e.symm k).2⟩

/-- Every independent family spanning a cone of a cobordism lies over primitive lattice vectors. -/
theorem exists_primitive_of_generators {ι : Type*} [Fintype ι]
    {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hη : η ∈ (B.fan c).cones)
    {g : ι → (K.rays c → ℝ) × ℝ} (hg : LinearIndependent ℝ g)
    (hηg : η = PointedCone.hull ℝ (Set.range g)) :
    ∃ (n : ι → K.rays c → ℤ) (β : ι → ℝ), (∀ k, TauCeti.IsPrimitive (n k)) ∧ (∀ k, 0 < β k) ∧
      ∀ k, K.cellLattice c (n k) = β k • (g k).1 := by
  classical
  have hs := B.isSimplicial c η hη
  have ht := (B.fan c).isToricCone hη
  let := ToricRay.finite_of_fg ht.fg
  let := Fintype.ofFinite (ToricRay η)
  choose gen hgen using fun ρ : ToricRay η => exists_mem_toricRay_ne_zero ρ
  obtain ⟨n, hn⟩ := linkMult_exists_primGen hη hs ht.salient hgen
  have hli : LinearIndependent ℝ gen := linearIndependent_rayGen_of_isSimplicial hs ht.salient hgen
  have hηgen : η = PointedCone.hull ℝ (Set.range gen) :=
    hull_range_rayGen_of_isSimplicial hs ht.salient hgen
  choose b γ hγ hbγ _ using fun a : ι => exists_smul_of_hull_range_eq hli hg (hηgen.symm.trans hηg) a
  choose β hβ hnβ using fun ρ => (hn ρ).2
  refine ⟨fun k => n (b k), fun k => β (b k) * γ k, fun k => (hn _).1,
    fun k => mul_pos (hβ _) (hγ k), fun k => ?_⟩
  rw [hnβ, hbγ, mul_smul]
  rfl

/-- A vector with positive coefficients on the generators of a cone lies in no proper face. -/
theorem not_mem_of_pos_coeff {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] {g : ι → V}
    {δ : PointedCone ℝ V} (hδ : δ = PointedCone.hull ℝ (Set.range g)) {a : ι → ℝ}
    (ha : ∀ k, 0 < a k) {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf δ) (hne : τ ≠ δ) :
    ∑ k, a k • g k ∉ τ := by
  intro hmem
  refine hne (le_antisymm hτ.le ?_)
  rw [hδ]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  exact hτ.mem_of_sum_smul_mem (fun k => hδ ▸ PointedCone.subset_hull ⟨k, rfl⟩)
    (fun k => (ha k).le) hmem k (ha k)

end ConeComplex.Cobordism

end HodgeAtoms
