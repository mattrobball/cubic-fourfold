module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex

/-!
# API for the boundary incidence data

The subset of the space underlying a cell, the closed subset underlying a ray, and the
characterizations of the cells, the rays, the ray sets and the face relation in terms of them.
-/

public section

namespace HodgeAtoms.toroidalBoundaryComplex

universe u

variable {T : Type u} [TopologicalSpace T] {U : Set T}

/-- The subset of `T` underlying a cell (a stratum) of the boundary incidence data. -/
noncomputable def carrier (c : (toroidalBoundaryComplex T U).Cell) : Set T := c.1

/-- The boundary component labelled by a ray of the boundary incidence data. -/
noncomputable def component (r : (toroidalBoundaryComplex T U).Ray) :
    TopologicalSpace.IrreducibleCloseds T := r.1

/-- A cell is determined by its underlying subset. -/
theorem carrier_injective : Function.Injective (carrier (T := T) (U := U)) :=
  Subtype.val_injective

/-- A ray is determined by its boundary component. -/
theorem component_injective : Function.Injective (component (T := T) (U := U)) :=
  Subtype.val_injective

/-- The boundary components are the maximal irreducible closed subsets of the complement of `U`. -/
theorem range_component : Set.range (component (T := T) (U := U)) =
    {D | Maximal (fun E : TopologicalSpace.IrreducibleCloseds T => (E : Set T) ⊆ Uᶜ) D} := by
  ext D
  exact ⟨fun ⟨r, h⟩ => h ▸ r.2, fun h => ⟨⟨D, h⟩, rfl⟩⟩

/-- The strata are the connected components of the loci of points on exactly the same boundary
components. -/
theorem range_carrier : Set.range (carrier (T := T) (U := U)) =
    {Z | ∃ x : T, Z = connectedComponentIn
      {y | ∀ r : (toroidalBoundaryComplex T U).Ray, y ∈ component r ↔ x ∈ component r} x} := by
  ext Z
  exact ⟨fun ⟨c, h⟩ => h ▸ c.2, fun h => ⟨⟨Z, h⟩, rfl⟩⟩

/-- The rays of a stratum are the boundary components containing it. -/
theorem mem_rays_iff (c : (toroidalBoundaryComplex T U).Cell)
    (r : (toroidalBoundaryComplex T U).Ray) :
    r ∈ (toroidalBoundaryComplex T U).rays c ↔ carrier c ⊆ (component r : Set T) := by rfl

/-- A stratum `d` is a face of `c` when `c` lies in the closure of `d`. -/
theorem faceLE_iff (d c : (toroidalBoundaryComplex T U).Cell) :
    (toroidalBoundaryComplex T U).faceLE d c ↔ carrier c ⊆ closure (carrier d) := by rfl

/-- Every stratum is nonempty: it contains the point whose component it is. -/
theorem carrier_nonempty (c : (toroidalBoundaryComplex T U).Cell) :
    (carrier c).Nonempty := by
  obtain ⟨x, hx⟩ := c.2
  refine ⟨x, ?_⟩
  have hx' : carrier c =
      connectedComponentIn
        {y | ∀ D : (toroidalBoundaryComplex T U).Ray, y ∈ component D ↔ x ∈ component D} x :=
    hx
  rw [hx']
  exact mem_connectedComponentIn (fun D => Iff.rfl)

/-- Every point lies in a stratum: its own connected component in its level locus. -/
theorem exists_mem_carrier (x : T) :
    ∃ c : (toroidalBoundaryComplex T U).Cell, x ∈ carrier c := by
  refine ⟨⟨connectedComponentIn
    {y | ∀ D : (toroidalBoundaryComplex T U).Ray, y ∈ component D ↔ x ∈ component D} x,
    ⟨x, rfl⟩⟩, ?_⟩
  exact mem_connectedComponentIn (fun D => Iff.rfl)

/-- The rays of a stratum are the boundary components through any of its points. -/
theorem mem_rays_iff_of_mem_carrier (c : (toroidalBoundaryComplex T U).Cell)
    {x : T} (hx : x ∈ carrier c) (r : (toroidalBoundaryComplex T U).Ray) :
    r ∈ (toroidalBoundaryComplex T U).rays c ↔ x ∈ component r := by
  obtain ⟨x0, hx0⟩ := c.2
  have hxc : carrier c =
      connectedComponentIn
        {y | ∀ D : (toroidalBoundaryComplex T U).Ray, y ∈ component D ↔ x0 ∈ component D} x0 :=
    hx0
  have hpat : ∀ y ∈ carrier c, ∀ r : (toroidalBoundaryComplex T U).Ray,
      y ∈ component r ↔ x0 ∈ component r := by
    intro y hy r
    have hy2 : y ∈ connectedComponentIn
        {z | ∀ D : (toroidalBoundaryComplex T U).Ray, z ∈ component D ↔ x0 ∈ component D} x0 := by
      rw [← hxc]
      exact hy
    exact connectedComponentIn_subset _ _ hy2 r
  constructor
  · intro hr
    exact (mem_rays_iff c r).mp hr hx
  · intro hxcomp
    rw [mem_rays_iff]
    intro y hy
    exact (hpat y hy r).mpr ((hpat x hx r).mp hxcomp)

/-- A stratum is the connected component of any of its points in the locus of points
lying on exactly its boundary components. -/
theorem carrier_eq_connectedComponentIn (c : (toroidalBoundaryComplex T U).Cell)
    {x : T} (hx : x ∈ carrier c) :
    carrier c = connectedComponentIn
      {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c} x := by
  obtain ⟨x0, hx0⟩ := c.2
  have hxc : carrier c =
      connectedComponentIn
        {y | ∀ D : (toroidalBoundaryComplex T U).Ray, y ∈ component D ↔ x0 ∈ component D} x0 :=
    hx0
  have hxpat : ∀ r : (toroidalBoundaryComplex T U).Ray, x ∈ component r ↔ x0 ∈ component r := by
    intro r
    have hx2 : x ∈ connectedComponentIn
        {z | ∀ D : (toroidalBoundaryComplex T U).Ray, z ∈ component D ↔ x0 ∈ component D} x0 := by
      rw [← hxc]
      exact hx
    exact connectedComponentIn_subset _ _ hx2 r
  have hlevel : {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c} =
      {y | ∀ D : (toroidalBoundaryComplex T U).Ray, y ∈ component D ↔ x0 ∈ component D} := by
    ext y
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h r
    · exact (h r).trans ((mem_rays_iff_of_mem_carrier c hx r).trans (hxpat r))
    · exact (h r).trans ((hxpat r).symm.trans (mem_rays_iff_of_mem_carrier c hx r).symm)
  have hx' : x ∈ connectedComponentIn
      {y | ∀ D : (toroidalBoundaryComplex T U).Ray, y ∈ component D ↔ x0 ∈ component D} x0 := by
    rw [← hxc]
    exact hx
  rw [hlevel, hxc, connectedComponentIn_eq hx']

/-- A point lies in a unique stratum. -/
theorem eq_of_mem_carrier {c d : (toroidalBoundaryComplex T U).Cell} {x : T}
    (hc : x ∈ carrier c) (hd : x ∈ carrier d) : c = d := by
  apply carrier_injective
  have hlevel : {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c} =
      {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays d} := by
    ext y
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h r
    · exact (h r).trans ((mem_rays_iff_of_mem_carrier c hc r).trans
        (mem_rays_iff_of_mem_carrier d hd r).symm)
    · exact (h r).trans ((mem_rays_iff_of_mem_carrier d hd r).trans
        (mem_rays_iff_of_mem_carrier c hc r).symm)
  rw [carrier_eq_connectedComponentIn c hc, carrier_eq_connectedComponentIn d hd, hlevel]

/-- A stratum is the intersection of its closure with its level locus. -/
theorem carrier_eq_closure_inter_level (c : (toroidalBoundaryComplex T U).Cell) :
    carrier c = closure (carrier c) ∩
      {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c} := by
  obtain ⟨x, hx⟩ := carrier_nonempty c
  have hlvl : x ∈ {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c} :=
    fun r => (mem_rays_iff_of_mem_carrier c hx r).symm
  obtain ⟨F, hFclosed, hF⟩ := isClosed_induced_iff.mp
    (isClosed_connectedComponent
      (x := (⟨x, hlvl⟩ : {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c})))
  have hcar : (Subtype.val '' connectedComponent
        (⟨x, hlvl⟩ : {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c})) =
      {y | ∀ r, y ∈ component r ↔ r ∈ (toroidalBoundaryComplex T U).rays c} ∩ F := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hymem, rfl⟩
      exact ⟨hy, by have h := hymem; rw [← hF] at h; exact h⟩
    · rintro ⟨hy, hyF⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [← hF]
      exact hyF
  rw [carrier_eq_connectedComponentIn c hx, connectedComponentIn_eq_image hlvl, hcar]
  ext y
  constructor
  · intro hy
    exact ⟨subset_closure hy, hy.1⟩
  · rintro ⟨hy1, hy2⟩
    exact ⟨hy2, closure_minimal Set.inter_subset_right hFclosed hy1⟩

/-- No boundary component is contained in another boundary component. -/
theorem component_not_subset_of_ne {r r' : (toroidalBoundaryComplex T U).Ray}
    (h : r' ≠ r) : ¬ ((component r : Set T) ⊆ (component r' : Set T)) := by
  intro hsub
  have hle : component r ≤ component r' := hsub
  have hge : component r' ≤ component r := r.2.2 r'.2.1 hle
  exact h (component_injective (le_antisymm hge hle))

/-- Every boundary component is contained in the complement of `U`. -/
theorem component_subset_compl (r : (toroidalBoundaryComplex T U).Ray) :
    (component r : Set T) ⊆ Uᶜ :=
  r.2.1

/-- Maximality of boundary components: an irreducible closed subset of the
complement of `U` containing a boundary component is contained in it. -/
theorem le_component_of_subset {r : (toroidalBoundaryComplex T U).Ray}
    {E : TopologicalSpace.IrreducibleCloseds T} (hE : (E : Set T) ⊆ Uᶜ)
    (h : (component r : Set T) ⊆ (E : Set T)) :
    E ≤ component r :=
  r.2.2 hE h

/-- Some point lies on a given boundary component and on no other. -/
theorem exists_mem_level_singleton (r : (toroidalBoundaryComplex T U).Ray)
    [Finite (toroidalBoundaryComplex T U).Ray] :
    ∃ x : T, ∀ r', x ∈ component r' ↔ r' = r := by
  classical
  letI : Fintype (toroidalBoundaryComplex T U).Ray := Fintype.ofFinite _
  by_contra hcon
  have hcon' : ∀ x : T, ∃ r', ¬ (x ∈ component r' ↔ r' = r) := by
    intro x
    by_contra h
    exact hcon ⟨x, fun r' => by_contra (fun hh => h ⟨r', hh⟩)⟩
  have hcover : (component r : Set T) ⊆
      ⋃₀ ↑((Finset.univ.erase r).image
        (fun r' => (component r : Set T) ∩ (component r' : Set T))) := by
    intro x hx
    obtain ⟨r', hr'⟩ := hcon' x
    have hxr : x ∈ component r := hx
    have hrne : r' ≠ r := by
      rintro rfl
      exact hr' ⟨fun _ => rfl, fun _ => hxr⟩
    have hxr' : x ∈ component r' := by
      by_contra hnot
      exact hr' ⟨fun h => absurd h hnot, fun h => (hrne h).elim⟩
    exact Set.mem_sUnion.mpr
      ⟨(component r : Set T) ∩ (component r' : Set T),
        Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨r', Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ r'⟩, rfl⟩), hx, hxr'⟩
  obtain ⟨z, hz, hDz⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    (component r).isIrreducible) _
    (fun z hz => by
      obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp hz
      exact (component r).isClosed.inter (component r').isClosed) hcover
  obtain ⟨r', hr'mem, rfl⟩ := Finset.mem_image.mp hz
  exact component_not_subset_of_ne (Finset.mem_erase.mp hr'mem).1
    (fun x hx => (hDz hx).2)

/-- The points lying on a given boundary component and no other form a
preirreducible locus. -/
theorem isPreirreducible_level_singleton (r : (toroidalBoundaryComplex T U).Ray)
    [Finite (toroidalBoundaryComplex T U).Ray] :
    IsPreirreducible {y | ∀ r', y ∈ component r' ↔ r' = r} := by
  classical
  letI : Fintype (toroidalBoundaryComplex T U).Ray := Fintype.ofFinite _
  intro u v hu hv hu' hv'
  obtain ⟨x, hxL, hxu⟩ := hu'
  obtain ⟨y, hyL, hyv⟩ := hv'
  have hxD : x ∈ (component r : Set T) := (hxL r).mpr rfl
  have hyD : y ∈ (component r : Set T) := (hyL r).mpr rfl
  obtain ⟨z, hzD, hzuv⟩ := (component r).isIrreducible.isPreirreducible u v hu hv
    ⟨x, hxD, hxu⟩ ⟨y, hyD, hyv⟩
  by_contra hcon
  have hempty : ∀ w : T, w ∈ (component r : Set T) →
      (∀ r', w ∈ component r' ↔ r' = r) → w ∉ u ∩ v :=
    fun w _ hw hwv => hcon ⟨w, hw, hwv⟩
  have hcover : (component r : Set T) ⊆
      ⋃₀ ↑(insert ((component r : Set T) \ (u ∩ v))
        ((Finset.univ.erase r).image
          (fun r' => (component r : Set T) ∩ (component r' : Set T)))) := by
    intro w hw
    by_cases hwL : ∀ r', w ∈ component r' ↔ r' = r
    · exact Set.mem_sUnion.mpr
        ⟨(component r : Set T) \ (u ∩ v),
          Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          hw, hempty w hw hwL⟩
    · obtain ⟨r', hr'⟩ := not_forall.mp hwL
      have hwr : w ∈ component r := hw
      have hrne : r' ≠ r := by
        rintro rfl
        exact hr' ⟨fun _ => rfl, fun _ => hwr⟩
      have hwr' : w ∈ component r' := by
        by_contra hnot
        exact hr' ⟨fun h => absurd h hnot, fun h => (hrne h).elim⟩
      exact Set.mem_sUnion.mpr
        ⟨(component r : Set T) ∩ (component r' : Set T),
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨r', Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ r'⟩, rfl⟩)), hw, hwr'⟩
  obtain ⟨t, ht, hDt⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    (component r).isIrreducible) _
    (fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (component r).isClosed.inter (hu.inter hv).isClosed_compl
      · obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp ht
        exact (component r).isClosed.inter (component r').isClosed) hcover
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact (hDt hzD).2 hzuv
  · obtain ⟨r', hr'mem, rfl⟩ := Finset.mem_image.mp ht
    exact component_not_subset_of_ne (Finset.mem_erase.mp hr'mem).1
      (fun w hw => (hDt hw).2)

end HodgeAtoms.toroidalBoundaryComplex
