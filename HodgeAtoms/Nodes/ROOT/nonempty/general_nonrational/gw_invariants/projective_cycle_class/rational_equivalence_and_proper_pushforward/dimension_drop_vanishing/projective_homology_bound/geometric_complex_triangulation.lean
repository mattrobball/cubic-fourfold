module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# A finite geometric simplicial complex is a Tau Ceti simplicial realization

A finite geometric simplicial complex `K` in a real normed space (Mathlib's
`Geometry.SimplicialComplex`) is homeomorphic to the weak geometric realization
`AbstractSimplicialComplex.Realization L` (Tau Ceti) of its vertex scheme `L`: the abstract
simplicial complex on the vertices of `K` whose faces are the vertex sets of the faces of `K`.
The homeomorphism is the affine map sending each standard basis vector to the corresponding
vertex; it is a continuous bijection from a compact space onto a Hausdorff space.

This connects the triangulation produced for projective varieties (a Mathlib geometric complex)
to Tau Ceti's CW structure on simplicial realizations, whose `n`-cells are the faces with
`n + 1` vertices.
-/

public section

universe u

namespace HodgeAtoms

/-- Let `K` be a finite geometric simplicial complex in a real normed space `E`. Then there is
an abstract simplicial complex `L` (the vertex scheme of `K`) with finitely many faces, each of
which has as many vertices as some face of `K`, together with a homeomorphism from the weak
geometric realization `|L|` onto the underlying space `|K| ⊆ E`.

The vertex scheme is stated exactly: `L` lives on the vertex set `K.vertices` of `K`, and a finite
set `σ` of vertices is a face of `L` iff its image in `E` is a face of `K` (this determines `L`).
The homeomorphism is the canonical one: it sends a point of `|L|`, a barycentric combination
`x = ∑ x_v • [v]` supported on a face, to the point `∑ x_v • v` of `E`; in particular each vertex
of `|L|` goes to the corresponding vertex of `K` and the closed simplex of each face `σ` of `L`
goes onto the face `convexHull σ` of `K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.geometric_complex_triangulation"]
theorem exists_realization_homeomorph_geometricSimplicialComplex
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    ∃ L : AbstractSimplicialComplex ↥K.vertices,
      (∀ σ : Finset ↥K.vertices,
        σ ∈ L.faces ↔ σ.map (Function.Embedding.subtype (· ∈ K.vertices)) ∈ K.faces) ∧
      Finite (TauCeti.SetLike.Face L) ∧
      (∀ σ : TauCeti.SetLike.Face L, ∃ s ∈ K.faces, s.card = σ.1.card) ∧
      ∃ h : AbstractSimplicialComplex.Realization L ≃ₜ K.space,
        ∀ x : AbstractSimplicialComplex.Realization L,
          (h x : E) = Finsupp.linearCombination ℝ (fun v : ↥K.vertices => (v : E)) x.1 := by
  classical
  classical
  -- The embedding of vertices into E.
  set emb : ↥K.vertices ↪ E := Function.Embedding.subtype (· ∈ K.vertices) with hemb
  -- Faces of L: Finsets whose image in E is a face of K.
  set S : Set (Finset ↥K.vertices) := {σ | σ.map emb ∈ K.faces} with hS
  have hS_iff : ∀ σ : Finset ↥K.vertices, σ ∈ S ↔ σ.map emb ∈ K.faces := fun σ => Iff.rfl
  have hS_nonempty : ∀ σ : Finset ↥K.vertices, σ ∈ S → σ.Nonempty := by
    intro σ hσ
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hσ' : σ.map emb ∈ K.faces := (hS_iff σ).mp hσ
    rw [hne, Finset.map_empty] at hσ'
    exact Geometry.SimplicialComplex.empty_notMem hσ'
  have hS_lower : IsRelLowerSet S Finset.Nonempty := by
    intro σ hσ
    refine ⟨hS_nonempty σ hσ, ?_⟩
    intro τ hτσ hτne
    have hsub : τ ⊆ σ := hτσ
    have hsubMap : τ.map emb ⊆ σ.map emb := (Finset.map_subset_map (f := emb)).mpr hsub
    exact hS_iff τ |>.mpr (K.down_closed (hS_iff σ |>.mp hσ) hsubMap
      (Finset.map_nonempty.mpr hτne))
  have hS_single : ∀ v : ↥K.vertices, ({v} : Finset ↥K.vertices) ∈ S := by
    intro v
    rw [hS_iff]
    have hmap : ({v} : Finset ↥K.vertices).map emb = {((v : E))} :=
      Finset.map_singleton emb v
    rw [hmap]
    exact (Geometry.SimplicialComplex.mem_vertices).mp v.property
  -- The vertex scheme L.
  let L : AbstractSimplicialComplex ↥K.vertices :=
    { faces := S, isRelLowerSet_faces := hS_lower, singleton_mem := hS_single }
  have hL_faces : ∀ σ : Finset ↥K.vertices,
      σ ∈ L.faces ↔ σ.map emb ∈ K.faces := fun σ => Iff.rfl
  have hL_faces' : ∀ σ : Finset ↥K.vertices,
      σ ∈ L.faces ↔ σ.map (Function.Embedding.subtype (· ∈ K.vertices)) ∈ K.faces := by
    intro σ
    have : emb = Function.Embedding.subtype (· ∈ K.vertices) := rfl
    rw [this] at hL_faces
    exact hL_faces σ
  have hinjMap : Function.Injective (fun σ : Finset ↥K.vertices => σ.map emb) :=
    Finset.map_injective emb
  have hLfin : L.faces.Finite := by
    have heq : L.faces = (fun σ : Finset ↥K.vertices => σ.map emb) ⁻¹' K.faces := rfl
    rw [heq]
    exact Set.Finite.preimage hinjMap.injOn hK
  refine ⟨L, hL_faces', ?_, ?_, ?_⟩
  · -- Finite faces.
    exact hLfin.to_subtype
  · -- Card equality.
    intro σ
    refine ⟨σ.1.map emb, (hL_faces σ.1).mp σ.2, ?_⟩
    exact Finset.card_map emb
  · -- Homeomorphism.
    -- Vertex family.
    let v : ↥K.vertices → E := fun w => (w : E)
    -- Forward map values in E.
    let fE : AbstractSimplicialComplex.Realization L → E :=
      fun x => Finsupp.linearCombination ℝ v x.1
    -- The forward map lands in the space of K.
    have hmem : ∀ x : AbstractSimplicialComplex.Realization L, fE x ∈ K.space := by
      intro x
      have hsuppMem : x.1.support ∈ L := AbstractSimplicialComplex.support_mem L x
      have hface : x.1.support.map emb ∈ K.faces := (hL_faces x.1.support).mp hsuppMem
      have hsum : ∑ i ∈ x.1.support, x.1 i = 1 := by
        have h := AbstractSimplicialComplex.Realization.sum_eq_one L x
        have heq : x.1.sum (fun _ r => r) = ∑ i ∈ x.1.support, x.1 i := by
          simp [Finsupp.sum]
        rw [heq] at h
        exact h
      have hlin : fE x = ∑ i ∈ x.1.support, x.1 i • v i := by
        show Finsupp.linearCombination ℝ v x.1 = _
        rw [Finsupp.linearCombination_apply]
        simp [Finsupp.sum]
      rw [hlin]
      apply Geometry.SimplicialComplex.convexHull_subset_space hface
      apply (convex_convexHull ℝ ((x.1.support.map emb : Finset E) : Set E)).sum_mem
      · intro i _; exact AbstractSimplicialComplex.Realization.nonneg L x i
      · exact hsum
      · intro i hi
        have hmemSet : v i ∈ ((x.1.support.map emb : Finset E) : Set E) := by
          rw [Finset.coe_map]
          exact ⟨i, hi, rfl⟩
        exact subset_convexHull ℝ _ hmemSet
    let F : AbstractSimplicialComplex.Realization L → K.space := fun x => ⟨fE x, hmem x⟩
    have hF_coe : ∀ x : AbstractSimplicialComplex.Realization L, (F x : E) = fE x := fun x => rfl
    -- Compactness of the realization.
    haveI : CompactSpace (AbstractSimplicialComplex.Realization L) :=
      L.compactSpace_realization_of_finite_faces hLfin
    -- Bridge between Finsupp and Fintype linear combinations on a face.
    have hbridge : ∀ (σ : Finset ↥K.vertices)
        (z : AbstractSimplicialComplex.StandardSimplex σ),
        Finsupp.linearCombination ℝ v z.val =
          Fintype.linearCombination ℝ (fun a : ↥σ => v a.val) (fun a : ↥σ => z.val a) := by
      intro σ z
      have hLHS : Finsupp.linearCombination ℝ v z.val =
          ∑ i ∈ σ, z.val i • v i := by
        rw [Finsupp.linearCombination_apply]
        have hsum : z.val.sum (fun i a => a • v i) =
            ∑ i ∈ z.val.support, z.val i • v i := by simp [Finsupp.sum]
        rw [hsum]
        apply Finset.sum_subset (AbstractSimplicialComplex.StandardSimplex.support_subset z)
        intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      have hRHS : Fintype.linearCombination ℝ (fun a : ↥σ => v a.val) (fun a : ↥σ => z.val a) =
          ∑ i ∈ σ, z.val i • v i := by
        rw [Fintype.linearCombination_apply]
        exact Finset.sum_coe_sort σ (fun i => z.val i • v i)
      rw [hLHS, hRHS]
    -- Continuity, injectivity, surjectivity.
    have hcont : Continuous F := by
      apply AbstractSimplicialComplex.continuous_iff_faceInclusion.mpr
      intro σ
      have hE : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.val =>
          (F (AbstractSimplicialComplex.faceInclusion L σ y) : E)) := by
        have heq : (fun y : AbstractSimplicialComplex.StandardSimplex σ.val =>
            (F (AbstractSimplicialComplex.faceInclusion L σ y) : E)) =
            (fun y : AbstractSimplicialComplex.StandardSimplex σ.val =>
              ∑ i ∈ σ.val, y.val i • v i) := by
          funext y
          have hval : (AbstractSimplicialComplex.faceInclusion L σ y).1 = y.val := by
            exact AbstractSimplicialComplex.faceInclusion_val L σ y
          show (Finsupp.linearCombination ℝ v
            (AbstractSimplicialComplex.faceInclusion L σ y).1) = _
          rw [hval, Finsupp.linearCombination_apply]
          have hsum : y.val.sum (fun i a => a • v i) =
              ∑ i ∈ y.val.support, y.val i • v i := by simp [Finsupp.sum]
          rw [hsum]
          apply Finset.sum_subset (AbstractSimplicialComplex.StandardSimplex.support_subset y)
          intro i _ hi
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        rw [heq]
        apply continuous_finsetSum
        intro i _
        apply Continuous.smul
        · exact (continuous_apply i).comp continuous_induced_dom
        · exact continuous_const
      exact hE.subtype_mk (fun y => (F (AbstractSimplicialComplex.faceInclusion L σ y)).property)
    -- Affine independence of each face's vertices.
    have hAff : ∀ σ : TauCeti.SetLike.Face L,
        AffineIndependent ℝ (fun a : ↥σ.val => v a.val) := by
      intro σ
      have hface : σ.val.map emb ∈ K.faces := (hL_faces σ.val).mp σ.property
      have ha : AffineIndependent ℝ ((↑) : ↥(σ.val.map emb) → E) := K.indep hface
      have hcomp := ha.comp_embedding (Finset.equivMap emb σ.val).toEmbedding
      have heq : (fun a : ↥σ.val => v a.val) =
          ((↑) : ↥(σ.val.map emb) → E) ∘ (Finset.equivMap emb σ.val).toEmbedding := by
        ext a
        rfl
      rw [heq]
      exact hcomp
    -- Each forward value lies in the convex hull of its carrier's image.
    have hmemHull : ∀ x : AbstractSimplicialComplex.Realization L,
        fE x ∈ convexHull ℝ (((AbstractSimplicialComplex.carrier L x).val.map emb : Finset E) : Set E) := by
      intro x
      have hsuppMem : x.1.support ∈ L := AbstractSimplicialComplex.support_mem L x
      have hface : x.1.support.map emb ∈ K.faces := (hL_faces x.1.support).mp hsuppMem
      have hsum : ∑ i ∈ x.1.support, x.1 i = 1 := by
        have h := AbstractSimplicialComplex.Realization.sum_eq_one L x
        have heq : x.1.sum (fun _ r => r) = ∑ i ∈ x.1.support, x.1 i := by
          simp [Finsupp.sum]
        rw [heq] at h
        exact h
      have hlin : fE x = ∑ i ∈ x.1.support, x.1 i • v i := by
        show Finsupp.linearCombination ℝ v x.1 = _
        rw [Finsupp.linearCombination_apply]
        simp [Finsupp.sum]
      have hcarrier : (AbstractSimplicialComplex.carrier L x).val = x.1.support :=
        AbstractSimplicialComplex.carrier_val L x
      rw [hlin, hcarrier]
      apply (convex_convexHull ℝ ((x.1.support.map emb : Finset E) : Set E)).sum_mem
      · intro i _; exact AbstractSimplicialComplex.Realization.nonneg L x i
      · exact hsum
      · intro i hi
        have hmemSet : v i ∈ ((x.1.support.map emb : Finset E) : Set E) := by
          rw [Finset.coe_map]
          exact ⟨i, hi, rfl⟩
        exact subset_convexHull ℝ _ hmemSet
    have hinj : Function.Injective F := by
      intro x y hxy
      have heq : fE x = fE y := congrArg Subtype.val hxy
      -- Carriers and their images.
      set σx := AbstractSimplicialComplex.carrier L x with hσxdef
      set σy := AbstractSimplicialComplex.carrier L y with hσydef
      have hxFace : σx.val.map emb ∈ K.faces := (hL_faces σx.val).mp σx.property
      have hyFace : σy.val.map emb ∈ K.faces := (hL_faces σy.val).mp σy.property
      have hxHull := hmemHull x
      have hyHull := hmemHull y
      rw [← hσxdef] at hxHull
      rw [← hσydef] at hyHull
      -- The common point lies in the intersection of the two hulls.
      have hinter : fE x ∈ (convexHull ℝ ((σx.val.map emb : Finset E) : Set E)) ∩
          (convexHull ℝ ((σy.val.map emb : Finset E) : Set E)) :=
        ⟨hxHull, heq.symm ▸ hyHull⟩
      have hinterHull : fE x ∈ convexHull ℝ
          (((σx.val.map emb : Set E)) ∩ ((σy.val.map emb : Set E))) := by
        rwa [K.convexHull_inter_convexHull hxFace hyFace] at hinter
      -- Rewrite as the hull of the intersection of the vertex sets.
      set ρ : Finset ↥K.vertices := σx.val ∩ σy.val with hρdef
      have hρmap : ρ.map emb = (σx.val.map emb) ∩ (σy.val.map emb) :=
        Finset.map_inter (f := emb) _ _
      have hinterρ : fE x ∈ convexHull ℝ (((ρ.map emb : Finset E) : Set E)) := by
        rw [hρmap, Finset.coe_inter]
        exact hinterHull
      -- The intersection is nonempty, otherwise the hull would be empty.
      have hρne : ρ.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.map_empty, Finset.coe_empty, convexHull_empty] at hinterρ
        exact (Set.notMem_empty _ hinterρ).elim
      have hρmem : ρ ∈ L :=
        L.isRelLowerSet_faces.mem_of_le σx.property Finset.inter_subset_left hρne
      -- The simplex on ρ maps onto the hull of its image.
      have hρrange : Set.range (fun a : ↥ρ => v a.val) = ((ρ.map emb : Finset E) : Set E) := by
        ext p
        constructor
        · rintro ⟨a, rfl⟩
          rw [Finset.coe_map]
          exact ⟨a.val, a.property, rfl⟩
        · intro hp
          rw [Finset.mem_coe, Finset.mem_map] at hp
          obtain ⟨w, hw, rfl⟩ := hp
          exact ⟨⟨w, hw⟩, rfl⟩
      have hmemRange : fE x ∈ Set.range
          (fun z : AbstractSimplicialComplex.StandardSimplex ρ =>
            Fintype.linearCombination ℝ (fun a : ↥ρ => v a.val) (fun a : ↥ρ => z.val a)) := by
        rw [Finset.range_linearCombination_standardSimplex, hρrange]
        exact hinterρ
      obtain ⟨z, hz⟩ := hmemRange
      -- Lift x and z to the simplex on σx and apply injectivity there.
      let hxStd : AbstractSimplicialComplex.StandardSimplex σx.val := by
        have h := AbstractSimplicialComplex.mem_convexHull_carrier L x
        rw [← hσxdef] at h
        exact ⟨x.val, h⟩
      have hρsubx : ρ ⊆ σx.val := Finset.inter_subset_left
      let hzInX : AbstractSimplicialComplex.StandardSimplex σx.val := by
        refine ⟨z.val, ?_⟩
        letI : DecidableEq ↥K.vertices := Classical.decEq _
        rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
        exact ⟨fun w => AbstractSimplicialComplex.StandardSimplex.nonneg z w,
          AbstractSimplicialComplex.StandardSimplex.sum_eq_one z,
          (AbstractSimplicialComplex.StandardSimplex.support_subset z).trans hρsubx⟩
      have hEqX : Fintype.linearCombination ℝ (fun a : ↥σx.val => v a.val)
            (fun a : ↥σx.val => hxStd.val a) =
          Fintype.linearCombination ℝ (fun a : ↥σx.val => v a.val)
            (fun a : ↥σx.val => hzInX.val a) := by
        have h1 := hbridge σx.val hxStd
        have h2 := hbridge σx.val hzInX
        have h3 := hbridge ρ z
        calc
          _ = Finsupp.linearCombination ℝ v x.val := h1.symm
          _ = fE x := rfl
          _ = Fintype.linearCombination ℝ (fun a : ↥ρ => v a.val) (fun a : ↥ρ => z.val a) := hz.symm
          _ = Finsupp.linearCombination ℝ v z.val := h3.symm
          _ = Fintype.linearCombination ℝ (fun a : ↥σx.val => v a.val)
                (fun a : ↥σx.val => hzInX.val a) := h2
      have hxz : hxStd = hzInX :=
        Finset.injective_linearCombination_standardSimplex (hAff σx) hEqX
      have hvalz : (x.val : ↥K.vertices →₀ ℝ) = (z.val : ↥K.vertices →₀ ℝ) :=
        congrArg Subtype.val hxz
      -- The same with σy in place of σx.
      let hyStd : AbstractSimplicialComplex.StandardSimplex σy.val := by
        have h := AbstractSimplicialComplex.mem_convexHull_carrier L y
        rw [← hσydef] at h
        exact ⟨y.val, h⟩
      have hρsuby : ρ ⊆ σy.val := Finset.inter_subset_right
      let hzInY : AbstractSimplicialComplex.StandardSimplex σy.val := by
        refine ⟨z.val, ?_⟩
        letI : DecidableEq ↥K.vertices := Classical.decEq _
        rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
        exact ⟨fun w => AbstractSimplicialComplex.StandardSimplex.nonneg z w,
          AbstractSimplicialComplex.StandardSimplex.sum_eq_one z,
          (AbstractSimplicialComplex.StandardSimplex.support_subset z).trans hρsuby⟩
      have hEqY : Fintype.linearCombination ℝ (fun a : ↥σy.val => v a.val)
            (fun a : ↥σy.val => hyStd.val a) =
          Fintype.linearCombination ℝ (fun a : ↥σy.val => v a.val)
            (fun a : ↥σy.val => hzInY.val a) := by
        have h1 := hbridge σy.val hyStd
        have h2 := hbridge σy.val hzInY
        have h3 := hbridge ρ z
        calc
          _ = Finsupp.linearCombination ℝ v y.val := h1.symm
          _ = fE y := rfl
          _ = fE x := heq.symm
          _ = Fintype.linearCombination ℝ (fun a : ↥ρ => v a.val) (fun a : ↥ρ => z.val a) := hz.symm
          _ = Finsupp.linearCombination ℝ v z.val := h3.symm
          _ = Fintype.linearCombination ℝ (fun a : ↥σy.val => v a.val)
                (fun a : ↥σy.val => hzInY.val a) := h2
      have hyz : hyStd = hzInY :=
        Finset.injective_linearCombination_standardSimplex (hAff σy) hEqY
      have hvalz2 : (y.val : ↥K.vertices →₀ ℝ) = (z.val : ↥K.vertices →₀ ℝ) :=
        congrArg Subtype.val hyz
      have hval : (x.val : ↥K.vertices →₀ ℝ) = (y.val : ↥K.vertices →₀ ℝ) :=
        hvalz.trans hvalz2.symm
      exact Subtype.ext hval
    have hsurj : Function.Surjective F := by
      intro y
      -- Find a face s of K containing y in its convex hull.
      have hy : (y : E) ∈ K.space := y.property
      rw [Geometry.SimplicialComplex.mem_space_iff] at hy
      obtain ⟨s, hsFace, hyHull⟩ := hy
      -- Every point of s is a vertex.
      have hsub : ∀ p : E, p ∈ s → p ∈ K.vertices := by
        intro p hp
        have hsing : ({p} : Finset E) ∈ K.faces := by
          apply K.down_closed hsFace _ (Finset.singleton_nonempty p)
          rw [Finset.singleton_subset_iff]
          exact hp
        exact (Geometry.SimplicialComplex.mem_vertices).mpr hsing
      -- The preimage of s in the vertex type.
      let σ : Finset ↥K.vertices :=
        s.preimage (fun w : ↥K.vertices => (w : E)) (emb.injective.injOn)
      have hσmap : σ.map emb = s := by
        ext p
        simp only [Finset.mem_map]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact (Finset.mem_preimage.mp hw)
        · intro hp
          have hpv : p ∈ K.vertices := hsub p hp
          exact ⟨⟨p, hpv⟩, Finset.mem_preimage.mpr hp, rfl⟩
      have hσmem : σ ∈ L := (hL_faces σ).mpr (hσmap.symm ▸ hsFace)
      -- The range of the face simplex is the convex hull of s.
      have hrange : Set.range (fun a : ↥σ => v a.val) = (s : Set E) := by
        ext p
        constructor
        · rintro ⟨a, rfl⟩
          have ha : a.val ∈ σ := a.property
          have hpre : (v a.val : E) ∈ s := Finset.mem_preimage.mp ha
          exact hpre
        · intro hp
          have hpv : p ∈ K.vertices := hsub p hp
          have hpσ : (⟨p, hpv⟩ : ↥K.vertices) ∈ σ :=
            Finset.mem_preimage.mpr hp
          exact ⟨⟨⟨p, hpv⟩, hpσ⟩, rfl⟩
      have hyrange : (y : E) ∈ convexHull ℝ (Set.range (fun a : ↥σ => v a.val)) := by
        rw [hrange]
        exact hyHull
      have hmemRange : (y : E) ∈ Set.range
          (fun z : AbstractSimplicialComplex.StandardSimplex σ =>
            Fintype.linearCombination ℝ (fun a : ↥σ => v a.val) (fun a : ↥σ => z.val a)) := by
        rw [Finset.range_linearCombination_standardSimplex]
        exact hyrange
      obtain ⟨z, hz⟩ := hmemRange
      refine ⟨AbstractSimplicialComplex.faceInclusion L ⟨σ, hσmem⟩ z, ?_⟩
      apply Subtype.ext
      show Finsupp.linearCombination ℝ v
        (AbstractSimplicialComplex.faceInclusion L ⟨σ, hσmem⟩ z).1 = (y : E)
      rw [AbstractSimplicialComplex.faceInclusion_val]
      rw [hbridge σ z]
      exact hz
    -- Assemble the homeomorphism.
    exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨hcont, hinj, hsurj⟩).homeomorph,
      fun x => rfl⟩

end HodgeAtoms
