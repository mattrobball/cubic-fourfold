module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_mixed_blowup.borel_charts

public noncomputable section

open CategoryTheory Topology

namespace HodgeAtoms

/-- Ordinary local bundle charts suffice for the induced map between Borel stages.
Normalizing the homogeneous coordinate fixes the representative on both sides. -/
theorem borel_stage_finite_atlas
    {Y Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (x : Y), f (t • x) = t • f x)
    (P : Type) [TopologicalSpace P] (m : ℕ) (U : Fin m → Set Z)
    (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = Set.univ)
    (ht : ∀ i, ∃ e : TopCat.of (f ⁻¹' U i) ≅ TopCat.of (U i × P),
      ∀ x, ((e.hom x).1 : Z) = f x.val) (N : ℕ) :
    let F := borelApproximationMap f hf N
    ∃ (l : ℕ) (W : Fin l → Set (borelApproximation Z N)),
      (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = Set.univ ∧
      ∀ i, ∃ e : TopCat.of (F.hom ⁻¹' W i) ≅ TopCat.of (W i × P),
        ∀ x, ((e.hom x).1 : borelApproximation Z N) = F.hom x.val := by
  intro F
  obtain ⟨a, ha, ca, oa, va⟩ := exists_borelCharts Y N
  obtain ⟨b, hb, cb, ob, vb⟩ := exists_borelCharts Z N
  let K := Fin N → ℂ
  have comm (i : Fin (N + 1)) (w : K) (y : Y) :
      F.hom (a i (w, y)) = b i (w, f y) := by
    obtain ⟨v, hv, h⟩ := va i (w, y)
    obtain ⟨v', hv', h'⟩ := vb i (w, f y)
    have eq : v = v' := Subtype.ext (hv.trans hv'.symm)
    subst v'
    rw [h, h']
    exact borelApproximationMap_mk f hf N v y
  let I := Fin (N + 1) × Fin m
  let V (i : Fin m) := f ⁻¹' U i
  let A (i : I) : K × V i.2 → borelApproximation Y N :=
    fun x => a i.1 (x.1, x.2.val)
  let B (i : I) : K × U i.2 → borelApproximation Z N :=
    fun x => b i.1 (x.1, x.2.val)
  have openA (i : I) : IsOpenEmbedding (A i) :=
    (ha i.1).comp (IsOpenEmbedding.id.prodMap
      ((ho i.2).preimage f.continuous).isOpenEmbedding_subtypeVal)
  have openB (i : I) : IsOpenEmbedding (B i) :=
    (hb i.1).comp (IsOpenEmbedding.id.prodMap (ho i.2).isOpenEmbedding_subtypeVal)
  let W (i : I) := Set.range (B i)
  let e := Fintype.equivFin I
  refine ⟨_, fun k => W (e.symm k), fun k => (openB _).isOpen_range, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i, ⟨w, x⟩, rfl⟩ := Set.mem_iUnion.mp (cb.symm ▸ Set.mem_univ z :
      z ∈ ⋃ i, Set.range (b i))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ x : x ∈ ⋃ i, U i)
    refine Set.mem_iUnion.mpr ⟨e (i, j), ?_⟩
    rw [e.symm_apply_apply]
    exact ⟨(w, ⟨x, hj⟩), rfl⟩
  intro k
  let i := e.symm k
  have hr : Set.range (A i) = F.hom ⁻¹' W i := by
    ext y
    constructor
    · rintro ⟨⟨w, x⟩, rfl⟩
      exact ⟨(w, ⟨f x.val, x.property⟩), (comm i.1 w x.val).symm⟩
    · rintro ⟨⟨w, x⟩, he⟩
      obtain ⟨j, ⟨w', y'⟩, rfl⟩ := Set.mem_iUnion.mp (ca.symm ▸ Set.mem_univ y :
        y ∈ ⋃ j, Set.range (a j))
      obtain ⟨t, ht₁, ht₂⟩ := (ob i.1 j (w, x.val) (w', f y')).mp
        (he.trans (comm j w' y'))
      have hy : f (t • y') = x.val := (hf t y').trans ht₂
      have hm : t • y' ∈ V i.2 := show f (t • y') ∈ U i.2 from hy.symm ▸ x.property
      exact ⟨(w, ⟨t • y', hm⟩), (oa i.1 j (w, t • y') (w', y')).mpr ⟨t, ht₁, rfl⟩⟩
  obtain ⟨g, hg⟩ := ht i.2
  let l : K × V i.2 ≃ₜ (F.hom ⁻¹' W i) :=
    (openA i).toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  let r : K × V i.2 ≃ₜ W i × P :=
    ((Homeomorph.prodCongr (Homeomorph.refl K) (TopCat.homeoOfIso g)).trans
      (Homeomorph.prodAssoc K (U i.2) P).symm).trans
        (Homeomorph.prodCongr (openB i).toIsEmbedding.toHomeomorph (Homeomorph.refl P))
  refine ⟨TopCat.isoOfHomeo (l.symm.trans r), ?_⟩
  intro x
  obtain ⟨⟨w, y⟩, rfl⟩ := l.surjective x
  change ((r (l.symm (l (w, y)))).1 : borelApproximation Z N) = F.hom (l (w, y)).val
  rw [l.symm_apply_apply]
  change b i.1 (w, (g.hom y).1.val) = F.hom (a i.1 (w, y.val))
  rw [comm, hg]

end HodgeAtoms
