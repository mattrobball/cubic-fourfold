module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion

public section

namespace HodgeAtoms

open CategoryTheory Limits

universe w

/-- A finite family of elements of a filtered colimit of commutative rings comes from one
stage lying above a given stage. -/
private lemma exists_stage_family {K : Type w} [SmallCategory K] [IsFiltered K]
    (F : K ⥤ CommRingCat.{w}) {l : ℕ} (x : Fin l → (colimit F : CommRingCat.{w})) (k₀ : K) :
    ∃ (k : K) (_ : k₀ ⟶ k) (y : Fin l → F.obj k), ∀ i, (colimit.ι F k).hom (y i) = x i := by
  classical
  have h : ∀ i, ∃ (j : K) (_ : k₀ ⟶ j) (y : F.obj j), (colimit.ι F j).hom y = x i :=
    fun i => Concrete.exists_hom_ι_eq_of_isColimit F (colimit.isColimit F) (x i) k₀
  choose j g y hy using h
  let O : Finset K := insert k₀ (Finset.univ.image j)
  let k := IsFiltered.sup O ∅
  have hj : ∀ i, j i ∈ O := fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem j
    (Finset.mem_univ i))
  refine ⟨k, IsFiltered.toSup O ∅ (Finset.mem_insert_self _ _),
    fun i => (F.map (IsFiltered.toSup O ∅ (hj i))).hom (y i), fun i => ?_⟩
  rw [← hy i, ← CommRingCat.comp_apply, colimit.w]

/-- A filtered colimit of flat ring homomorphisms is flat: if `φ : A ⟶ B` is a
natural transformation of filtered diagrams of commutative rings whose components
are flat, then the induced map `colim A ⟶ colim B` is flat. -/
@[blueprint "filtered_colimit_flat_ring_maps"]
theorem ringHomFlat_colimMap_of_isFiltered {K : Type w} [SmallCategory K] [IsFiltered K]
    {A B : K ⥤ CommRingCat.{w}} (φ : A ⟶ B) (hφ : ∀ k, RingHom.Flat (φ.app k).hom) :
    RingHom.Flat (colimMap φ).hom := by
  algebraize [(colimMap φ).hom]
  have hι : ∀ (k : K) (a : A.obj k),
      (colimMap φ).hom ((colimit.ι A k).hom a) = (colimit.ι B k).hom ((φ.app k).hom a) := by
    intro k a
    rw [← CommRingCat.comp_apply, ι_colimMap, CommRingCat.comp_apply]
  refine Module.Flat.of_forall_isTrivialRelation (fun {l f x} hfx => ?_)
  obtain ⟨k₁, -, f₁, hf₁⟩ := exists_stage_family A f (IsFiltered.nonempty.some)
  obtain ⟨k, g₁, x₁, hx₁⟩ := exists_stage_family B x k₁
  let f' : Fin l → A.obj k := fun i => (A.map g₁).hom (f₁ i)
  have hf' : ∀ i, (colimit.ι A k).hom (f' i) = f i := by
    intro i
    rw [← hf₁ i, ← CommRingCat.comp_apply, colimit.w]
  let s : B.obj k := ∑ i, (φ.app k).hom (f' i) * x₁ i
  have hs : (colimit.ι B k).hom s = (colimit.ι B k).hom 0 := by
    rw [map_zero, ← hfx]
    simp only [s, map_sum, map_mul, Algebra.smul_def, ← hι, hf', hx₁]
    rfl
  obtain ⟨k', g, g', hg⟩ := (Concrete.colimit_rep_eq_iff_exists B s 0).mp hs
  rw [map_zero] at hg
  let f'' : Fin l → A.obj k' := fun i => (A.map g).hom (f' i)
  let x'' : Fin l → B.obj k' := fun i => (B.map g).hom (x₁ i)
  have hnat : ∀ a : A.obj k, (φ.app k').hom ((A.map g).hom a) = (B.map g).hom ((φ.app k).hom a) := by
    intro a
    rw [← CommRingCat.comp_apply, φ.naturality, CommRingCat.comp_apply]
  let _ : Algebra (A.obj k') (B.obj k') := (φ.app k').hom.toAlgebra
  have : Module.Flat (A.obj k') (B.obj k') := hφ k'
  have hrel : ∑ i, f'' i • x'' i = 0 := by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, f'', x'', hnat]
    rw [← hg]
    simp only [s, map_sum, map_mul]
  obtain ⟨m, a, y, hxy, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨m, fun i j => (colimit.ι A k').hom (a i j), fun j => (colimit.ι B k').hom (y j),
    fun i => ?_, fun j => ?_⟩
  · have hx'' : (colimit.ι B k').hom (x'' i) = x i := by
      rw [← hx₁ i, ← CommRingCat.comp_apply, colimit.w]
    rw [← hx'', hxy i]
    simp only [map_sum, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, hι]
  · have hf'' : ∀ i, (colimit.ι A k').hom (f'' i) = f i := by
      intro i
      rw [← hf' i, ← CommRingCat.comp_apply, colimit.w]
    simp only [← hf'', ← map_mul, ← map_sum, hfa j, map_zero]

end HodgeAtoms
