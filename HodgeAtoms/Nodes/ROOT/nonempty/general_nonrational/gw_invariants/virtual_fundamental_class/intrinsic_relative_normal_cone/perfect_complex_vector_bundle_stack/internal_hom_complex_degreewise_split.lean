module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.InternalHomComplex.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Triangulated.Opposite.Basic
public import Mathlib.CategoryTheory.Triangulated.Opposite.Triangle
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.internal_hom_complex_source_comm_shift
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomSourceTriangulated
import StacksFrontier.Algebra.Homology.MapBifunctorShiftedPairing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open CochainComplex CochainComplex.HomComplex TauCeti
open CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite

universe v u

namespace HodgeAtoms

attribute [local implicit_reducible] TauCeti.internalHomComplexFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalClosed C] [HasCountableProducts C]

/-- The component formula for precomposition with a morphism of cochain complexes, read through
`internalHomComplexHomEquiv`. -/
lemma internalHomComplexHomEquiv_comp_precomp_f_v {K₁ K₂ I : CochainComplex C ℤ}
    (f : K₁ ⟶ K₂) {T : C} {n : ℤ} (φ : T ⟶ (internalHomComplex K₂ I).X n)
    (p q : ℤ) (hpq : p + n = q) :
    (internalHomComplexHomEquiv K₁ I T n
        (φ ≫ (internalHomComplexPrecomp f I).f n)).v p q hpq =
      (f.f p ▷ T) ≫ (internalHomComplexHomEquiv K₂ I T n φ).v p q hpq := by
  rw [internalHomComplexHomEquiv_comp_precomp_f]
  have h := Cochain.comp_v
    (Cochain.ofHom (((tensorRight T).mapHomologicalComplex _).map f))
    (internalHomComplexHomEquiv K₂ I T n φ) (zero_add n) p p q (add_zero p) hpq
  rw [h]
  rw [Cochain.ofHom_v]
  rfl

/-- Precomposition with a graded family of morphisms `K'^p ⟶ K^p`, acting on degree `n`
morphisms into the internal Hom complex. -/
def internalHomComplexPrecompDegreeMap
    (K K' I : CochainComplex C ℤ) (n : ℤ)
    (g : ∀ p, K'.X p ⟶ K.X p) :
    (internalHomComplex K I).X n ⟶ (internalHomComplex K' I).X n :=
  (internalHomComplexHomEquiv K' I ((internalHomComplex K I).X n) n).symm
    (Cochain.mk fun p q hpq ↦
      (g p ▷ (internalHomComplex K I).X n) ≫
        (internalHomComplexHomEquiv K I ((internalHomComplex K I).X n) n (𝟙 _)).v p q hpq)

/-- The component formula for `internalHomComplexPrecompDegreeMap`. -/
lemma internalHomComplexPrecompDegreeMap_hom_v
    (K K' I : CochainComplex C ℤ) (n : ℤ)
    (g : ∀ p, K'.X p ⟶ K.X p) {T : C}
    (φ : T ⟶ (internalHomComplex K I).X n) (p q : ℤ) (hpq : p + n = q) :
    (internalHomComplexHomEquiv K' I T n
        (φ ≫ internalHomComplexPrecompDegreeMap K K' I n g)).v p q hpq =
      (g p ▷ T) ≫ (internalHomComplexHomEquiv K I T n φ).v p q hpq := by
  let T₀ := (internalHomComplex K I).X n
  have h1 := internalHomComplexHomEquiv_comp_v (K := K') (L := I) (g := φ)
    (φ := internalHomComplexPrecompDegreeMap K K' I n g) p q hpq
  rw [h1]
  have hd : internalHomComplexHomEquiv K' I T₀ n
        (internalHomComplexPrecompDegreeMap K K' I n g) =
      Cochain.mk (fun p q hpq ↦
        (g p ▷ T₀) ≫
          (internalHomComplexHomEquiv K I T₀ n (𝟙 T₀)).v p q hpq) :=
    AddEquiv.apply_symm_apply _ _
  rw [hd, Cochain.mk_v]
  rw [← Category.assoc, whisker_exchange (g p) φ]
  have hφ := internalHomComplexHomEquiv_comp_v (K := K) (L := I) (g := φ)
    (φ := 𝟙 T₀) p q hpq
  rw [Category.comp_id] at hφ
  rw [hφ]
  rw [Category.assoc]

/-- Composition law for degreewise precomposition maps. -/
lemma internalHomComplexPrecompDegreeMap_comp
    {K K' K'' I : CochainComplex C ℤ} {n : ℤ}
    (g : ∀ p, K'.X p ⟶ K.X p) (h : ∀ p, K''.X p ⟶ K'.X p) :
    internalHomComplexPrecompDegreeMap K K' I n g ≫
      internalHomComplexPrecompDegreeMap K' K'' I n h =
    internalHomComplexPrecompDegreeMap K K'' I n (fun p ↦ h p ≫ g p) := by
  refine internalHomComplex_hom_ext ?_
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  have hg := internalHomComplexPrecompDegreeMap_hom_v (K := K) (K' := K') (I := I) (n := n)
    (g := g) (φ := 𝟙 ((internalHomComplex K I).X n)) p q hpq
  rw [Category.id_comp] at hg
  have hh := internalHomComplexPrecompDegreeMap_hom_v (K := K') (K' := K'') (I := I) (n := n)
    (g := h) (φ := (𝟙 ((internalHomComplex K I).X n)) ≫
      internalHomComplexPrecompDegreeMap K K' I n g) p q hpq
  rw [Category.id_comp] at hh
  rw [hh, hg]
  have hfg := internalHomComplexPrecompDegreeMap_hom_v (K := K) (K' := K'') (I := I) (n := n)
    (g := fun p ↦ h p ≫ g p) (φ := 𝟙 ((internalHomComplex K I).X n)) p q hpq
  rw [Category.id_comp] at hfg
  rw [hfg]
  rw [← Category.assoc, ← comp_whiskerRight]

/-- Additivity in the graded family for degreewise precomposition maps. -/
lemma internalHomComplexPrecompDegreeMap_add
    {K K' I : CochainComplex C ℤ} {n : ℤ}
    (g h : ∀ p, K'.X p ⟶ K.X p) :
    internalHomComplexPrecompDegreeMap K K' I n g +
      internalHomComplexPrecompDegreeMap K K' I n h =
    internalHomComplexPrecompDegreeMap K K' I n (fun p ↦ g p + h p) := by
  refine internalHomComplex_hom_ext ?_
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  rw [map_add, Cochain.add_v]
  have hg := internalHomComplexPrecompDegreeMap_hom_v (K := K) (K' := K') (I := I) (n := n)
    (g := g) (φ := 𝟙 ((internalHomComplex K I).X n)) p q hpq
  rw [Category.id_comp] at hg
  have hh := internalHomComplexPrecompDegreeMap_hom_v (K := K) (K' := K') (I := I) (n := n)
    (g := h) (φ := 𝟙 ((internalHomComplex K I).X n)) p q hpq
  rw [Category.id_comp] at hh
  rw [hg, hh]
  have hgh := internalHomComplexPrecompDegreeMap_hom_v (K := K) (K' := K') (I := I) (n := n)
    (g := fun p ↦ g p + h p) (φ := 𝟙 ((internalHomComplex K I).X n)) p q hpq
  rw [Category.id_comp] at hgh
  rw [hgh]
  rw [MonoidalPreadditive.add_whiskerRight]
  rw [Preadditive.add_comp]

/-- The identity graded family induces the identity on degree `n`. -/
lemma internalHomComplexPrecompDegreeMap_id (K I : CochainComplex C ℤ) (n : ℤ) :
    internalHomComplexPrecompDegreeMap K K I n (fun p ↦ 𝟙 (K.X p)) = 𝟙 _ := by
  refine internalHomComplex_hom_ext ?_
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  have h := internalHomComplexPrecompDegreeMap_hom_v (K := K) (K' := K) (I := I) (n := n)
    (g := fun p ↦ 𝟙 (K.X p)) (φ := 𝟙 ((internalHomComplex K I).X n)) p q hpq
  rw [Category.id_comp] at h
  rw [h]
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The zero graded family induces the zero morphism on degree `n`. -/
lemma internalHomComplexPrecompDegreeMap_zero (K K' I : CochainComplex C ℤ) (n : ℤ) :
    internalHomComplexPrecompDegreeMap K K' I n (fun _ ↦ 0) = 0 := by
  refine internalHomComplex_hom_ext ?_
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  have h := internalHomComplexPrecompDegreeMap_hom_v (K := K) (K' := K') (I := I) (n := n)
    (g := fun p ↦ 0) (φ := 𝟙 ((internalHomComplex K I).X n)) p q hpq
  rw [Category.id_comp] at h
  rw [h, map_zero, Cochain.zero_v]
  simp

/-- The degree-`n` component of precomposition is the degreewise precomposition map. -/
lemma internalHomComplexPrecomp_eq_precompDegreeMap
    {K₁ K₂ I : CochainComplex C ℤ} (f : K₁ ⟶ K₂) (n : ℤ) :
    (internalHomComplexPrecomp f I).f n =
      internalHomComplexPrecompDegreeMap K₂ K₁ I n (fun p ↦ f.f p) := by
  refine internalHomComplex_hom_ext ?_
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  have hA := internalHomComplexHomEquiv_comp_precomp_f_v (K₁ := K₁) (K₂ := K₂) (I := I)
    (f := f) (T := (internalHomComplex K₂ I).X n) (n := n)
    (φ := 𝟙 ((internalHomComplex K₂ I).X n)) p q hpq
  rw [Category.id_comp] at hA
  have hB := internalHomComplexPrecompDegreeMap_hom_v (K := K₂) (K' := K₁) (I := I) (n := n)
    (g := fun p ↦ f.f p) (φ := 𝟙 ((internalHomComplex K₂ I).X n)) p q hpq
  rw [Category.id_comp] at hB
  rw [hA, hB]

/-- Precomposition with the zero morphism of complexes is zero. -/
lemma internalHomComplexPrecomp_zero (K₁ K₂ I : CochainComplex C ℤ) :
    internalHomComplexPrecomp (0 : K₁ ⟶ K₂) I = 0 := by
  ext n : 1
  simp only [HomologicalComplex.zero_f_apply]
  refine internalHomComplex_hom_ext ?_
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  have hA := internalHomComplexHomEquiv_comp_precomp_f_v (K₁ := K₁) (K₂ := K₂) (I := I)
    (f := (0 : K₁ ⟶ K₂)) (T := (internalHomComplex K₂ I).X n) (n := n)
    (φ := 𝟙 ((internalHomComplex K₂ I).X n)) p q hpq
  rw [Category.id_comp] at hA
  rw [hA, map_zero, Cochain.zero_v]
  simp only [HomologicalComplex.zero_f_apply, MonoidalPreadditive.zero_whiskerRight]
  simp

/-- The short complex obtained by applying internal Hom into `I` contravariantly to `S`.
This is a transparent abbreviation so its vertices are definitionally the internal Hom
complexes appearing in the statements below. -/
abbrev internalHomComplexDegreewiseSplitShortComplex
    (S : ShortComplex (CochainComplex C ℤ)) (I : CochainComplex C ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (internalHomComplexPrecomp S.g I) (internalHomComplexPrecomp S.f I)
    (by
      rw [← internalHomComplexPrecomp_comp S.f S.g I, S.zero]
      exact internalHomComplexPrecomp_zero S.X₁ S.X₃ I)

/-- The degreewise splitting of the dual short complex induced by a degreewise splitting of `S`. -/
def internalHomComplexDegreewiseSplitting
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (I : CochainComplex C ℤ) (n : ℤ) :
    ((internalHomComplexDegreewiseSplitShortComplex S I).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting where
  r := internalHomComplexPrecompDegreeMap S.X₂ S.X₃ I n (fun p ↦ (σ p).s)
  s := internalHomComplexPrecompDegreeMap S.X₁ S.X₂ I n (fun p ↦ (σ p).r)
  f_r := by
    change (internalHomComplexPrecomp S.g I).f n ≫
        internalHomComplexPrecompDegreeMap S.X₂ S.X₃ I n (fun p ↦ (σ p).s) = 𝟙 _
    rw [internalHomComplexPrecomp_eq_precompDegreeMap]
    rw [internalHomComplexPrecompDegreeMap_comp]
    have hfam : (fun p ↦ (σ p).s ≫ S.g.f p) = fun p ↦ 𝟙 (S.X₃.X p) := by
      funext p
      simpa using (σ p).s_g
    rw [hfam, internalHomComplexPrecompDegreeMap_id]
  s_g := by
    change internalHomComplexPrecompDegreeMap S.X₁ S.X₂ I n (fun p ↦ (σ p).r) ≫
        (internalHomComplexPrecomp S.f I).f n = 𝟙 _
    rw [internalHomComplexPrecomp_eq_precompDegreeMap]
    rw [internalHomComplexPrecompDegreeMap_comp]
    have hfam : (fun p ↦ S.f.f p ≫ (σ p).r) = fun p ↦ 𝟙 (S.X₁.X p) := by
      funext p
      simpa using (σ p).f_r
    rw [hfam, internalHomComplexPrecompDegreeMap_id]
  id := by
    change internalHomComplexPrecompDegreeMap S.X₂ S.X₃ I n (fun p ↦ (σ p).s) ≫
        (internalHomComplexPrecomp S.g I).f n +
      (internalHomComplexPrecomp S.f I).f n ≫
        internalHomComplexPrecompDegreeMap S.X₁ S.X₂ I n (fun p ↦ (σ p).r) = 𝟙 _
    rw [internalHomComplexPrecomp_eq_precompDegreeMap, internalHomComplexPrecomp_eq_precompDegreeMap]
    rw [internalHomComplexPrecompDegreeMap_comp, internalHomComplexPrecompDegreeMap_comp]
    rw [internalHomComplexPrecompDegreeMap_add]
    change internalHomComplexPrecompDegreeMap S.X₂ S.X₂ I n
      (fun p ↦
        ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) p)).g ≫ (σ p).s) +
          ((σ p).r ≫
            (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) p)).f)) = 𝟙 _
    have hfam : (fun p ↦
        ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) p)).g ≫ (σ p).s) +
          ((σ p).r ≫
            (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) p)).f)) =
        fun p ↦ 𝟙 (S.X₂.X p) := by
      funext p
      rw [add_comm]
      exact (σ p).id
    rw [hfam, internalHomComplexPrecompDegreeMap_id]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [HasCountableProducts C] in
/-- The connecting morphism of the opposite of the triangle of a degreewise split short complex,
computed in each degree. -/
lemma internalHomComplexDegreewiseSplit_opTriangle_mor₃_unop_f
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (p : ℤ) :
    ((((triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
        (op (triangleOfDegreewiseSplit S σ))).mor₃.unop).f p) =
      (cocycleOfDegreewiseSplit S σ).val.v (p + (-1 : ℤ)) p (by omega) := by
  have hmor := Stacks.CategoryTheory.OppositeShift.opTriangle_mor₃_unop
    (triangleOfDegreewiseSplit S σ)
  have hmor' : ((((triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
        (op (triangleOfDegreewiseSplit S σ))).mor₃.unop) : S.X₃⟦-1⟧ ⟶ S.X₁) =
      (homOfDegreewiseSplit S σ)⟦-1⟧' ≫
        (shiftFunctorCompIsoId (CochainComplex C ℤ) 1 (-1) (by omega)).hom.app S.X₁ := by
    simpa [CategoryTheory.Pretriangulated.TriangleOpEquivalence.functor_obj,
      CochainComplex.triangleOfDegreewiseSplit_mor₃,
      CochainComplex.triangleOfDegreewiseSplit_obj₁,
      CochainComplex.triangleOfDegreewiseSplit_obj₃] using hmor
  rw [hmor']
  rw [HomologicalComplex.comp_f]
  rw [CochainComplex.shiftFunctor_map_f' (homOfDegreewiseSplit S σ) (-1) p]
  rw [CochainComplex.homOfDegreewiseSplit_f]
  rw [Stacks.CochainComplex.shiftFunctorCompIsoId_hom_app_f S.X₁ 1 (-1) (by omega) p]
  have hre : ∀ {F G : CochainComplex C ℤ} {k a b b' : ℤ} (hb : b = b')
      (z : Cochain F G k) (hab : a + k = b) (hab' : a + k = b'),
      z.v a b hab ≫ (G.XIsoOfEq hb).hom = z.v a b' hab' := by
    intro F G k a b b' hb z hab hab'
    subst hb
    rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact hre (by omega) (cocycleOfDegreewiseSplit S σ).val rfl (by omega)

/-- The homotopy-class formula for the cocycle of the dual degreewise splitting. -/
lemma internalHomComplexDegreewiseSplit_cocycle_homEquiv
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (I : CochainComplex C ℤ) (n p q : ℤ) (hpq : p + (n + 1) = q) :
    (internalHomComplexHomEquiv S.X₃ I ((internalHomComplex S.X₁ I).X n) (n + 1)
      ((cocycleOfDegreewiseSplit
        (internalHomComplexDegreewiseSplitShortComplex S I)
        (internalHomComplexDegreewiseSplitting S σ I)).val.v n (n + 1) rfl)).v p q hpq =
      (n + 1).negOnePow •
        (((cocycleOfDegreewiseSplit S σ).val.v p (p + 1) (by omega) ▷
            ((internalHomComplex S.X₁ I).X n)) ≫
          (internalHomComplexHomEquiv S.X₁ I ((internalHomComplex S.X₁ I).X n) n (𝟙 _)).v
            (p + 1) q (by omega)) := by
  let S' := internalHomComplexDegreewiseSplitShortComplex S I
  let σ' := internalHomComplexDegreewiseSplitting S σ I
  let T := (internalHomComplex S.X₁ I).X n
  let ζ := internalHomComplexHomEquiv S.X₁ I T n (𝟙 T)
  change (internalHomComplexHomEquiv S.X₃ I T (n + 1)
      ((cocycleOfDegreewiseSplit S' σ').val.v n (n + 1) rfl)).v p q hpq =
    (n + 1).negOnePow •
      (((cocycleOfDegreewiseSplit S σ).val.v p (p + 1) (by omega) ▷ T) ≫
        ζ.v (p + 1) q (by omega))
  have hcocy : (cocycleOfDegreewiseSplit S' σ').val.v n (n + 1) rfl =
      (σ' n).s ≫ (S'.X₂).d n (n + 1) ≫ (σ' (n + 1)).r := rfl
  rw [hcocy]
  have hσ's : (σ' n).s = internalHomComplexPrecompDegreeMap S.X₁ S.X₂ I n (fun p ↦ (σ p).r) := rfl
  have hσ'r : (σ' (n + 1)).r =
      internalHomComplexPrecompDegreeMap S.X₂ S.X₃ I (n + 1) (fun p ↦ (σ p).s) := rfl
  rw [← Category.assoc, hσ'r]
  rw [internalHomComplexPrecompDegreeMap_hom_v (K := S.X₂) (K' := S.X₃) (I := I) (n := n + 1)
    (g := fun p ↦ (σ p).s) (T := T)
    (φ := (σ' n).s ≫ (S'.X₂).d n (n + 1)) p q hpq]
  rw [internalHomComplexHomEquiv_comp_d]
  let z1 : Cochain (((tensorRight T).mapHomologicalComplex _).obj S.X₂) I n :=
    internalHomComplexHomEquiv S.X₂ I T n (σ' n).s
  have hz1 : ∀ (p' q' : ℤ) (hpq' : p' + n = q'),
      z1.v p' q' hpq' =
        ((σ p').r ▷ T) ≫ ζ.v p' q' hpq' := by
    intro p' q' hpq'
    have h := internalHomComplexPrecompDegreeMap_hom_v (K := S.X₁) (K' := S.X₂)
      (I := I) (n := n) (g := fun p ↦ (σ p).r) (φ := 𝟙 T) p' q' hpq'
    rw [Category.id_comp] at h
    dsimp only [z1]
    rw [hσ's]
    exact h
  change ((σ p).s ▷ T) ≫ (δ n (n + 1) z1).v p q hpq = _
  rw [δ_v (n := n) (m := n + 1) rfl z1 p q hpq (q - 1) (p + 1) rfl rfl]
  rw [Preadditive.comp_add]
  have hzero : ((σ p).s ▷ T) ≫
      (z1.v p (q - 1) (by omega) ≫ I.d (q - 1) q) = 0 := by
    rw [hz1 p (q - 1) (by omega)]
    have hsr : ((σ p).s ▷ T) ≫ ((σ p).r ▷ T) = 0 := by
      rw [← comp_whiskerRight, (σ p).s_r]
      simp
    simp only [← Category.assoc]
    rw [hsr]
    simp
  rw [hzero, zero_add]
  rw [Linear.comp_units_smul]
  have hdown : (((tensorRight T).mapHomologicalComplex _).obj S.X₂).d p (p + 1) =
      S.X₂.d p (p + 1) ▷ T := by
    rw [Functor.mapHomologicalComplex_obj_d]
    rfl
  rw [hdown, hz1 (p + 1) q (by omega)]
  rw [← Category.assoc, ← Category.assoc]
  rw [← comp_whiskerRight, ← comp_whiskerRight]
  have hcs : (cocycleOfDegreewiseSplit S σ).val.v p (p + 1) (by omega) =
      (σ p).s ≫ S.X₂.d p (p + 1) ≫ (σ (p + 1)).r := rfl
  rw [hcs, Category.assoc]

/-- The homotopy-class formula for the action of the source shift on the connecting
morphism. -/
lemma internalHomComplexDegreewiseSplit_shift_homEquiv
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (I : CochainComplex C ℤ) (n p q : ℤ) (hpq : p + (n + 1) = q) :
    let opT := (triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
      (op (triangleOfDegreewiseSplit S σ))
    let h : S.X₃⟦-1⟧ ⟶ S.X₁ := opT.mor₃.unop
    let T := (internalHomComplex S.X₁ I).X n
    let ζ := internalHomComplexHomEquiv S.X₁ I T n (𝟙 T)
    (internalHomComplexHomEquiv S.X₃ I T (n + 1)
      ((internalHomComplexPrecomp h I).f n ≫
        (internalHomComplexSourceShiftXIso S.X₃ I 1 n).hom)).v p q hpq =
      (-n + 1).negOnePow •
        (((cocycleOfDegreewiseSplit S σ).val.v p (p + 1) (by omega) ▷ T) ≫
          ζ.v (p + 1) q (by omega)) := by
  let opT := (triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
    (op (triangleOfDegreewiseSplit S σ))
  let T := (internalHomComplex S.X₁ I).X n
  let ζ := internalHomComplexHomEquiv S.X₁ I T n (𝟙 T)
  let h : S.X₃⟦-1⟧ ⟶ S.X₁ := opT.mor₃.unop
  change (internalHomComplexHomEquiv S.X₃ I T (n + 1)
      ((internalHomComplexPrecomp h I).f n ≫
        (internalHomComplexSourceShiftXIso S.X₃ I 1 n).hom)).v p q hpq = _
  rw [internalHomComplexSourceShiftXIso_hom_v (K := S.X₃) (I := I) (n := 1) (m := n)
    (T := T) (φ := (internalHomComplexPrecomp h I).f n) p q hpq]
  have hpre := internalHomComplexHomEquiv_comp_precomp_f_v (K₁ := S.X₃⟦-1⟧) (K₂ := S.X₁)
    (I := I) (f := h) (T := T) (n := n) (φ := 𝟙 T) (p := p + 1) (q := q) (hpq := by omega)
  rw [Category.id_comp] at hpre
  rw [hpre]
  have hmor : h.f (p + 1) = (cocycleOfDegreewiseSplit S σ).val.v
      ((p + 1) + (-1 : ℤ)) (p + 1) (by omega) := by
    dsimp only [h]
    exact internalHomComplexDegreewiseSplit_opTriangle_mor₃_unop_f S σ (p + 1)
  rw [hmor]
  have hXI : (S.X₃.XIsoOfEq (show p = p + 1 + -1 by omega)).hom ≫
      (cocycleOfDegreewiseSplit S σ).val.v ((p + 1) + (-1 : ℤ)) (p + 1) (by omega) =
      (cocycleOfDegreewiseSplit S σ).val.v p (p + 1) (by omega) := by
    have hre : ∀ {F G : CochainComplex C ℤ} {k a b q : ℤ} (hab : a = b)
        (z : Cochain F G k) (hbq : b + k = q) (haq : a + k = q),
        (F.XIsoOfEq hab).hom ≫ z.v b q hbq = z.v a q haq := by
      intro F G k a b q hab z hbq haq
      subst hab
      rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    exact hre (by omega) (cocycleOfDegreewiseSplit S σ).val (by omega) (by omega)
  rw [← Category.assoc, ← comp_whiskerRight]
  rw [hXI]
  have hs : (-1 * n + 1 * (1 + 1) / 2 : ℤ) = -n + 1 := by ring
  rw [hs]

/-- The connecting morphism of the image of the opposite of a degreewise split triangle is the
connecting morphism of the induced dual splitting. -/
lemma internalHomComplexDegreewiseSplit_mor₃
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (I : CochainComplex C ℤ) :
    let opT := (triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
      (op (triangleOfDegreewiseSplit S σ))
    let h : S.X₃⟦-1⟧ ⟶ S.X₁ := opT.mor₃.unop
    (internalHomComplexPrecomp h I) ≫
        (internalHomComplexSourceShiftIso S.X₃ I 1).hom =
      homOfDegreewiseSplit (internalHomComplexDegreewiseSplitShortComplex S I)
        (internalHomComplexDegreewiseSplitting S σ I) := by
  let opT := (triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
    (op (triangleOfDegreewiseSplit S σ))
  let h : S.X₃⟦-1⟧ ⟶ S.X₁ := opT.mor₃.unop
  let S' := internalHomComplexDegreewiseSplitShortComplex S I
  let σ' := internalHomComplexDegreewiseSplitting S σ I
  change (internalHomComplexPrecomp h I ≫
      (internalHomComplexSourceShiftIso S.X₃ I 1).hom) =
    homOfDegreewiseSplit S' σ'
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [HomologicalComplex.comp_f]
  rw [internalHomComplexSourceShiftIso_hom_f S.X₃ I 1 n]
  rw [CochainComplex.homOfDegreewiseSplit_f]
  refine internalHomComplex_hom_ext ?_
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  rw [internalHomComplexDegreewiseSplit_shift_homEquiv S σ I n p q hpq]
  rw [internalHomComplexDegreewiseSplit_cocycle_homEquiv S σ I n p q hpq]
  have hsign : (-n + 1 : ℤ).negOnePow = (n + 1 : ℤ).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    refine ⟨-n, ?_⟩
    ring
  rw [hsign]

/-- The internal Hom complex into `I` carries the opposite of the triangle of a degreewise split
short complex to the triangle of the induced dual splitting. -/
noncomputable def internalHomComplexDegreewiseSplitTriangleIso
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (I : CochainComplex C ℤ) :
    letI := internalHomComplexFlipCommShift (C := C) I
    let G := (TauCeti.internalHomComplexFunctor C).flip.obj I
    G.mapTriangle.obj
      ((triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
        (op (triangleOfDegreewiseSplit S σ))) ≅
      triangleOfDegreewiseSplit (internalHomComplexDegreewiseSplitShortComplex S I)
        (internalHomComplexDegreewiseSplitting S σ I) := by
  letI : ((TauCeti.internalHomComplexFunctor C).flip.obj I).CommShift ℤ :=
    internalHomComplexFlipCommShift (C := C) I
  let G := (TauCeti.internalHomComplexFunctor C).flip.obj I
  let opT := (triangleOpEquivalence (CochainComplex C ℤ)).functor.obj
    (op (triangleOfDegreewiseSplit S σ))
  let S' := internalHomComplexDegreewiseSplitShortComplex S I
  let σ' := internalHomComplexDegreewiseSplitting S σ I
  let A := G.mapTriangle.obj opT
  let B := triangleOfDegreewiseSplit S' σ'
  change A ≅ B
  refine Triangle.isoMk A B (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have hmor : A.mor₃ = B.mor₃ := by
      change G.map opT.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app opT.obj₁ =
        homOfDegreewiseSplit S' σ'
      rw [Functor.flip_obj_map, TauCeti.internalHomComplexFunctor_map_app,
        internalHomComplexFlipCommShift_hom_app]
      exact internalHomComplexDegreewiseSplit_mor₃ S σ I
    exact (Category.comp_id A.mor₃).trans (hmor.trans (Category.id_comp B.mor₃).symm)

end HodgeAtoms
