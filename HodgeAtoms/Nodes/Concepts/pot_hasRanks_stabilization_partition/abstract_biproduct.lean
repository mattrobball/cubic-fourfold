module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.LeftExact

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe v u w

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The inclusion of a summand is an isomorphism when every other summand is zero. -/
theorem isIso_biproduct_ι_of_isZero {ι : Type w} [Fintype ι] [DecidableEq ι]
    [HasFiniteBiproducts A] {F : ι → A} (k : ι) (hZero : ∀ i, i ≠ k → IsZero (F i)) :
    IsIso (biproduct.ι F k) := by
  have h₁ : biproduct.ι F k ≫ biproduct.π F k = 𝟙 (F k) := by
    rw [biproduct.ι_π]
    simp
  have h₂ : biproduct.π F k ≫ biproduct.ι F k = 𝟙 (⨁ F) := by
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc, biproduct.ι_π, Category.id_comp]
    split_ifs with h
    · subst h
      simp
    · rw [IsZero.eq_of_tgt (hZero j (fun hkj => h hkj.symm)) (biproduct.π F j) 0, comp_zero]
  exact ⟨biproduct.π F k, h₁, h₂⟩

/-- A morphism into a biproduct whose components vanish except at one index, where the
component is an isomorphism, is an isomorphism. -/
theorem isIso_biproduct_lift {ι : Type w} [Fintype ι] [DecidableEq ι]
    [HasFiniteBiproducts A] {F : ι → A} {P : A} (g : ∀ i, P ⟶ F i)
    (k : ι) (hZero : ∀ i, i ≠ k → IsZero (F i)) (hk : IsIso (g k)) :
    IsIso (biproduct.lift g) := by
  have hι := isIso_biproduct_ι_of_isZero (A := A) (F := F) k hZero
  have hfac : biproduct.lift g = g k ≫ biproduct.ι F k := by
    rw [biproduct.lift_eq]
    simpa using Finset.sum_eq_single k
      (fun i _ hi => by rw [IsZero.eq_of_tgt (hZero i hi) (g i) 0, zero_comp])
      (fun h => absurd (Finset.mem_univ k) h)
  haveI := hk
  haveI := hι
  rw [hfac]
  infer_instance

/-- If the pullbacks along a finite family of functors jointly reflect isomorphisms and each
pair is an adjunction whose counit is an isomorphism with the other composites vanishing,
then the unit of each adjunction becomes an isomorphism after taking the biproduct of the
right adjoints. -/
theorem biproduct_unit_isIso {ι : Type w} [Fintype ι] [DecidableEq ι]
    [HasFiniteBiproducts A]
    {Ai : ι → Type u} [∀ i, Category.{v} (Ai i)] [∀ i, Abelian (Ai i)]
    [∀ i, HasFiniteBiproducts (Ai i)]
    (L : ∀ i, A ⥤ Ai i) (R : ∀ i, Ai i ⥤ A)
    [∀ i, (L i).Additive]
    (adj : ∀ i, L i ⊣ R i)
    (hCounit : ∀ i, IsIso (adj i).counit)
    (hZero : ∀ i k, i ≠ k → ∀ (M : Ai i), IsZero ((L k).obj ((R i).obj M)))
    (hReflect : ∀ {M N : A} (f : M ⟶ N), (∀ i, IsIso ((L i).map f)) → IsIso f)
    (M : A) :
    IsIso (biproduct.lift (fun i => (adj i).unit.app M)) := by
  apply hReflect
  intro k
  have hZero' : ∀ i, i ≠ k →
      IsZero ((L k).obj ((R i).obj ((L i).obj M))) :=
    fun i hi => hZero i k hi ((L i).obj M)
  have hk : IsIso ((L k).map ((adj k).unit.app M)) := by
    have htri := (adj k).left_triangle_components M
    haveI : IsIso ((L k).map ((adj k).unit.app M) ≫ (adj k).counit.app ((L k).obj M)) := by
      rw [htri]
      exact ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
    haveI := hCounit k
    exact IsIso.of_isIso_comp_right ((L k).map ((adj k).unit.app M)) ((adj k).counit.app ((L k).obj M))
  have hπ : IsIso ((L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) k)) := by
    have hsec : (L k).map (biproduct.ι (fun i => (R i).obj ((L i).obj M)) k) ≫
        (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) k) = 𝟙 _ := by
      rw [← Functor.map_comp, biproduct.ι_π]
      simp
    have htotal : ∑ i, (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) i) ≫
        (L k).map (biproduct.ι (fun i => (R i).obj ((L i).obj M)) i) = 𝟙 _ := by
      calc ∑ i, (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) i) ≫
            (L k).map (biproduct.ι (fun i => (R i).obj ((L i).obj M)) i)
          = ∑ i, (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) i ≫
              biproduct.ι (fun i => (R i).obj ((L i).obj M)) i) := by
            simp only [Functor.map_comp]
        _ = (L k).map (∑ i, biproduct.π (fun i => (R i).obj ((L i).obj M)) i ≫
              biproduct.ι (fun i => (R i).obj ((L i).obj M)) i) := by
            rw [Functor.map_sum]
        _ = (L k).map (𝟙 _) := by rw [biproduct.total]
        _ = 𝟙 _ := (L k).map_id _
    have hsplit : ∑ i, (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) i) ≫
        (L k).map (biproduct.ι (fun i => (R i).obj ((L i).obj M)) i) =
        (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) k) ≫
          (L k).map (biproduct.ι (fun i => (R i).obj ((L i).obj M)) k) := by
      apply Finset.sum_eq_single
      · intro i _ hi
        have hz := hZero' i hi
        have h1 : (L k).map (biproduct.ι (fun i => (R i).obj ((L i).obj M)) i) = 0 :=
          hz.eq_of_src _ _
        rw [h1, comp_zero]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [hsplit] at htotal
    exact ⟨(L k).map (biproduct.ι (fun i => (R i).obj ((L i).obj M)) k), htotal, hsec⟩
  have hlift : (L k).map (biproduct.lift (fun i => (adj i).unit.app M)) ≫
      (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) k) =
        (L k).map ((adj k).unit.app M) := by
    have h := congrArg (fun t => (L k).map t) (biproduct.lift_π (fun i => (adj i).unit.app M) k)
    simpa only [Functor.map_comp, Functor.comp_obj] using h
  have hf : IsIso ((L k).map (biproduct.lift (fun i => (adj i).unit.app M)) ≫
      (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) k)) := by
    rw [hlift]
    exact hk
  haveI := hπ
  exact IsIso.of_isIso_comp_right ((L k).map (biproduct.lift (fun i => (adj i).unit.app M)))
    ((L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) k))

end HodgeAtoms.Stack
