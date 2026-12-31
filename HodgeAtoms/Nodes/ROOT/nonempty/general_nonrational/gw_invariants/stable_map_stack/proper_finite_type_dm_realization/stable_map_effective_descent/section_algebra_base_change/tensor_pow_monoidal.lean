module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.HilbertGraph

universe u v

/-- A strong monoidal functor commutes with reindexing a tensor power along an equality
of degrees: applying `F` to the reindexing `eqToHom` and then comparing in the target
degree is comparing in the source degree and then reindexing with `F.obj M`. -/
theorem mapTensorPowIso_comp_eqToHom {C D : Type u} [Category.{v} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {M : C} {a b : ℕ}
    (h : a = b) :
    F.map (eqToHom (congrArg (TauCeti.tensorPow M) h)) ≫ (F.mapTensorPowIso M b).hom =
      (F.mapTensorPowIso M a).hom ≫ eqToHom (congrArg (TauCeti.tensorPow (F.obj M)) h) := by
  subst h
  simp

/-- The tensor-power comparison of a strong monoidal functor is compatible with the
block decomposition of tensor powers: the tensor comparison of `F` at the `i`-th and
`j`-th tensor powers of `M`, followed by `F` of the block decomposition and by the
comparison in degree `j + i`, is the tensor product of the comparisons in degrees `i`
and `j` followed by the block decomposition for `F.obj M`. -/
theorem mapTensorPowIso_comp_tensorPowAddIso_hom {C D : Type u} [Category.{v} C]
    [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (M : C) (i j : ℕ) :
    Functor.LaxMonoidal.μ F (TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
        F.map (TauCeti.tensorPowAddIso M i j).hom ≫ (F.mapTensorPowIso M (j + i)).hom =
      ((F.mapTensorPowIso M i).hom ⊗ₘ (F.mapTensorPowIso M j).hom) ≫
        (TauCeti.tensorPowAddIso (F.obj M) i j).hom := by
  induction i with
  | zero =>
    have hmu : Functor.LaxMonoidal.μ F (𝟙_ C) (TauCeti.tensorPow M j) ≫
        F.map (λ_ (TauCeti.tensorPow M j)).hom =
        (Functor.Monoidal.εIso F).inv ▷ F.obj (TauCeti.tensorPow M j) ≫
          (λ_ (F.obj (TauCeti.tensorPow M j))).hom := by
      rw [Functor.Monoidal.εIso_inv, Functor.Monoidal.map_leftUnitor,
        ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
    simp only [Nat.add_zero, TauCeti.tensorPow_zero, TauCeti.tensorPowAddIso_zero,
      Functor.mapTensorPowIso_zero, Iso.symm_hom]
    rw [← Category.assoc (Functor.LaxMonoidal.μ F (𝟙_ C) (TauCeti.tensorPow M j))
      (F.map (λ_ (TauCeti.tensorPow M j)).hom) ((F.mapTensorPowIso M j).hom), hmu]
    have hηt : ((Functor.Monoidal.εIso F).inv ▷ F.obj (TauCeti.tensorPow M j)) ≫
        (𝟙_ D ◁ (F.mapTensorPowIso M j).hom) =
        (Functor.Monoidal.εIso F).inv ⊗ₘ (F.mapTensorPowIso M j).hom := by
      simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    calc ((Functor.Monoidal.εIso F).inv ▷ F.obj (TauCeti.tensorPow M j) ≫
          (λ_ (F.obj (TauCeti.tensorPow M j))).hom) ≫ (F.mapTensorPowIso M j).hom
        = ((Functor.Monoidal.εIso F).inv ▷ F.obj (TauCeti.tensorPow M j)) ≫
            ((𝟙_ D ◁ (F.mapTensorPowIso M j).hom) ≫
              (λ_ (TauCeti.tensorPow (F.obj M) j)).hom) := by
          rw [Category.assoc, ← MonoidalCategory.leftUnitor_naturality]
      _ = ((Functor.Monoidal.εIso F).inv ⊗ₘ (F.mapTensorPowIso M j).hom) ≫
            (λ_ (TauCeti.tensorPow (F.obj M) j)).hom := by
          rw [← Category.assoc ((Functor.Monoidal.εIso F).inv ▷
              F.obj (TauCeti.tensorPow M j))
            (𝟙_ D ◁ (F.mapTensorPowIso M j).hom)
            (λ_ (TauCeti.tensorPow (F.obj M) j)).hom, hηt]
  | succ i ih =>
    have h1 : (Functor.LaxMonoidal.μ F M (TauCeti.tensorPow M i) ▷
        F.obj (TauCeti.tensorPow M j)) ≫
        (Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
          F.map (α_ M (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)).hom ≫
            Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j)) =
        (α_ (F.obj M) (F.obj (TauCeti.tensorPow M i)) (F.obj (TauCeti.tensorPow M j))).hom ≫
          (F.obj M ◁ Functor.LaxMonoidal.μ F (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)) := by
      have h := congrArg
        (· ≫ Functor.OplaxMonoidal.δ F M
          (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j))
        (Functor.LaxMonoidal.associativity F M (TauCeti.tensorPow M i)
          (TauCeti.tensorPow M j))
      simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h
      exact h
    have h2 : Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
        F.map (α_ M (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)).hom ≫
          Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j) =
        (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
          F.obj (TauCeti.tensorPow M j)) ≫
          ((α_ (F.obj M) (F.obj (TauCeti.tensorPow M i))
            (F.obj (TauCeti.tensorPow M j))).hom ≫
            (F.obj M ◁ Functor.LaxMonoidal.μ F (TauCeti.tensorPow M i)
              (TauCeti.tensorPow M j))) := by
      have hwhis : (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
            F.obj (TauCeti.tensorPow M j)) ≫
          (Functor.LaxMonoidal.μ F M (TauCeti.tensorPow M i) ▷
            F.obj (TauCeti.tensorPow M j)) = 𝟙 _ := by
        simp only [← MonoidalCategory.tensorHom_id]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Functor.Monoidal.δ_μ,
          Category.comp_id, MonoidalCategory.id_tensorHom_id]
      calc Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
            F.map (α_ M (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)).hom ≫
              Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j)
          = (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
              F.obj (TauCeti.tensorPow M j)) ≫
              ((Functor.LaxMonoidal.μ F M (TauCeti.tensorPow M i) ▷
                F.obj (TauCeti.tensorPow M j)) ≫
                (Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i)
                  (TauCeti.tensorPow M j) ≫
                  F.map (α_ M (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)).hom ≫
                    Functor.OplaxMonoidal.δ F M
                      (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j))) := by
            rw [← Category.assoc
              (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
                F.obj (TauCeti.tensorPow M j))
              (Functor.LaxMonoidal.μ F M (TauCeti.tensorPow M i) ▷
                F.obj (TauCeti.tensorPow M j))
              (Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i)
                (TauCeti.tensorPow M j) ≫
                F.map (α_ M (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)).hom ≫
                  Functor.OplaxMonoidal.δ F M
                    (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j))]
            rw [hwhis, Category.id_comp]
        _ = (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
              F.obj (TauCeti.tensorPow M j)) ≫
              ((α_ (F.obj M) (F.obj (TauCeti.tensorPow M i))
                (F.obj (TauCeti.tensorPow M j))).hom ≫
                (F.obj M ◁ Functor.LaxMonoidal.μ F (TauCeti.tensorPow M i)
                  (TauCeti.tensorPow M j))) := by
            rw [h1]
    show Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
        F.map (TauCeti.tensorPowAddIso M (i + 1) j).hom ≫
          (F.mapTensorPowIso M (j + (i + 1))).hom =
      ((F.mapTensorPowIso M (i + 1)).hom ⊗ₘ (F.mapTensorPowIso M j).hom) ≫
        (TauCeti.tensorPowAddIso (F.obj M) (i + 1) j).hom
    have hsucc : (F.mapTensorPowIso M (j + (i + 1))).hom =
        Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M (j + i)) ≫
          F.obj M ◁ (F.mapTensorPowIso M (j + i)).hom :=
      Functor.mapTensorPowIso_succ_hom F M (j + i)
    calc Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
          F.map (TauCeti.tensorPowAddIso M (i + 1) j).hom ≫
            (F.mapTensorPowIso M (j + (i + 1))).hom
        = Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
            F.map (α_ M (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)).hom ≫
              Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j) ≫
                (F.obj M ◁ F.map (TauCeti.tensorPowAddIso M i j).hom) ≫
                  Functor.LaxMonoidal.μ F M (TauCeti.tensorPow M (j + i)) ≫
                    Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M (j + i)) ≫
                      (F.obj M ◁ (F.mapTensorPowIso M (j + i)).hom) := by
          rw [TauCeti.tensorPowAddIso_succ_hom, Functor.map_comp,
            Functor.Monoidal.map_whiskerLeft, hsucc]
          simp only [Category.assoc]
      _ = Functor.LaxMonoidal.μ F (M ⊗ TauCeti.tensorPow M i) (TauCeti.tensorPow M j) ≫
            F.map (α_ M (TauCeti.tensorPow M i) (TauCeti.tensorPow M j)).hom ≫
              Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i ⊗ TauCeti.tensorPow M j) ≫
                (F.obj M ◁ (F.map (TauCeti.tensorPowAddIso M i j).hom ≫
                  (F.mapTensorPowIso M (j + i)).hom)) := by
          simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc,
            ← MonoidalCategory.whiskerLeft_comp]
      _ = (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
              F.obj (TauCeti.tensorPow M j)) ≫
            (α_ (F.obj M) (F.obj (TauCeti.tensorPow M i)) (F.obj (TauCeti.tensorPow M j))).hom ≫
              (F.obj M ◁ Functor.LaxMonoidal.μ F (TauCeti.tensorPow M i)
                (TauCeti.tensorPow M j)) ≫
                (F.obj M ◁ (F.map (TauCeti.tensorPowAddIso M i j).hom ≫
                  (F.mapTensorPowIso M (j + i)).hom)) := by
          simp only [Category.assoc, reassoc_of% h2]
      _ = (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
              F.obj (TauCeti.tensorPow M j)) ≫
            (α_ (F.obj M) (F.obj (TauCeti.tensorPow M i)) (F.obj (TauCeti.tensorPow M j))).hom ≫
              (F.obj M ◁ (((F.mapTensorPowIso M i).hom ⊗ₘ (F.mapTensorPowIso M j).hom) ≫
                (TauCeti.tensorPowAddIso (F.obj M) i j).hom)) := by
          rw [← MonoidalCategory.whiskerLeft_comp, ih]
      _ = ((Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ≫
              F.obj M ◁ (F.mapTensorPowIso M i).hom) ⊗ₘ (F.mapTensorPowIso M j).hom) ≫
            (α_ (F.obj M) (TauCeti.tensorPow (F.obj M) i) (TauCeti.tensorPow (F.obj M) j)).hom ≫
              (F.obj M ◁ (TauCeti.tensorPowAddIso (F.obj M) i j).hom) := by
          rw [MonoidalCategory.whiskerLeft_comp]
          have hα : (α_ (F.obj M) (F.obj (TauCeti.tensorPow M i))
                (F.obj (TauCeti.tensorPow M j))).hom ≫
              (F.obj M ◁ ((F.mapTensorPowIso M i).hom ⊗ₘ (F.mapTensorPowIso M j).hom)) =
              ((F.obj M ◁ (F.mapTensorPowIso M i).hom) ⊗ₘ (F.mapTensorPowIso M j).hom) ≫
                (α_ (F.obj M) (TauCeti.tensorPow (F.obj M) i)
                  (TauCeti.tensorPow (F.obj M) j)).hom :=
            by
              have h := (MonoidalCategory.associator_naturality (𝟙 (F.obj M))
                (F.mapTensorPowIso M i).hom (F.mapTensorPowIso M j).hom).symm
              simp only [MonoidalCategory.id_tensorHom] at h
              exact h
          have hδ : (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ▷
                F.obj (TauCeti.tensorPow M j)) ≫
              ((F.obj M ◁ (F.mapTensorPowIso M i).hom) ⊗ₘ (F.mapTensorPowIso M j).hom) =
              (Functor.OplaxMonoidal.δ F M (TauCeti.tensorPow M i) ≫
                F.obj M ◁ (F.mapTensorPowIso M i).hom) ⊗ₘ (F.mapTensorPowIso M j).hom := by
            simp only [← MonoidalCategory.tensorHom_id]
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
          simp only [Category.assoc, reassoc_of% hα, reassoc_of% hδ]
      _ = ((F.mapTensorPowIso M (i + 1)).hom ⊗ₘ (F.mapTensorPowIso M j).hom) ≫
            (TauCeti.tensorPowAddIso (F.obj M) (i + 1) j).hom := by
          rw [Functor.mapTensorPowIso_succ_hom, TauCeti.tensorPowAddIso_succ_hom]

end HodgeAtoms.HilbertGraph
