module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleCover
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras

/-! # A morphism over `Spec A` descends to a finitely generated subalgebra -/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- A morphism from the base change of a scheme over `Spec A₀`, for a finitely generated
`R`-subalgebra `A₀` of `A`, to a target locally of finite presentation over `Spec R`, descends
to a morphism from the base change to some finitely generated `R`-subalgebra `A₁ ≥ A₀`. -/
@[blueprint "exists_map_descends_fg_subalgebra"]
theorem exists_map_descends_fg_subalgebra
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (Ys : Scheme.{u}) (sYs : Ys ⟶ Spec (.of R)) [LocallyOfFinitePresentation sYs]
    (C₀ : Scheme.{u}) (π₀ : C₀ ⟶ Spec (.of A₀))
    [CompactSpace C₀] [QuasiSeparatedSpace C₀]
    (φ₀ : Spec (.of A) ⟶ Spec (.of A₀))
    (hφ₀ : φ₀ = Spec.map (CommRingCat.ofHom A₀.val.toRingHom))
    (h : pullback π₀ φ₀ ⟶ Ys)
    (hh : h ≫ sYs = pullback.snd π₀ φ₀ ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ A₁ : Subalgebra R A,
      ∃ hA₁ : A₁.FG,
        ∃ hA₀₁ : A₀ ≤ A₁,
          let φ₀₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)
          let C₁ : Scheme.{u} := pullback π₀ φ₀₁
          let π₁ : C₁ ⟶ Spec (.of A₁) := pullback.snd π₀ φ₀₁
          ∃ f₁ : C₁ ⟶ Ys,
            ∃ φ₁ : Spec (.of A) ⟶ Spec (.of A₁),
              φ₁ = Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ∧
              f₁ ≫ sYs = π₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₁)) ∧
              ∃ l : pullback π₁ φ₁ ⟶ pullback π₀ φ₀,
                l ≫ pullback.fst π₀ φ₀ = pullback.fst π₁ φ₁ ≫ pullback.fst π₀ φ₀₁ ∧
                l ≫ pullback.snd π₀ φ₀ = pullback.snd π₁ φ₁ ∧
                l ≫ h = pullback.fst π₁ φ₁ ≫ f₁ := by
  classical
  subst hφ₀
  haveI : IsDirectedOrder {B : Subalgebra R A // B.FG} :=
    ⟨fun B C => ⟨⟨B.1 ⊔ C.1, Subalgebra.FG.sup B.2 C.2⟩,
      (le_sup_left : B.1 ≤ B.1 ⊔ C.1), (le_sup_right : C.1 ≤ B.1 ⊔ C.1)⟩⟩
  haveI : Nonempty ({B : Subalgebra R A // B.FG}ᵒᵖ) :=
    ⟨Opposite.op ⟨⊥, Subalgebra.fg_bot⟩⟩
  haveI : IsCofiltered ({B : Subalgebra R A // B.FG}ᵒᵖ) :=
    { cone_objs := fun X Y => by
        obtain ⟨Z, hZ1, hZ2⟩ := exists_ge_ge X.unop Y.unop
        exact ⟨Opposite.op Z, Quiver.Hom.op (homOfLE hZ1),
          Quiver.Hom.op (homOfLE hZ2), trivial⟩
      cone_maps := fun {X Y} f g => ⟨X, 𝟙 X, by subsingleton⟩ }
  let D : {B : Subalgebra R A // B.FG}ᵒᵖ ⥤ Scheme.{u} :=
    { obj := fun B => Spec (.of B.unop.1)
      map := fun f => Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (show _ ≤ _ from leOfHom f.unop)).toRingHom)
      map_id := fun B => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id _)
      map_comp := fun f g => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _) }
  let c : Cone D :=
    { pt := Spec (.of A)
      π :=
        { app := fun B => Spec.map (CommRingCat.ofHom B.unop.1.val.toRingHom)
          naturality := fun B C f => by
            dsimp
            rw [Category.id_comp, ← Spec.map_comp]
            rfl } }
  have hc : IsLimit c := (spec_isLimit_fg_subalgebras R A).some
  let τ : D ⟶ (Functor.const _).obj (Spec (.of R)) :=
    { app := fun B => Spec.map (CommRingCat.ofHom (algebraMap R B.unop.1))
      naturality := fun {X Y} f => by
        show Spec.map (CommRingCat.ofHom
            (Subalgebra.inclusion (leOfHom f.unop)).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R Y.unop.1)) =
          Spec.map (CommRingCat.ofHom (algebraMap R X.unop.1)) ≫ 𝟙 _
        rw [Category.comp_id, ← Spec.map_comp]
        congr 2 }
  haveI : ∀ {i j : {B : Subalgebra R A // B.FG}ᵒᵖ} (f : i ⟶ j), IsAffineHom (D.map f) :=
    fun {i j} f => inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (leOfHom f.unop)).toRingHom)))
  haveI : ∀ i : {B : Subalgebra R A // B.FG}ᵒᵖ, CompactSpace (D.obj i) :=
    fun i => inferInstanceAs (CompactSpace (Spec (.of i.unop.1)))
  haveI : ∀ i : {B : Subalgebra R A // B.FG}ᵒᵖ, QuasiSeparatedSpace (D.obj i) :=
    fun i => inferInstanceAs (QuasiSeparatedSpace (Spec (.of i.unop.1)))
  have hcomp : ∀ B : {B : Subalgebra R A // B.FG}ᵒᵖ,
      c.π.app B ≫ τ.app B = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    intro B
    show Spec.map (CommRingCat.ofHom B.unop.1.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R B.unop.1)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A))
    rw [← Spec.map_comp]
    congr 2
  set sym₁ := pullbackSymmetry π₀ (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) with hsym₁def
  set h' : pullback (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) π₀ ⟶ Ys := sym₁.inv ≫ h with hh'def
  have hh' : h' ≫ sYs =
      pullback.fst (c.π.app (Opposite.op ⟨A₀, hA₀⟩)) π₀ ≫
        c.π.app (Opposite.op ⟨A₀, hA₀⟩) ≫ τ.app (Opposite.op ⟨A₀, hA₀⟩) := by
    rw [Category.assoc, hcomp]
    show h' ≫ sYs = pullback.fst (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) π₀ ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A))
    rw [hh'def, Category.assoc, hh, ← Category.assoc, pullbackSymmetry_inv_comp_snd]
  obtain ⟨j, f, gS, hg1, hg2⟩ :=
    Stacks.AlgebraicGeometry.exists_hom_pullback_comp_eq_of_isLimit (i := Opposite.op ⟨A₀, hA₀⟩) D c hc τ sYs π₀ h' hh'
  have hA₁ : j.unop.1.FG := j.unop.2
  have hA₀₁ : A₀ ≤ j.unop.1 := leOfHom f.unop
  have hDmap : D.map f = Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion hA₀₁).toRingHom) := rfl
  have hcπ : c.π.app (Opposite.op ⟨A₀, hA₀⟩) =
      Spec.map (CommRingCat.ofHom A₀.val.toRingHom) := rfl
  set sym₂ := pullbackSymmetry π₀ (D.map f) with hsym₂def
  set f₁ : pullback π₀ (D.map f) ⟶ Ys := sym₂.hom ≫ gS with hf₁def
  have hf₁R : f₁ ≫ sYs = pullback.snd π₀ (D.map f) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R j.unop.1)) := by
    rw [hf₁def, Category.assoc, hg2, ← Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hcond : pullback.fst (pullback.snd π₀ (D.map f)) (c.π.app j) ≫
        pullback.snd π₀ (D.map f) =
      pullback.snd (pullback.snd π₀ (D.map f)) (c.π.app j) ≫ c.π.app j :=
    pullback.condition
  set l : pullback (pullback.snd π₀ (D.map f)) (c.π.app j) ⟶ pullback π₀ (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) :=
    pullback.lift (pullback.fst (pullback.snd π₀ (D.map f)) (c.π.app j) ≫
        pullback.fst π₀ (D.map f))
      (pullback.snd (pullback.snd π₀ (D.map f)) (c.π.app j))
      (by
        simp only [Category.assoc, pullback.condition]
        rw [← Category.assoc, hcond, Category.assoc, c.w f, hcπ]) with hldef
  set liftS : pullback (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) π₀ ⟶ pullback (D.map f) π₀ :=
    pullback.lift (pullback.fst (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) π₀ ≫ c.π.app j) (pullback.snd (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) π₀)
      (by rw [Category.assoc, c.w, pullback.condition]) with hliftSdef
  have hg1' : liftS ≫ gS = h' := hg1
  set pre : pullback (pullback.snd π₀ (D.map f)) (c.π.app j) ⟶ pullback (D.map f) π₀ :=
    pullback.lift (pullback.snd (pullback.snd π₀ (D.map f)) (c.π.app j) ≫ c.π.app j)
      (pullback.fst (pullback.snd π₀ (D.map f)) (c.π.app j) ≫ pullback.fst π₀ (D.map f))
      (by
        simp only [Category.assoc, pullback.condition]
        rw [c.w f, hcπ, ← Category.assoc, hcond, Category.assoc, c.w f, hcπ]) with hpredef
  have hA : l ≫ sym₁.hom ≫ liftS = pre := by
    apply pullback.hom_ext
    · simp only [hliftSdef, hpredef, hldef, hsym₁def, Category.assoc, pullback.lift_fst,
        pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_fst_assoc]
    · simp only [hliftSdef, hpredef, hldef, hsym₁def, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullbackSymmetry_hom_comp_snd]
  have hB : pre = pullback.fst (pullback.snd π₀ (D.map f)) (c.π.app j) ≫ sym₂.hom := by
    apply pullback.hom_ext
    · simp only [hpredef, hsym₂def, Category.assoc, pullback.lift_fst,
        pullbackSymmetry_hom_comp_fst, hcond]
    · simp only [hpredef, hsym₂def, Category.assoc, pullback.lift_snd,
        pullbackSymmetry_hom_comp_snd]
  have hdesc : l ≫ h =
      pullback.fst (pullback.snd π₀ (D.map f)) (c.π.app j) ≫ f₁ := by
    calc l ≫ h = l ≫ sym₁.hom ≫ h' := by
          rw [hh'def, Iso.hom_inv_id_assoc]
      _ = l ≫ sym₁.hom ≫ liftS ≫ gS := by simp only [← Category.assoc, hg1']
      _ = pre ≫ gS := congrArg (· ≫ gS) hA
      _ = pullback.fst (pullback.snd π₀ (D.map f)) (c.π.app j) ≫ f₁ := by
          rw [hB, hf₁def, Category.assoc]
  refine ⟨j.unop.1, hA₁, hA₀₁, f₁, c.π.app j, rfl, ?_, l, ?_, ?_, ?_⟩
  · exact hf₁R
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _
  · exact hdesc

end HodgeAtoms.Stack
