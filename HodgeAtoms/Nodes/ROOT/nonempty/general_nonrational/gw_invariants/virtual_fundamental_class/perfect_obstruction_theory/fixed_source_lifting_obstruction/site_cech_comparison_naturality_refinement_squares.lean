module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms.Stack

universe w v u

attribute [local instance] _root_.HodgeAtoms.siteCechTotalComplexShape
attribute [local instance]
  _root_.HodgeAtoms.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeWithTerminalSiteCechPresheaf
attribute [local instance] _root_.HodgeAtoms.instTensorSignsNatUp_hodgeAtoms

/-- The Čech-side augmentation commutes with the total map induced by a map of injective
resolutions over `f`: if `b` and `b'` have the component formulas of the augmentations for
`I` and `I'`, then `b` followed by the induced total map is `D.map f` followed by `b'`. -/
theorem cechTotalSquare_of_map
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasFiniteProducts (WithTerminal C)] {ι : Type (max u v w)} (U : ι → C)
    (F G : Sheaf J AddCommGrpCat.{max u v w}) (f : F ⟶ G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G) (φ : I.Hom I' f) :
    let D := siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w}) ⋙
      cechComplexFunctor (WithTerminal.incl.obj ∘ U)
    let tmap : (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).total
          (ComplexShape.up ℕ) ⟶
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).total
          (ComplexShape.up ℕ) :=
      HomologicalComplex₂.total.map
        ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
          (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)) (ComplexShape.up ℕ)
    ∀ (b : D.obj F ⟶ (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).total
          (ComplexShape.up ℕ))
      (b' : D.obj G ⟶ (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).total
          (ComplexShape.up ℕ)),
      (∀ p : ℕ, b.f p = (D.map (I.ι.f 0)).f p ≫
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
          (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) →
      (∀ p : ℕ, b'.f p = (D.map (I'.ι.f 0)).f p ≫
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
          (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) →
      b ≫ tmap = (D.map f) ≫ b' := by
  intro D tmap b b' hb hb'
  have hf0 : I.ι.f 0 ≫ φ.hom.f 0 = f ≫ I'.ι.f 0 := by
    simpa using φ.ι_f_zero_comp_hom_f_zero
  have h0 : ∀ p : ℕ, (D.map (I.ι.f 0)).f p ≫ (D.map (φ.hom.f 0)).f p =
      (D.map f).f p ≫ (D.map (I'.ι.f 0)).f p := by
    intro p
    calc (D.map (I.ι.f 0)).f p ≫ (D.map (φ.hom.f 0)).f p
        = (D.map (I.ι.f 0 ≫ φ.hom.f 0)).f p := by
          rw [← HomologicalComplex.comp_f, ← Functor.map_comp]
      _ = (D.map (f ≫ I'.ι.f 0)).f p := by rw [hf0]
      _ = (D.map f).f p ≫ (D.map (I'.ι.f 0)).f p := by
          rw [Functor.map_comp, HomologicalComplex.comp_f]
  ext p : 1
  simp only [tmap]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hb p, hb' p, Category.assoc,
    HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.flipFunctor_map_f_f]
  simp only [← Category.assoc]
  congr 1
  simpa [Functor.mapHomologicalComplex_map_f] using h0 p

/-- The global-sections augmentation commutes with the total map induced by a map of injective
resolutions over `f`: if `a` and `a'` have the component formulas of the augmentations for
`I` and `I'`, then `a` followed by the induced total map is the map induced by `φ.hom` on
global sections followed by `a'`. -/
theorem cechGlobalSquare_of_map
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasFiniteProducts (WithTerminal C)] {ι : Type (max u v w)} (U : ι → C)
    (F G : Sheaf J AddCommGrpCat.{max u v w}) (f : F ⟶ G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G) (φ : I.Hom I' f) :
    let ext := siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
    let D := ext ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ U)
    let tmap : (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).total
          (ComplexShape.up ℕ) ⟶
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).total
          (ComplexShape.up ℕ) :=
      HomologicalComplex₂.total.map
        ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
          (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)) (ComplexShape.up ℕ)
    ∀ (a : ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I.cocomplex ⟶
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).total
          (ComplexShape.up ℕ))
      (a' : ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I'.cocomplex ⟶
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).total
          (ComplexShape.up ℕ)),
      (∀ q : ℕ, a.f q =
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
          (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
      (∀ q : ℕ, a'.f q =
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
          (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
      a ≫ tmap =
        ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
          (ComplexShape.up ℕ)).map φ.hom ≫ a' := by
  intro ext D tmap a a' ha ha'
  have hnat : ∀ q : ℕ, (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
        (D.map (φ.hom.f q)).f 0 =
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map (φ.hom.f q)) ≫
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
    intro q
    have hI : TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
          WithTerminal.starTerminal (ext.obj (I.cocomplex.X q)) =
        Limits.Pi.lift (fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
      apply Limits.Pi.hom_ext
      intro t
      exact (TauCeti.CategoryTheory.cechAugmentation₀_comp_π
        (WithTerminal.incl.obj ∘ U) WithTerminal.starTerminal
        (ext.obj (I.cocomplex.X q)) t).trans
        (Limits.Pi.lift_comp_π (fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) t).symm
    have hI' : TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
          WithTerminal.starTerminal (ext.obj (I'.cocomplex.X q)) =
        Limits.Pi.lift (fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
      apply Limits.Pi.hom_ext
      intro t
      exact (TauCeti.CategoryTheory.cechAugmentation₀_comp_π
        (WithTerminal.incl.obj ∘ U) WithTerminal.starTerminal
        (ext.obj (I'.cocomplex.X q)) t).trans
        (Limits.Pi.lift_comp_π (fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) t).symm
    exact (congrArg (· ≫ (D.map (φ.hom.f q)).f 0) hI.symm).trans
      ((TauCeti.CategoryTheory.augmentation₀_naturality
        (WithTerminal.incl.obj ∘ U) WithTerminal.starTerminal _
        (ext.map (φ.hom.f q))).trans
        (congrArg (((Sheaf.Γ J AddCommGrpCat.{max u v w}).map (φ.hom.f q)) ≫ ·)
          hI'))
  ext q : 1
  have hι : (HomologicalComplex₂.flip
        ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
        (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫ tmap.f q =
      (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom).f q).f 0 ≫
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
          (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) := by
    simp only [tmap]
    rw [HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.flipFunctor_map_f_f]
    rfl
  have hnat' : (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
        (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom).f q).f 0 =
      (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
          (ComplexShape.up ℕ)).map φ.hom).f q ≫
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
    simpa [Functor.mapHomologicalComplex_map_f] using hnat q
  have stepA : (a ≫ tmap).f q = ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) ≫ tmap.f q := by
        rw [HomologicalComplex.comp_f, ha q]
        rfl
  have stepB : ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) ≫ tmap.f q =
      ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom).f q).f 0) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun x => (Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫ x) hι).trans
            (Category.assoc _ _ _).symm)
  have stepC : ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom).f q).f 0) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) =
      ((((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map φ.hom).f q ≫
          (Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op)) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) :=
        congrArg (fun x => x ≫ (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) hnat'
  have stepD : ((((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map φ.hom).f q ≫
          (Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op)) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) =
      (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map φ.hom).f q ≫
          ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) :=
        Category.assoc _ _ _
  have stepE : (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map φ.hom).f q ≫
          ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) =
      ((((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map φ.hom) ≫ a').f q := by
        rw [HomologicalComplex.comp_f, ha' q]
        rfl
  exact stepA.trans (stepB.trans (stepC.trans (stepD.trans stepE)))


end HodgeAtoms.Stack
