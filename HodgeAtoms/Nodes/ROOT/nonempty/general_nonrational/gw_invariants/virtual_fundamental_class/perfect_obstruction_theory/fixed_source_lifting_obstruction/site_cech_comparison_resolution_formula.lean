module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_global_sections_homology_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms.Stack

universe z w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]

variable [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]

variable [HasFiniteProducts (WithTerminal C)] {ι : Type (max u v w)}

attribute [local instance] siteCechTotalComplexShape
attribute [local instance]
  HodgeAtoms.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeWithTerminalSiteCechPresheaf

set_option quotPrecheck false

/-- The Čech-side augmentation from `siteCechTotalAugmentations` commutes with the total map
induced by a map of injective resolutions over the identity: if `b` and `b'` have the component
formulas of those augmentations for `I` and `I'`, then `b` followed by the induced total map is
`b'`. -/
private theorem cechTotalSquare_of_resMap (U : ι → C)
    (F : Sheaf J AddCommGrpCat.{max u v w})
    (I I' : InjectiveResolution F) (f : I.Hom I' (𝟙 F)) :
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
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom)) (ComplexShape.up ℕ)
    ∀ (b : D.obj F ⟶ (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).total
          (ComplexShape.up ℕ))
      (b' : D.obj F ⟶ (HomologicalComplex₂.flip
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
      b ≫ tmap = b' := by
  intro D tmap b b' hb hb'
  have hf0 : I.ι.f 0 ≫ f.hom.f 0 = I'.ι.f 0 := by
    simpa using f.ι_f_zero_comp_hom_f_zero
  have h0 : ∀ p : ℕ, (D.map (I.ι.f 0)).f p ≫ (D.map (f.hom.f 0)).f p =
      (D.map (I'.ι.f 0)).f p := by
    intro p
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp, hf0]
  ext p : 1
  simp only [tmap]
  rw [HomologicalComplex.comp_f, hb p, hb' p, Category.assoc,
    HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.flipFunctor_map_f_f,
    ← Category.assoc]
  congr 1
  simpa [Functor.mapHomologicalComplex_map_f] using h0 p

/-- The global-sections augmentation from `siteCechTotalAugmentations` commutes with the total
map induced by a map of injective resolutions over the identity: if `a` and `a'` have the
component formulas of those augmentations for `I` and `I'`, then `a` followed by the induced
total map is the map induced by `f.hom` on global sections followed by `a'`. -/
private theorem cechGlobalSquare_of_resMap (U : ι → C)
    (F : Sheaf J AddCommGrpCat.{max u v w})
    (I I' : InjectiveResolution F) (f : I.Hom I' (𝟙 F)) :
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
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom)) (ComplexShape.up ℕ)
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
          (ComplexShape.up ℕ)).map f.hom ≫ a' := by
  intro ext D tmap a a' ha ha'
  have hnat : ∀ q : ℕ, (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
        (D.map (f.hom.f q)).f 0 =
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map (f.hom.f q)) ≫
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
    intro q
    have hI : TauCeti.CategoryTheory.cechAugmentation₀ (WithTerminal.incl.obj ∘ U)
          WithTerminal.starTerminal (ext.obj (I.cocomplex.X q)) =
        Limits.Pi.lift (fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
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
            (WithTerminal.starTerminal.from (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
      apply Limits.Pi.hom_ext
      intro t
      exact (TauCeti.CategoryTheory.cechAugmentation₀_comp_π
        (WithTerminal.incl.obj ∘ U) WithTerminal.starTerminal
        (ext.obj (I'.cocomplex.X q)) t).trans
        (Limits.Pi.lift_comp_π (fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) t).symm
    exact (congrArg (· ≫ (D.map (f.hom.f q)).f 0) hI.symm).trans
      ((TauCeti.CategoryTheory.augmentation₀_naturality
        (WithTerminal.incl.obj ∘ U) WithTerminal.starTerminal _
        (ext.map (f.hom.f q))).trans
        (congrArg (((Sheaf.Γ J AddCommGrpCat.{max u v w}).map (f.hom.f q)) ≫ ·)
          hI'))
  ext q : 1
  have hι : (HomologicalComplex₂.flip
        ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
        (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫ tmap.f q =
      (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0 ≫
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
        (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0 =
      (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
          (ComplexShape.up ℕ)).map f.hom).f q ≫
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
          (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0) ≫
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
          (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) =
      ((((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map f.hom).f q ≫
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
            (ComplexShape.up ℕ)).map f.hom).f q ≫
          (Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op)) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) =
      (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map f.hom).f q ≫
          ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) :=
        Category.assoc _ _ _
  have stepE : (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map f.hom).f q ≫
          ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) =
      ((((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map f.hom) ≫ a').f q := by
        rw [HomologicalComplex.comp_f, ha' q]
        rfl
  exact stepA.trans (stepB.trans (stepC.trans (stepD.trans stepE)))

/-- The forgotten linear-coyoneda homology map induced by a map of injective resolutions
over the identity, followed by the target Ext identification, is the source Ext
identification. -/
private theorem linearCoyonedaExtSquare_of_resMap
    (F : Sheaf J AddCommGrpCat.{max u v w})
    (I I' : InjectiveResolution F) (f : I.Hom I' (𝟙 F)) (n : ℕ) :
    let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let hmap : I.linearCoyonedaComplex ℤ Z ⟶ I'.linearCoyonedaComplex ℤ Z :=
      (((linearCoyoneda ℤ (Sheaf J AddCommGrpCat.{max u v w})).obj
        (Opposite.op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom
    let eExt := I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
    let eExt' := I'.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
    let eExtAdd : (forget₂ (ModuleCat.{max u v w} ℤ)
        AddCommGrpCat.{max u v w}).obj
        ((I.linearCoyonedaComplex ℤ Z).homology n) ≃+
        AddCommGrpCat.of (Sheaf.H F n) :=
      { toEquiv := eExt.toEquiv
        map_add' := eExt.map_add }
    let eExtAdd' : (I'.linearCoyonedaComplex ℤ Z).homology n ≃+
        AddCommGrpCat.of (Sheaf.H F n) :=
      { toEquiv := eExt'.toEquiv
        map_add' := eExt'.map_add }
    (forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat.{max u v w}).map
        (homologyMap hmap n) ≫ eExtAdd'.toAddCommGrpIso.hom =
      eExtAdd.toAddCommGrpIso.hom := by
  intro Z hmap eExt eExt' eExtAdd eExtAdd'
  ext x
  have hx := I.homologyLinearCoyonedaEquiv_naturality I' f n x
  rw [Abelian.Ext.comp_mk₀_id] at hx
  exact hx

attribute [local instance] _root_.HodgeAtoms.instTensorSignsNatUp_hodgeAtoms

private theorem cechComparisonCancel : ∀ {A0 A1 A2 B0 B1 C0 C1 E : AddCommGrpCat.{z}}
    (b : A0 ⟶ A1) (b' : A0 ⟶ A2) (t : A1 ⟶ A2)
    (g : B0 ⟶ B1) (α : B0 ≅ A1) (α' : B1 ≅ A2)
    (isoI : B0 ⟶ C0) (isoIc : B1 ⟶ C1) (h : C0 ⟶ C1)
    (eI : C0 ⟶ E) (eIc : C1 ⟶ E),
    b ≫ t = b' →
    α.hom ≫ t = g ≫ α'.hom →
    g ≫ isoIc = isoI ≫ h →
    h ≫ eIc = eI →
    b' ≫ α'.inv ≫ isoIc ≫ eIc = b ≫ α.inv ≫ isoI ≫ eI := by
  intro A0 A1 A2 B0 B1 C0 C1 E b b' t g α α' isoI isoIc h eI eIc hb ha hiso hext
  have hsq : t ≫ α'.inv = α.inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, ← ha, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  rw [← hb]
  simp only [Category.assoc]
  rw [reassoc_of% hsq, reassoc_of% hiso, hext]

/-- The chosen augmentation maps are natural in a map of resolutions. -/
private theorem cechChosenGlobalNatural (U : ι → C) (hU : J.CoversTop U)
    (F : Sheaf J AddCommGrpCat.{max u v w})
    (I I' : InjectiveResolution F) (f : I.Hom I' (𝟙 F)) :
  let ext : Sheaf J AddCommGrpCat.{max u v w} ⥤
      (WithTerminal C)ᵒᵖ ⥤ AddCommGrpCat.{max u v w} :=
    siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
  let D : Sheaf J AddCommGrpCat.{max u v w} ⥤
      CochainComplex AddCommGrpCat.{max u v w} ℕ :=
    ext ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ U)
  let augI := siteCechTotalAugmentations U hU F I
  let aI := augI.choose
  let bI := augI.choose_spec.choose
  let augI' := siteCechTotalAugmentations U hU F I'
  let aI' := augI'.choose
  let bI' := augI'.choose_spec.choose
  let tmap : (HomologicalComplex₂.flip
        ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).total
        (ComplexShape.up ℕ) ⟶
      (HomologicalComplex₂.flip
        ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).total
        (ComplexShape.up ℕ) :=
    HomologicalComplex₂.total.map
      ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
        (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
        ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom))
      (ComplexShape.up ℕ)
  let gmap : ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I'.cocomplex :=
    ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map f.hom
  aI ≫ tmap = gmap ≫ aI' := by
  classical
  intro ext D augI aI bI augI' aI' bI' tmap gmap
  have haI := augI.choose_spec.choose_spec.1
  have haI' := augI'.choose_spec.choose_spec.1

  have hnat : ∀ q : ℕ, (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
        (D.map (f.hom.f q)).f 0 =
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map (f.hom.f q)) ≫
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
    exact (congrArg (· ≫ (D.map (f.hom.f q)).f 0) hI.symm).trans
      ((TauCeti.CategoryTheory.augmentation₀_naturality
        (WithTerminal.incl.obj ∘ U) WithTerminal.starTerminal _
        (ext.map (f.hom.f q))).trans
        (congrArg (((Sheaf.Γ J AddCommGrpCat.{max u v w}).map (f.hom.f q)) ≫ ·)
          hI'))
  ext q : 1
  have hι : (HomologicalComplex₂.flip
        ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
        (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫ tmap.f q =
      (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0 ≫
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
        (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0 =
      gmap.f q ≫
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (ext.obj (I'.cocomplex.X q)).map
            (WithTerminal.starTerminal.from
              (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) := by
    simpa only [gmap, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomologicalComplex_obj_X] using hnat q
  have stepA : (aI ≫ tmap).f q = ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) ≫ tmap.f q := by
        rw [HomologicalComplex.comp_f, haI q]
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
          (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0) ≫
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
          (((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom).f q).f 0) ≫
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
          (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) =
      (gmap.f q ≫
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
  have stepD : (gmap.f q ≫
          (Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op)) ≫
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
          (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) =
      gmap.f q ≫
        ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) :=
      Category.assoc _ _ _
  have stepE : gmap.f q ≫
        ((Limits.Pi.lift fun t : Fin 1 → ι =>
            (ext.obj (I'.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t))).op) ≫
          (HomologicalComplex₂.flip
            ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).ιTotal
            (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) =
      (gmap ≫ aI').f q := by
      rw [HomologicalComplex.comp_f, haI' q]
      rfl
  exact stepA.trans (stepB.trans (stepC.trans (stepD.trans stepE)))

/-- The global-sections homology comparison is natural for maps of resolutions. -/
private theorem cechGlobalHomologyNatural
    (F : Sheaf J AddCommGrpCat.{max u v w})
    (I I' : InjectiveResolution F) (f : I.Hom I' (𝟙 F)) (n : ℕ) :
    let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let hmap : I.linearCoyonedaComplex ℤ Z ⟶ I'.linearCoyonedaComplex ℤ Z :=
      (((linearCoyoneda ℤ (Sheaf J AddCommGrpCat.{max u v w})).obj
        (Opposite.op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom
    let gmap := ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map f.hom
    homologyMap gmap n ≫ (siteGlobalSectionsHomologyIso.{w} (J := J) I'.cocomplex n).hom =
      (siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom ≫
        (forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat.{max u v w}).map
          (homologyMap hmap n) := by
  intro Z hmap gmap
  obtain ⟨e, he⟩ := HodgeAtoms.siteGlobalSectionsHomologyIso_naturality (J := J) n
  have hiso := e.hom.naturality f.hom
  simp only [← Iso.app_hom] at hiso
  rw [he I.cocomplex, he I'.cocomplex] at hiso
  exact hiso

/-- For any injective resolution, the site comparison is the augmentation composite through the
total complex, followed by the global-sections identification of derived cohomology. -/
@[blueprint "site_cech_comparison_resolution_formula"]
theorem siteCechComparisonResolutionFormula
    (U : ι → C) (hU : J.CoversTop U)
    (F : Sheaf J AddCommGrpCat.{max u v w})
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
    (I : InjectiveResolution F) (n : ℕ) :
    let aug := siteCechTotalAugmentations U hU F I
    let a := aug.choose
    let b := aug.choose_spec.choose
    letI : QuasiIso a := aug.choose_spec.choose_spec.2.2
    let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let L := I.linearCoyonedaComplex ℤ Z
    let eExt := I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
    let eExtAdd : L.homology n ≃+
        Sheaf.H F n :=
      { toEquiv := eExt.toEquiv
        map_add' := eExt.map_add }
    AddCommGrpCat.ofHom (siteCechToSheafCohomology U hU F n) =
      homologyMap b n ≫ (asIso (homologyMap a n)).inv ≫
        (siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom ≫
          eExtAdd.toAddCommGrpIso.hom := by
  classical
  intro aug a b Z L eExt eExtAdd
  have : QuasiIso a := aug.choose_spec.choose_spec.2.2
  let Ic : InjectiveResolution F := injectiveResolution F
  let f : I.Hom Ic (𝟙 F) :=
    { hom := InjectiveResolution.desc (𝟙 F) Ic I
      ι_f_zero_comp_hom_f_zero :=
        (InjectiveResolution.desc_commutes_zero (𝟙 F) Ic I).trans
          (Category.id_comp _) }
  let augIc := siteCechTotalAugmentations U hU F Ic
  let aIc := augIc.choose
  let bIc := augIc.choose_spec.choose
  have : QuasiIso aIc := augIc.choose_spec.choose_spec.2.2
  have hbI := aug.choose_spec.choose_spec.2.1
  have hbIc := augIc.choose_spec.choose_spec.2.1
  have hb := by
    refine cechTotalSquare_of_resMap U F I Ic f b bIc ?_ ?_
    · intro p; rw [hbI p]
    · intro p; rw [hbIc p]
  have ha := cechChosenGlobalNatural U hU F I Ic f
  have hbH := (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun m => homologyMap m n) hb)
  have haH := (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (fun m => homologyMap m n) ha).trans
      (HomologicalComplex.homologyMap_comp _ _ n))
  have hiso := cechGlobalHomologyNatural F I Ic f n
  have hext := linearCoyonedaExtSquare_of_resMap F I Ic f n
  have hcanon := HodgeAtoms.siteCechToSheafCohomology_canonical U hU F n
  have hcalc := cechComparisonCancel.{max u v w} _ _ _ _ (asIso (homologyMap a n))
    (asIso (homologyMap aIc n)) _ _ _ _ _ hbH haH hiso hext
  exact hcanon.trans hcalc
end HodgeAtoms.Stack
