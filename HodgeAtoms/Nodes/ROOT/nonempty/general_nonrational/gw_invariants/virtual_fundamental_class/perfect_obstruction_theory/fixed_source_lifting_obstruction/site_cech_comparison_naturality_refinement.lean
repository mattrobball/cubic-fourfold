module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_global_sections_homology_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.site_cech_comparison_naturality_refinement_squares

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms.Stack

universe z w v u

attribute [local instance] _root_.HodgeAtoms.siteCechTotalComplexShape
attribute [local instance]
  _root_.HodgeAtoms.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeWithTerminalSiteCechPresheaf
attribute [local instance] _root_.HodgeAtoms.instTensorSignsNatUp_hodgeAtoms

/-- Total-complex refinement step: for a refinement `r : W ⟶ V`, the total complexes of the
Čech bicomplexes of a fixed injective resolution are intertwined, for both augmentations
characterised by their component formulas. -/
private theorem siteCechTotalRefinement
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasFiniteProducts (WithTerminal C)]
    (V W : FormalCoproduct.{max u v w} C) (r : W ⟶ V)
    (F : Sheaf J AddCommGrpCat.{max u v w}) (I : InjectiveResolution F) :
    let incl : C ⥤ WithTerminal C := WithTerminal.incl
    let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
    let Dv := extension ⋙ cechComplexFunctor (incl.obj ∘ V.obj)
    let Dw := extension ⋙ cechComplexFunctor (incl.obj ∘ W.obj)
    let Bv := HomologicalComplex₂.flip
      ((Dv.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    let Bw := HomologicalComplex₂.flip
      ((Dw.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    let S := ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex
    let Totv := Bv.total (ComplexShape.up ℕ)
    let Totw := Bw.total (ComplexShape.up ℕ)
    let φref : FormalCoproduct.mk _ (incl.obj ∘ W.obj) ⟶
        FormalCoproduct.mk _ (incl.obj ∘ V.obj) :=
      ⟨r.f, fun j => incl.map (r.φ j)⟩
    let rF : Dv.obj F ⟶ Dw.obj F :=
      TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref
    ∃ t : Totv ⟶ Totw,
      (∀ (aV : S ⟶ Totv) (aW : S ⟶ Totw),
        (∀ q : ℕ, aV.f q =
          (Limits.Pi.lift fun s : Fin 1 → V.I =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
            Bv.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
        (∀ q : ℕ, aW.f q =
          (Limits.Pi.lift fun s : Fin 1 → W.I =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((incl.obj ∘ W.obj) ∘ s))).op) ≫
            Bw.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
        aV ≫ t = aW) ∧
      (∀ (bV : Dv.obj F ⟶ Totv) (bW : Dw.obj F ⟶ Totw),
        (∀ p : ℕ, bV.f p =
          (Dv.map (I.ι.f 0)).f p ≫
            Bv.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) →
        (∀ p : ℕ, bW.f p =
          (Dw.map (I.ι.f 0)).f p ≫
            Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) →
        bV ≫ t = rF ≫ bW) := by
  intro incl extension Dv Dw Bv Bw S Totv Totw φref rF
  let ψ : Dv ⟶ Dw :=
    { app := fun X => TauCeti.CategoryTheory.cechComplexMap (extension.obj X) φref
      naturality := by
        intro X Y α
        exact TauCeti.CategoryTheory.cechComplexMap_naturality _ _ φref }
  let φpre := (ψ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  let φB := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
    (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map φpre
  let t : Totv ⟶ Totw := HomologicalComplex₂.total.map φB (ComplexShape.up ℕ)
  have hφB : ∀ (p q : ℕ), (φB.f p).f q =
      (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f p := by
    intro p q
    show (((HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map φpre).f p).f q = _
    rw [HomologicalComplex₂.flipFunctor_map_f_f]
    rfl
  refine ⟨t, ?_, ?_⟩
  · intro aV aW haV haW
    apply HomologicalComplex.hom_ext
    intro q
    have hι : Bv.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫ t.f q =
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 ≫
          Bw.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) := by
      rw [show t = HomologicalComplex₂.total.map φB (ComplexShape.up ℕ) from rfl,
        HomologicalComplex₂.ιTotal_map Bv Bw φB (ComplexShape.up ℕ) 0 q q (Nat.zero_add q),
        hφB 0 q]
    have hπ : (Limits.Pi.lift fun s : Fin 1 → V.I =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 =
        (Limits.Pi.lift fun s : Fin 1 → W.I =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ W.obj) ∘ s))).op) := by
      refine Limits.Pi.hom_ext _ _ fun s => ?_
      have hterm : (WithTerminal.starTerminal.from
            (∏ᶜ ((incl.obj ∘ V.obj) ∘ (φref.f ∘ s)))).op ≫
          (Limits.Pi.map (fun j => φref.φ (s j))).op =
          (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ W.obj) ∘ s))).op := by
        rw [← op_comp]
        exact congrArg Quiver.Hom.op (WithTerminal.starTerminal.hom_ext _ _)
      trans (Limits.Pi.lift fun s : Fin 1 → V.I =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
          ((TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 ≫
            Limits.Pi.π _ s)
      · exact Category.assoc _ _ _
      trans (Limits.Pi.lift fun s : Fin 1 → V.I =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
          (Limits.Pi.π _ (φref.f ∘ s) ≫
            (extension.obj (I.cocomplex.X q)).map
              (Limits.Pi.map (fun j => φref.φ (s j))).op)
      · exact congrArg _ (TauCeti.CategoryTheory.cechComplexMap_f_π
          (extension.obj (I.cocomplex.X q)) φref 0 s)
      trans ((Limits.Pi.lift fun s : Fin 1 → V.I =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
          Limits.Pi.π _ (φref.f ∘ s)) ≫
          (extension.obj (I.cocomplex.X q)).map
            (Limits.Pi.map (fun j => φref.φ (s j))).op
      · exact (Category.assoc _ _ _).symm
      trans (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ (φref.f ∘ s)))).op ≫
          (extension.obj (I.cocomplex.X q)).map
            (Limits.Pi.map (fun j => φref.φ (s j))).op
      · rw [Limits.Pi.lift_comp_π]
      trans (extension.obj (I.cocomplex.X q)).map
            ((WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ (φref.f ∘ s)))).op ≫
              (Limits.Pi.map (fun j => φref.φ (s j))).op)
      · exact ((extension.obj (I.cocomplex.X q)).map_comp _ _).symm
      trans (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ W.obj) ∘ s))).op
      · exact congrArg _ hterm
      · exact (Limits.Pi.lift_comp_π
          (fun s : Fin 1 → W.I => (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ W.obj) ∘ s))).op) s).symm
    trans aV.f q ≫ t.f q
    · exact HomologicalComplex.comp_f _ _ _
    trans ((Limits.Pi.lift fun s : Fin 1 → V.I =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
        Bv.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) ≫ t.f q
    · exact congrArg (· ≫ t.f q) (haV q)
    trans (Limits.Pi.lift fun s : Fin 1 → V.I =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
        (Bv.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫ t.f q)
    · exact Category.assoc _ _ _
    trans (Limits.Pi.lift fun s : Fin 1 → V.I =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
        ((TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 ≫
          Bw.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q))
    · exact congrArg _ hι
    trans ((Limits.Pi.lift fun s : Fin 1 → V.I =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V.obj) ∘ s))).op) ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0) ≫
        Bw.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)
    · exact (Category.assoc _ _ _).symm
    trans (Limits.Pi.lift fun s : Fin 1 → W.I =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ W.obj) ∘ s))).op) ≫
        Bw.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)
    · exact congrArg (· ≫ Bw.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) hπ
    · exact (haW q).symm
  · intro bV bW hbV hbW
    apply HomologicalComplex.hom_ext
    intro p
    have hnat : (Dv.map (I.ι.f 0)).f p ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p =
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref).f p ≫
          (Dw.map (I.ι.f 0)).f p :=
      congrArg (fun φ => φ.f p)
        (TauCeti.CategoryTheory.cechComplexMap_naturality (extension.obj F)
          (extension.map (I.ι.f 0)) φref)
    have hι : Bv.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p) ≫ t.f p =
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p ≫
          Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p) := by
      rw [show t = HomologicalComplex₂.total.map φB (ComplexShape.up ℕ) from rfl,
        HomologicalComplex₂.ιTotal_map Bv Bw φB (ComplexShape.up ℕ) p 0 p (Nat.add_zero p),
        hφB p 0]
    trans bV.f p ≫ t.f p
    · exact HomologicalComplex.comp_f _ _ _
    trans ((Dv.map (I.ι.f 0)).f p ≫
        Bv.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) ≫ t.f p
    · exact congrArg (· ≫ t.f p) (hbV p)
    trans (Dv.map (I.ι.f 0)).f p ≫
        (Bv.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p) ≫ t.f p)
    · exact Category.assoc _ _ _
    trans (Dv.map (I.ι.f 0)).f p ≫
        ((TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p ≫
          Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p))
    · exact congrArg _ hι
    trans ((Dv.map (I.ι.f 0)).f p ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p) ≫
        Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)
    · exact (Category.assoc _ _ _).symm
    trans ((TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref).f p ≫
        (Dw.map (I.ι.f 0)).f p) ≫
        Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)
    · exact congrArg (· ≫ Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) hnat
    trans (TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref).f p ≫
        ((Dw.map (I.ι.f 0)).f p ≫
          Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p))
    · exact Category.assoc _ _ _
    trans rF.f p ≫ ((Dw.map (I.ι.f 0)).f p ≫
        Bw.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p))
    · exact rfl
    · rw [HomologicalComplex.comp_f, hbW p]

/-- Abstract cancellation: if the two augmentations and the later identifications intertwine
maps of complexes, then the comparison composites intertwine the induced maps. -/
private theorem cechComparisonCancelOfMap : ∀ {A0 A1 A2 A3 B0 B1 C0 C1 E0 E1 :
      AddCommGrpCat.{z}}
    (bF : A0 ⟶ A1) (bG : A3 ⟶ A2) (t : A1 ⟶ A2) (Df : A0 ⟶ A3)
    (α : B0 ≅ A1) (α' : B1 ≅ A2) (g : B0 ⟶ B1)
    (isoF : B0 ⟶ C0) (isoG : B1 ⟶ C1) (hmapH : C0 ⟶ C1)
    (eF : C0 ⟶ E0) (eG : C1 ⟶ E1) (φH : E0 ⟶ E1),
    bF ≫ t = Df ≫ bG →
    α.hom ≫ t = g ≫ α'.hom →
    g ≫ isoG = isoF ≫ hmapH →
    hmapH ≫ eG = eF ≫ φH →
    Df ≫ (bG ≫ α'.inv ≫ isoG ≫ eG) = (bF ≫ α.inv ≫ isoF ≫ eF) ≫ φH := by
  intro A0 A1 A2 A3 B0 B1 C0 C1 E0 E1 bF bG t Df α α' g isoF isoG hmapH eF eG φH
    hb ha hiso hext
  have hsq : t ≫ α'.inv = α.inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, ← ha, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  simp only [← Category.assoc]
  rw [← hb]
  simp only [Category.assoc]
  rw [reassoc_of% hsq, reassoc_of% hiso, hext]

/-- The global-sections homology comparison is natural for a map of resolutions over `f`. -/
private theorem cechGlobalHomologySquare_of_map
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    (F G : Sheaf J AddCommGrpCat.{max u v w}) (f : F ⟶ G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G) (φ : I.Hom I' f) (n : ℕ) :
    let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let hmap : I.linearCoyonedaComplex ℤ Z ⟶ I'.linearCoyonedaComplex ℤ Z :=
      (((linearCoyoneda ℤ (Sheaf J AddCommGrpCat.{max u v w})).obj
        (Opposite.op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom
    let gmap := ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map φ.hom
    homologyMap gmap n ≫ (HodgeAtoms.siteGlobalSectionsHomologyIso.{w} (J := J) I'.cocomplex n).hom =
      (HodgeAtoms.siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom ≫
        (forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat.{max u v w}).map
          (homologyMap hmap n) := by
  intro Z hmap gmap
  obtain ⟨e, he⟩ := HodgeAtoms.siteGlobalSectionsHomologyIso_naturality (J := J) n
  have hiso := e.hom.naturality φ.hom
  simp only [← Iso.app_hom] at hiso
  rw [he I.cocomplex, he I'.cocomplex] at hiso
  exact hiso

/-- The forgotten linear-coyoneda homology map induced by a map of resolutions over `f`,
followed by the target Ext identification, is the source Ext identification followed by the
map induced by `f` on sheaf cohomology. -/
private theorem linearCoyonedaExtSquare_of_map
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]
    (F G : Sheaf J AddCommGrpCat.{max u v w}) (f : F ⟶ G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G) (φ : I.Hom I' f) (n : ℕ) :
    let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let hmap : I.linearCoyonedaComplex ℤ Z ⟶ I'.linearCoyonedaComplex ℤ Z :=
      (((linearCoyoneda ℤ (Sheaf J AddCommGrpCat.{max u v w})).obj
        (Opposite.op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom
    let eExt := I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
    let eExt' := I'.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
    let eExtAdd : (forget₂ (ModuleCat.{max u v w} ℤ)
        AddCommGrpCat.{max u v w}).obj
        ((I.linearCoyonedaComplex ℤ Z).homology n) ≃+
        AddCommGrpCat.of (Sheaf.H F n) :=
      { toEquiv := eExt.toEquiv
        map_add' := eExt.map_add }
    let eExtAdd' : (I'.linearCoyonedaComplex ℤ Z).homology n ≃+
        AddCommGrpCat.of (Sheaf.H G n) :=
      { toEquiv := eExt'.toEquiv
        map_add' := eExt'.map_add }
    (forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat.{max u v w}).map
        (homologyMap hmap n) ≫ eExtAdd'.toAddCommGrpIso.hom =
      eExtAdd.toAddCommGrpIso.hom ≫ (Sheaf.functorH J n).map f := by
  intro Z hmap eExt eExt' eExtAdd eExtAdd'
  ext x
  have hx := I.homologyLinearCoyonedaEquiv_naturality I' φ n x
  exact hx.trans (Sheaf.H.map_apply f (eExt x)).symm

/-- The chosen Čech-side augmentations commute with the total map induced by a map of
injective resolutions over `f`. -/
private theorem cechChosenTotalNatural_of_map
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasFiniteProducts (WithTerminal C)] {ι : Type (max u v w)} (U : ι → C)
    (hU : J.CoversTop U)
    (F G : Sheaf J AddCommGrpCat.{max u v w}) (f : F ⟶ G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G) (φ : I.Hom I' f) :
    let ext : Sheaf J AddCommGrpCat.{max u v w} ⥤
        (WithTerminal C)ᵒᵖ ⥤ AddCommGrpCat.{max u v w} :=
      siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
    let D : Sheaf J AddCommGrpCat.{max u v w} ⥤
        CochainComplex AddCommGrpCat.{max u v w} ℕ :=
      ext ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ U)
    let augI := siteCechTotalAugmentations U hU F I
    let bI := augI.choose_spec.choose
    let augI' := siteCechTotalAugmentations U hU G I'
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
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom))
        (ComplexShape.up ℕ)
    bI ≫ tmap = (D.map f) ≫ bI' := by
  intro ext D augI bI augI' bI' tmap
  refine cechTotalSquare_of_map C J U F G f I I' φ bI bI' ?_ ?_
  · intro p
    rw [augI.choose_spec.choose_spec.2.1 p]
  · intro p
    rw [augI'.choose_spec.choose_spec.2.1 p]

/-- The chosen global-sections augmentations commute with the total map induced by a map of
injective resolutions over `f`. -/
private theorem cechChosenGlobalNatural_of_map
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasFiniteProducts (WithTerminal C)] {ι : Type (max u v w)} (U : ι → C)
    (hU : J.CoversTop U)
    (F G : Sheaf J AddCommGrpCat.{max u v w}) (f : F ⟶ G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G) (φ : I.Hom I' f) :
    let ext : Sheaf J AddCommGrpCat.{max u v w} ⥤
        (WithTerminal C)ᵒᵖ ⥤ AddCommGrpCat.{max u v w} :=
      siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
    let D : Sheaf J AddCommGrpCat.{max u v w} ⥤
        CochainComplex AddCommGrpCat.{max u v w} ℕ :=
      ext ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ U)
    let augI := siteCechTotalAugmentations U hU F I
    let aI := augI.choose
    let augI' := siteCechTotalAugmentations U hU G I'
    let aI' := augI'.choose
    let tmap : (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).total
          (ComplexShape.up ℕ) ⟶
        (HomologicalComplex₂.flip
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).total
          (ComplexShape.up ℕ) :=
      HomologicalComplex₂.total.map
        ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
          (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom))
        (ComplexShape.up ℕ)
    let gmap : ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I'.cocomplex :=
      ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map φ.hom
    aI ≫ tmap = gmap ≫ aI' := by
  intro ext D augI aI augI' aI' tmap gmap
  exact cechGlobalSquare_of_map C J U F G f I I' φ aI aI'
    augI.choose_spec.choose_spec.1 augI'.choose_spec.choose_spec.1

/-- Naturality of the site Čech comparison in the coefficient sheaf for one covering family. -/
private theorem siteCechComparisonNaturality
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]
    [HasFiniteProducts (WithTerminal C)]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
    (V : FormalCoproduct.{max u v w} C) (hV : J.CoversTop V.obj)
    {F G : Sheaf J AddCommGrpCat.{max u v w}} (f : F ⟶ G) (n : ℕ) :
    homologyMap
        (((siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w}) ⋙
          cechComplexFunctor (WithTerminal.incl.obj ∘ V.obj)).map f)) n ≫
      AddCommGrpCat.ofHom
        (siteCechToSheafCohomology.{max u v w, w, v, u} V.obj hV G n) =
    AddCommGrpCat.ofHom
        (siteCechToSheafCohomology.{max u v w, w, v, u} V.obj hV F n) ≫
      (Sheaf.functorH.{max u v w, max u v w, v, u} J n).map f := by
  let IF : InjectiveResolution F := injectiveResolution F
  let IG : InjectiveResolution G := injectiveResolution G
  let φ : IF.Hom IG f :=
    { hom := InjectiveResolution.desc f IG IF
      ι_f_zero_comp_hom_f_zero := by
        simpa using InjectiveResolution.desc_commutes_zero f IG IF }
  let augF := siteCechTotalAugmentations V.obj hV F IF
  let aF := augF.choose
  let augG := siteCechTotalAugmentations V.obj hV G IG
  let aG := augG.choose
  haveI : QuasiIso aF := augF.choose_spec.choose_spec.2.2
  haveI : QuasiIso aG := augG.choose_spec.choose_spec.2.2
  let D := siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w}) ⋙
    cechComplexFunctor (WithTerminal.incl.obj ∘ V.obj)
  have hb_sq := cechChosenTotalNatural_of_map C J V.obj hV F G f IF IG φ
  have ha_sq := cechChosenGlobalNatural_of_map C J V.obj hV F G f IF IG φ
  have hbH :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (fun m => homologyMap m n) hb_sq).trans
        (HomologicalComplex.homologyMap_comp _ _ n))
  have haH :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (fun m => homologyMap m n) ha_sq).trans
        (HomologicalComplex.homologyMap_comp _ _ n))
  have hiso := cechGlobalHomologySquare_of_map C J F G f IF IG φ n
  have hext := linearCoyonedaExtSquare_of_map C J F G f IF IG φ n
  have hcompF := HodgeAtoms.siteCechToSheafCohomology_canonical V.obj hV F n
  have hcompG := HodgeAtoms.siteCechToSheafCohomology_canonical V.obj hV G n
  have hcalc := cechComparisonCancelOfMap.{max u v w} _ _ _ _
    (asIso (homologyMap aF n)) (asIso (homologyMap aG n)) _ _ _ _ _ _ _
    hbH haH hiso hext
  exact (congrArg (homologyMap (D.map f) n ≫ ·) hcompG).trans
    (hcalc.trans (congrArg (· ≫ (Sheaf.functorH J n).map f) hcompF.symm))

/-- Applying homology to two commuting squares between cochain complexes. -/
private theorem homologySquaresOfSquares {S T0 T1 C0 C1 : CochainComplex AddCommGrpCat.{z} ℕ}
    {aV : S ⟶ T0} {t : T0 ⟶ T1} {aW : S ⟶ T1} {bV : C0 ⟶ T0} {rF : C0 ⟶ C1} {bW : C1 ⟶ T1}
    (ha : aV ≫ t = aW) (hb : bV ≫ t = rF ≫ bW) (n : ℕ) :
    homologyMap aV n ≫ homologyMap t n = homologyMap aW n ∧
    homologyMap bV n ≫ homologyMap t n = homologyMap rF n ≫ homologyMap bW n :=
  ⟨(HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      (congrArg (fun m => homologyMap m n) ha),
   (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (fun m => homologyMap m n) hb).trans
        (HomologicalComplex.homologyMap_comp _ _ n))⟩

/-- Homology-level refinement squares: for the canonical injective resolution, the total
refinement map intertwines both augmentations after applying homology. -/
private theorem totalRefinementHomologySquares
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasFiniteProducts (WithTerminal C)]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
    (V W : FormalCoproduct.{max u v w} C) (hV : J.CoversTop V.obj)
    (hW : J.CoversTop W.obj) (r : W ⟶ V)
    (F : Sheaf J AddCommGrpCat.{max u v w}) (n : ℕ) :
    let I : InjectiveResolution F := injectiveResolution F
    let augV := siteCechTotalAugmentations V.obj hV F I
    let aV := augV.choose
    let bV := augV.choose_spec.choose
    let augW := siteCechTotalAugmentations W.obj hW F I
    let aW := augW.choose
    let bW := augW.choose_spec.choose
    let φref : FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ W.obj) ⟶
        FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V.obj) :=
      ⟨r.f, fun j => WithTerminal.incl.map (r.φ j)⟩
    let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
    let rF : ((extension ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ V.obj)).obj F) ⟶
        ((extension ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ W.obj)).obj F) :=
      TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref
    ∃ t : (HomologicalComplex₂.flip
          (((extension ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ V.obj)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex)).total (ComplexShape.up ℕ) ⟶
        (HomologicalComplex₂.flip
          (((extension ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ W.obj)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex)).total (ComplexShape.up ℕ),
      homologyMap aV n ≫ homologyMap t n = homologyMap aW n ∧
      homologyMap bV n ≫ homologyMap t n = homologyMap rF n ≫ homologyMap bW n := by
  intro I augV aV bV augW aW bW φref extension rF
  obtain ⟨t, htA, htB⟩ := siteCechTotalRefinement C J V W r F I
  have haV := augV.choose_spec.choose_spec.1
  have hbV := augV.choose_spec.choose_spec.2.1
  have haW := augW.choose_spec.choose_spec.1
  have hbW := augW.choose_spec.choose_spec.2.1
  have ha_sq : aV ≫ t = aW := by
    refine htA aV aW ?_ ?_
    · intro q
      exact haV q
    · intro q
      exact haW q
  have hb_sq : bV ≫ t = rF ≫ bW := by
    refine htB bV bW ?_ ?_
    · intro p
      rw [hbV p]
    · intro p
      rw [hbW p]
  exact ⟨t, homologySquaresOfSquares ha_sq hb_sq n⟩

/-- Compatibility of the site Čech comparison with refinement of covering families. -/
private theorem siteCechComparisonRefinement
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]
    [HasFiniteProducts (WithTerminal C)]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
    (V W : FormalCoproduct.{max u v w} C) (hV : J.CoversTop V.obj)
    (hW : J.CoversTop W.obj) (r : W ⟶ V)
    (F : Sheaf J AddCommGrpCat.{max u v w}) :
    ∃ rF : ((siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w}) ⋙
        cechComplexFunctor (WithTerminal.incl.obj ∘ V.obj)).obj F) ⟶
      ((siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w}) ⋙
        cechComplexFunctor (WithTerminal.incl.obj ∘ W.obj)).obj F),
      (∀ (p : ℕ) (t : Fin (p + 1) → W.I),
        rF.f p ≫ Limits.Pi.π _ t =
          Limits.Pi.π _ (r.f ∘ t) ≫
            ((siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})).obj F).map
              (Limits.Pi.map (fun j => WithTerminal.incl.map (r.φ (t j)))).op) ∧
      (∀ n : ℕ,
        homologyMap rF n ≫ AddCommGrpCat.ofHom
            (siteCechToSheafCohomology.{max u v w, w, v, u} W.obj hW F n) =
          AddCommGrpCat.ofHom
            (siteCechToSheafCohomology.{max u v w, w, v, u} V.obj hV F n)) := by
  let φref : FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ W.obj) ⟶
      FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V.obj) :=
    ⟨r.f, fun j => WithTerminal.incl.map (r.φ j)⟩
  let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
  let rF : ((extension ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ V.obj)).obj F) ⟶
      ((extension ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ W.obj)).obj F) :=
    TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref
  refine ⟨rF, ?_, ?_⟩
  · intro p t
    exact TauCeti.CategoryTheory.cechComplexMap_f_π (extension.obj F) φref p t
  · intro n
    let I : InjectiveResolution F := injectiveResolution F
    let augV := siteCechTotalAugmentations V.obj hV F I
    let aV := augV.choose
    let bV := augV.choose_spec.choose
    haveI : QuasiIso aV := augV.choose_spec.choose_spec.2.2
    let augW := siteCechTotalAugmentations W.obj hW F I
    let aW := augW.choose
    let bW := augW.choose_spec.choose
    haveI : QuasiIso aW := augW.choose_spec.choose_spec.2.2
    obtain ⟨t, haH, hbH⟩ := totalRefinementHomologySquares C J V W hV hW r F n
    let ZF : Sheaf J AddCommGrpCat.{max u v w} :=
      (constantSheaf J AddCommGrpCat.{max u v w}).obj
        (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let eExt := I.homologyLinearCoyonedaEquiv (k := ℤ) (X := ZF) n
    let eExtAdd : (forget₂ (ModuleCat.{max u v w} ℤ)
        AddCommGrpCat.{max u v w}).obj
        ((I.linearCoyonedaComplex ℤ ZF).homology n) ≃+
        AddCommGrpCat.of (Sheaf.H F n) :=
      { toEquiv := eExt.toEquiv
        map_add' := eExt.map_add }
    have hcompV := HodgeAtoms.siteCechToSheafCohomology_canonical V.obj hV F n
    have hcompW := HodgeAtoms.siteCechToSheafCohomology_canonical W.obj hW F n
    let eHom := eExtAdd.toAddCommGrpIso.hom
    have hext' := (Category.id_comp eHom).trans (Category.comp_id eHom).symm
    have hcancel := cechComparisonCancelOfMap.{max u v w} _ _ _ _
      (asIso (homologyMap aV n)) (asIso (homologyMap aW n)) (𝟙 _)
      (HodgeAtoms.siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom
      (HodgeAtoms.siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom
      (𝟙 _) _ _ (𝟙 _)
      hbH (haH.trans (Category.id_comp _).symm) (by simp) hext'
    exact (congrArg (homologyMap rF n ≫ ·) hcompW).trans
      (hcancel.trans
        ((Category.comp_id _).trans (congrArg (fun x => x) hcompV.symm)))

/-- The site Čech comparison is natural in the coefficient sheaf and compatible with refinement
of covering families. -/
@[blueprint "site_cech_comparison_naturality_refinement"]
theorem siteCechComparisonNaturalityRefinement
    (C : Type u) [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]
    [HasFiniteProducts (WithTerminal C)]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})] :
    let incl : C ⥤ WithTerminal C := WithTerminal.incl
    let U := fun (V : FormalCoproduct.{max u v w} C) => incl.obj ∘ V.obj
    let P : Sheaf J AddCommGrpCat.{max u v w} ⥤ (WithTerminal C)ᵒᵖ ⥤
        AddCommGrpCat.{max u v w} :=
      siteCechPresheaf
    let Cech := fun V => P ⋙ cechComplexFunctor (U V)
    let comparison := fun (V : FormalCoproduct.{max u v w} C) (hV : J.CoversTop V.obj)
        (F : Sheaf J AddCommGrpCat.{max u v w}) n =>
      AddCommGrpCat.ofHom (siteCechToSheafCohomology.{max u v w, w, v, u} V.obj hV F n)
    (∀ (V : FormalCoproduct.{max u v w} C) (hV : J.CoversTop V.obj)
        {F G : Sheaf J AddCommGrpCat.{max u v w}} (f : F ⟶ G) (n : ℕ),
      homologyMap ((Cech V).map f) n ≫ comparison V hV G n =
        comparison V hV F n ≫ (Sheaf.functorH.{max u v w, max u v w, v, u} J n).map f) ∧
    (∀ (V W : FormalCoproduct.{max u v w} C) (hV : J.CoversTop V.obj)
        (hW : J.CoversTop W.obj) (r : W ⟶ V)
        (F : Sheaf J AddCommGrpCat.{max u v w}),
      let P_F := P.obj F
      ∃ rF : (Cech V).obj F ⟶ (Cech W).obj F,
        (∀ (p : ℕ) (t : Fin (p + 1) → W.I),
          rF.f p ≫ Limits.Pi.π _ t =
            Limits.Pi.π _ (r.f ∘ t) ≫ P_F.map
              (Limits.Pi.map (fun j => incl.map (r.φ (t j)))).op) ∧
        (∀ n : ℕ, homologyMap rF n ≫ comparison W hW F n =
          comparison V hV F n)) := by
  refine ⟨fun V hV F G f n => siteCechComparisonNaturality C J V hV f n,
    fun V W hV hW r F => siteCechComparisonRefinement C J V W hV hW r F⟩
end HodgeAtoms.Stack
