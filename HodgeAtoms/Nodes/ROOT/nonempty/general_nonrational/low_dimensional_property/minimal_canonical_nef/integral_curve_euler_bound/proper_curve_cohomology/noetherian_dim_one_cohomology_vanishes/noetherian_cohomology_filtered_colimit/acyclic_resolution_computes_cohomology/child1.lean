module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.RightDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child5

@[expose] public section

open CategoryTheory TopCat TopologicalSpace

universe u

/-- Every acyclic resolution `0 → F → L⁰ → L¹ → ⋯` of abelian sheaves (augmentation `ι` a
monomorphism with `F → L⁰ → L¹` exact, `L` exact in every degree `n + 1`, and every `Lʲ` with
vanishing positive-degree Ext cohomology) computes Ext-defined sheaf cohomology of `F` by the
homology of its termwise global-sections complex, naturally in morphisms of resolutions. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child1"]
theorem acyclic_resolution_computes_ext_cohomology (X : TopCat.{u}) :
    letI : ∀ (F : Sheaf AddCommGrpCat.{u} X) (p : ℕ), AddCommGroup (CategoryTheory.Sheaf.H.{u} F p) :=
      fun _ _ => Abelian.Ext.instAddCommGroup
    ∃ c : ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (_ : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (_ : ∀ j, L.ExactAt (j + 1))
        (_ : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (p : ℕ),
        CategoryTheory.Sheaf.H.{u} F p ≃+
          (((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj L).homology p,
      ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (hL : ∀ j, L.ExactAt (j + 1))
        (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1)))
        (F' : Sheaf AddCommGrpCat.{u} X) (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι' : F' ⟶ L'.X 0) [Mono ι'] (hι' : ι' ≫ L'.d 0 1 = 0)
        (hex' : (ShortComplex.mk ι' (L'.d 0 1) hι').Exact) (hL' : ∀ j, L'.ExactAt (j + 1))
        (hLa' : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L'.X j) (k + 1)))
        (f : F ⟶ F') (g : L ⟶ L') (_ : ι ≫ g.f 0 = f ≫ ι')
        (p : ℕ) (x : CategoryTheory.Sheaf.H.{u} F p),
        (HomologicalComplex.homologyMap
          (((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map g) p).hom (c F L ι hι hex hL hLa p x) =
          c F' L' ι' hι' hex' hL' hLa' p (CategoryTheory.Sheaf.H.map f p x) :=
  open CategoryTheory.Category CategoryTheory.Limits Opposite in
  by
    classical
    let globalSectionsMap {L L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ}
        (g : L ⟶ L') :=
      ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map g
    let : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance
    let : Abelian (Sheaf AddCommGrpCat.{u} X) := inferInstance
    let : HasExt.{u} (Sheaf AddCommGrpCat.{u} X) := inferInstance
    let : ∀ (F : Sheaf AddCommGrpCat.{u} X) (p : ℕ), AddCommGroup (CategoryTheory.Sheaf.H.{u} F p) :=
      fun _ _ => Abelian.Ext.instAddCommGroup
    obtain ⟨d, hd⟩ := acyclic_resolution_dimension_shifting X
    have mpr3_H0_iso_globalSections :
        Nonempty (CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0 ≅
          CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := by
      let hT : IsTerminal (⊤ : Opens X) := isTerminalTop
      let e : CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0 ≅
          (CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
            (op (⊤ : Opens X)) :=
        NatIso.ofComponents
          (fun F => (CategoryTheory.Sheaf.H.equiv₀ F hT).toAddCommGrpIso)
          (by
            intro F G f
            ext x
            exact (CategoryTheory.Sheaf.H.equiv₀_naturality hT f x).symm)
      exact ⟨e ≪≫ (CategoryTheory.Sheaf.ΓNatIsoSheafSections
        (Opens.grothendieckTopology X) AddCommGrpCat.{u} hT).symm⟩
    have mpr3_H0_preservesFiniteLimits :
        PreservesFiniteLimits
          (CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0) := by
      obtain ⟨e⟩ := mpr3_H0_iso_globalSections
      exact preservesFiniteLimits_of_natIso e.symm
    let : (show Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} from
        CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0).PreservesZeroMorphisms :=
      inferInstanceAs (CategoryTheory.Sheaf.functorH.{u}
        (Opens.grothendieckTopology X) 0).PreservesZeroMorphisms
    obtain ⟨e0Γ, he0Γ⟩ := acyclic_resolution_zero_homology X
    let hT : IsTerminal (⊤ : Opens X) := isTerminalTop
    let sectionIso (F : Sheaf AddCommGrpCat.{u} X) :
        ((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
          AddCommGrpCat.{u}).obj (op (⊤ : Opens X))).obj F ≅ F.obj.obj (op (⊤ : Opens X)) :=
      (CategoryTheory.sheafSectionsNatIsoEvaluation
        (Opens.grothendieckTopology X) AddCommGrpCat.{u}).app F
    let gammaSectionIso (F : Sheaf AddCommGrpCat.{u} X) :
        ((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
          AddCommGrpCat.{u}).obj (op (⊤ : Opens X))).obj F ≅
          (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj F :=
      (CategoryTheory.Sheaf.ΓNatIsoSheafSections
        (Opens.grothendieckTopology X) AddCommGrpCat.{u} hT).symm.app F
    let η0 (F : Sheaf AddCommGrpCat.{u} X) : CategoryTheory.Sheaf.H.{u} F 0 ≃+
        (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj F := by
      let e₁ : ↑(F.obj.obj (op (⊤ : Opens X))) ≃+
          ↑(((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
            AddCommGrpCat.{u}).obj (op (⊤ : Opens X))).obj F) :=
        (sectionIso F).symm.addCommGroupIsoToAddEquiv
      let e₂ : ↑(((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
          AddCommGrpCat.{u}).obj (op (⊤ : Opens X))).obj F) ≃+
          ↑((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj F) :=
        (gammaSectionIso F).addCommGroupIsoToAddEquiv
      exact (CategoryTheory.Sheaf.H.equiv₀ F hT).trans (e₁.trans e₂)
    have hη0 (F G : Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G)
        (x : CategoryTheory.Sheaf.H.{u} F 0) :
        ((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X)
          AddCommGrpCat.{u}).map f).hom (η0 F x) =
          η0 G (CategoryTheory.Sheaf.H.map f 0 x) := by
      let e₁ (F : Sheaf AddCommGrpCat.{u} X) :=
        (sectionIso F).symm.addCommGroupIsoToAddEquiv
      let e₂ (F : Sheaf AddCommGrpCat.{u} X) :=
        (gammaSectionIso F).addCommGroupIsoToAddEquiv
      change ((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X)
          AddCommGrpCat.{u}).map f).hom (e₂ F (e₁ F ((CategoryTheory.Sheaf.H.equiv₀ F hT) x))) =
        e₂ G (e₁ G ((CategoryTheory.Sheaf.H.equiv₀ G hT)
          (CategoryTheory.Sheaf.H.map f 0 x)))
      have hequiv := CategoryTheory.Sheaf.H.equiv₀_naturality hT f x
      have hsection := ConcreteCategory.congr_hom
        ((CategoryTheory.sheafSectionsNatIsoEvaluation
          (Opens.grothendieckTopology X) AddCommGrpCat.{u}).symm.hom.naturality f)
        ((CategoryTheory.Sheaf.H.equiv₀ F hT) x)
      have hgamma := ConcreteCategory.congr_hom
        ((CategoryTheory.Sheaf.ΓNatIsoSheafSections
          (Opens.grothendieckTopology X) AddCommGrpCat.{u} hT).symm.hom.naturality f)
        (e₁ F ((CategoryTheory.Sheaf.H.equiv₀ F hT) x))
      calc
        _ = e₂ G
              (((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
                AddCommGrpCat.{u}).obj (op (⊤ : Opens X))).map f
                (e₁ F ((CategoryTheory.Sheaf.H.equiv₀ F hT) x))) := hgamma.symm
        _ = e₂ G (e₁ G ((f.hom.app (op (⊤ : Opens X)))
              ((CategoryTheory.Sheaf.H.equiv₀ F hT) x))) := by
                exact congrArg (e₂ G) hsection.symm
        _ = _ := by
              rw [hequiv]
    choose ePos hePos using acyclic_resolution_positive_comparison_natural X
    refine ⟨fun F L ι _ hι hex hL hLa p => match p with
      | 0 => (η0 F).trans (e0Γ F L ι hι hex).addCommGroupIsoToAddEquiv
      | n + 1 => ePos F L ι hι hex hL hLa n, ?_⟩
    intro F L ι hm hι hex hL hLa F' L' ι' hm' hι' hex' hL' hLa' f g h p x
    cases p with
    | zero =>
      change (HomologicalComplex.homologyMap (globalSectionsMap g) 0).hom
          ((e0Γ F L ι hι hex).hom.hom (η0 F x)) =
        (e0Γ F' L' ι' hι' hex').hom.hom (η0 F' (CategoryTheory.Sheaf.H.map f 0 x))
      calc
        _ = (e0Γ F' L' ι' hι' hex').hom.hom
              (((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X)
                AddCommGrpCat.{u}).map f).hom (η0 F x)) :=
              ConcreteCategory.congr_hom (he0Γ F L ι hι hex F' L' ι' hι' hex' f g h) (η0 F x)
        _ = _ := congrArg ((e0Γ F' L' ι' hι' hex').hom.hom) (hη0 F F' f x)
    | succ n =>
      exact hePos F L ι hι hex hL hLa F' L' ι' hι' hex' hL' hLa' f g h n x
