module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism.compatible_injective_resolutions.c
public import Mathlib.Algebra.Category.Grp.AB

/-!
The connecting morphism of the right-derived global-sections functors.  The construction
uses compatible injective resolutions, the termwise global-sections complex, and Mathlib's
snake boundary.  Existence and independence of compatible resolutions are proved separately.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms



/-- The injective horseshoe iteration child yields compatible resolutions lifting a short exact
sequence, with a splitting in every degree. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism.compatible_injective_resolutions"]
theorem exists_compatible_injective_resolutions (X : TopCat.{u})
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})) (hS : S.ShortExact) :
    ∃ (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
      (I₃ : InjectiveResolution S.X₃) (f : I₁.Hom I₂ S.f) (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
  exists_injective_horseshoe (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) S hS




/-- The canonical connecting morphism for the right-derived global-sections functors,
with Mathlib's lift-cocycle, differential, first-complex convention. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism"]
noncomputable def rightDerivedConnectingMorphism (X : TopCat.{u})
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})) (hS : S.ShortExact) (q : ℕ) :
    (@Functor.rightDerived _ _ _ _ _ _ _ (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) q).obj S.X₃ ⟶
      (@Functor.rightDerived _ _ _ _ _ _ _ (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) (q + 1)).obj
        S.X₁ := by
  classical
  have e₀ := exists_compatible_injective_resolutions X S hS
  let I₁ : InjectiveResolution S.X₁ := e₀.choose
  have e₁ : ∃ (I₂ : InjectiveResolution S.X₂)
      (I₃ : InjectiveResolution S.X₃)
      (f : I₁.Hom I₂ S.f)
      (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₀.choose_spec
  let I₂ : InjectiveResolution S.X₂ := e₁.choose
  have e₂ : ∃ (I₃ : InjectiveResolution S.X₃)
      (f : I₁.Hom I₂ S.f)
      (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₁.choose_spec
  let I₃ : InjectiveResolution S.X₃ := e₂.choose
  have e₃ : ∃ (f : I₁.Hom I₂ S.f)
      (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₂.choose_spec
  let f : I₁.Hom I₂ S.f := e₃.choose
  have e₄ : ∃ (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₃.choose_spec
  let g : I₂.Hom I₃ S.g := e₄.choose
  have e₅ : ∃ (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₄.choose_spec
  let w : f.hom ≫ g.hom = 0 := e₅.choose
  have split : ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) := e₅.choose_spec
  let Γ := Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  letI : Γ.Additive :=
    (constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive
  let R := ShortComplex.mk f.hom g.hom w
  let T := R.map (Γ.mapHomologicalComplex (ComplexShape.up ℕ))
  have hT : T.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact ((Classical.choice (split n)).map Γ).shortExact
  have boundary : ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₃.cocomplex).homology q ⟶
      ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₁.cocomplex).homology (q + 1) :=
    hT.δ q (q + 1) rfl
  exact (I₃.isoRightDerivedObj Γ q).hom ≫ boundary ≫
    (I₁.isoRightDerivedObj Γ (q + 1)).inv

/-- The canonical right-derived connecting morphism is the transported snake boundary for
some compatible degreewise split triple of injective resolutions lifting the short complex. -/
theorem rightDerivedConnectingMorphism_eq_transport (X : TopCat.{u})
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    [hΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (hS : S.ShortExact) (q : ℕ) :
    ∃ (J₁ : InjectiveResolution S.X₁) (J₂ : InjectiveResolution S.X₂)
      (J₃ : InjectiveResolution S.X₃) (fJ : J₁.Hom J₂ S.f) (gJ : J₂.Hom J₃ S.g)
      (wJ : fJ.hom ≫ gJ.hom = 0)
      (splitJ : ∀ n : ℕ, (((ShortComplex.mk fJ.hom gJ.hom wJ).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting)),
      HodgeAtoms.rightDerivedConnectingMorphism X S hS q =
        (@InjectiveResolution.isoRightDerivedObj _ _ _ _ _ _ _ _ J₃
            (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
            ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) q).hom ≫
          (HomologicalComplex.shortExact_of_degreewise_shortExact
            ((ShortComplex.mk fJ.hom gJ.hom wJ).map
              ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
                (ComplexShape.up ℕ)))
            (fun n => ((splitJ n).map
              (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).shortExact)).δ q (q + 1) rfl ≫
          (@InjectiveResolution.isoRightDerivedObj _ _ _ _ _ _ _ _ J₁
            (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
            ((constantSheafΓAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive) (q + 1)).inv := by
  classical
  have e₀ := exists_compatible_injective_resolutions X S hS
  let I₁ : InjectiveResolution S.X₁ := e₀.choose
  have e₁ : ∃ (I₂ : InjectiveResolution S.X₂)
      (I₃ : InjectiveResolution S.X₃)
      (f : I₁.Hom I₂ S.f)
      (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₀.choose_spec
  let I₂ : InjectiveResolution S.X₂ := e₁.choose
  have e₂ : ∃ (I₃ : InjectiveResolution S.X₃)
      (f : I₁.Hom I₂ S.f)
      (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₁.choose_spec
  let I₃ : InjectiveResolution S.X₃ := e₂.choose
  have e₃ : ∃ (f : I₁.Hom I₂ S.f)
      (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₂.choose_spec
  let f : I₁.Hom I₂ S.f := e₃.choose
  have e₄ : ∃ (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₃.choose_spec
  let g : I₂.Hom I₃ S.g := e₄.choose
  have e₅ : ∃ (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) :=
    e₄.choose_spec
  let w : f.hom ≫ g.hom = 0 := e₅.choose
  have split : ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (ComplexShape.up ℕ) n)).Splitting) := e₅.choose_spec
  exact ⟨I₁, I₂, I₃, f, g, w, fun n => Classical.choice (split n), rfl⟩

end HodgeAtoms
