module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent


@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- Sections of a cartesian family of schemes descend along fppf covers on a stack's test site. -/
@[blueprint "cartesian_scheme_sections_descent"]
theorem cartesianSchemeSections_isSheaf
    {X : StackInGroupoids.{u}} (P : X.toSchPseudofunctor.CoGrothendieck ⥤ Scheme.{u})
    (π : P ⟶ Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (hπ : ∀ {a b : X.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b),
      IsPullback (P.map f) (π.app a) (π.app b) f.base) :
    Presieve.IsSheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).inducedTopology
      Scheme.fppfTopology) (cartesianSchemeSections π (fun ⦃_ _⦄ f => hπ f)) := by
  have hrep : ∀ Y : Scheme.{u}, Presieve.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).inducedTopology
        Scheme.fppfTopology)
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).op ⋙ yoneda.obj Y) := by
    intro Y
    have h : Presieve.IsSheaf
        ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).inducedTopology
          Scheme.fppfTopology)
        (((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).op ⋙ yoneda.obj Y) ⋙
          uliftFunctor.{u + 1, u}) :=
      Functor.op_comp_isSheaf_of_types (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
        ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).inducedTopology
          Scheme.fppfTopology) Scheme.fppfTopology
        ((GrothendieckTopology.uliftYoneda.{u + 1} Scheme.fppfTopology).obj Y)
    exact (Presieve.isSheaf_comp_uliftFunctor_iff _).mp h
  have hres : ∀ {b c : X.toSchPseudofunctor.CoGrothendieck} (k : c ⟶ b)
      (s : (cartesianSchemeSections π (fun ⦃_ _⦄ f => hπ f)).obj (op b)),
      ((cartesianSchemeSections π (fun ⦃_ _⦄ f => hπ f)).map k.op s).1 ≫ P.map k =
        k.base ≫ s.1 := by
    intro b c k s
    exact (hπ k).lift_fst _ _ _
  have hstep : ∀ {a b c : X.toSchPseudofunctor.CoGrothendieck} (k : c ⟶ b) (f : b ⟶ a)
      (s : (cartesianSchemeSections π (fun ⦃_ _⦄ f => hπ f)).obj (op b)),
      k.base ≫ s.1 ≫ P.map f =
        ((cartesianSchemeSections π (fun ⦃_ _⦄ f => hπ f)).map k.op s).1 ≫ P.map (k ≫ f) := by
    intro a b c k f s
    rw [P.map_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.map f) (hres k s).symm).trans (Category.assoc _ _ _))
  intro a S hS x hx
  have hP := hrep (P.obj a) S hS
  have hB := hrep ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj a) S hS
  let z : Presieve.FamilyOfElements
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).op ⋙ yoneda.obj (P.obj a))
      (S : Presieve a) := fun b f hf => (x f hf).1 ≫ P.map f
  have hz : z.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ comm
    have e := hx g₁ g₂ h₁ h₂ comm
    change g₁.base ≫ (x f₁ h₁).1 ≫ P.map f₁ = g₂.base ≫ (x f₂ h₂).1 ≫ P.map f₂
    refine (hstep g₁ f₁ _).trans (Eq.trans ?_ (hstep g₂ f₂ _).symm)
    exact (congrArg (fun u => u.1 ≫ P.map (g₁ ≫ f₁)) e).trans
      (congrArg (fun v => _ ≫ P.map v) comm)
  obtain ⟨t, ht, -⟩ := hP z hz
  have ht' : ∀ {b : X.toSchPseudofunctor.CoGrothendieck} (f : b ⟶ a) (hf : S f),
      f.base ≫ t = (x f hf).1 ≫ P.map f := fun f hf => ht f hf
  have hsec : t ≫ π.app a = 𝟙 _ := by
    refine hB.isSeparatedFor.ext (fun b f hf => ?_)
    change f.base ≫ t ≫ π.app a = f.base ≫ 𝟙 _
    have hn : P.map f ≫ π.app a = π.app b ≫ f.base := π.naturality f
    have hs : (x f hf).1 ≫ π.app b = 𝟙 _ := (x f hf).2
    have h₁ : (x f hf).1 ≫ P.map f ≫ π.app a = f.base :=
      (congrArg ((x f hf).1 ≫ ·) hn).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f.base) hs).trans (Category.id_comp _)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π.app a) (ht' f hf)).trans
      ((Category.assoc _ _ _).trans (h₁.trans (Category.comp_id _).symm)))
  refine ⟨⟨t, hsec⟩, ?_, ?_⟩
  · intro b f hf
    apply Subtype.ext
    apply (hπ f).hom_ext
    · exact (hres f ⟨t, hsec⟩).trans (ht' f hf)
    · exact ((cartesianSchemeSections π (fun ⦃_ _⦄ f => hπ f)).map f.op ⟨t, hsec⟩).2.trans
        (x f hf).2.symm
  · intro t' ht''
    apply Subtype.ext
    refine hP.isSeparatedFor.ext (fun b f hf => ?_)
    change f.base ≫ t'.1 = f.base ≫ t
    exact (hres f t').symm.trans
      ((congrArg (fun u => u.1 ≫ P.map f) (ht'' f hf)).trans (ht' f hf).symm)

end HodgeAtoms.Stack
