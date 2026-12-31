module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_global

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck


namespace HodgeAtoms.Stack

universe u

/-- Abstract constructor for a compatible family of big-site sections of
`(i^* (M ⊗ L^∨)).carrier` from a transition-compatible family of morphisms
`b z : (L.pullback z).obj ⟶ (M.pullback z).obj`, together with its value formula. -/
theorem pullback_section_family {P_X Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom Z P_X)
    (M L : StackFiniteLocallyFreeModule P_X)
    (b : ∀ z : P_X.toSchPseudofunctor.CoGrothendieck, (L.pullback z).obj ⟶ (M.pullback z).obj)
    (hb : ∀ {z' z : P_X.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z),
      (stackFiniteLocallyFree_trans L f).hom.hom ≫ b z' =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback z)) ≫
          (Scheme.Modules.pullback f.base).map (b z) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback z)).symm ≫
          (stackFiniteLocallyFree_trans M f).hom.hom) :
    ∃ σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
        (stackFiniteLocallyFree_pullback i
          (stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L))).carrier.val.obj
            (op x),
      (∀ {x' x : Z.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
        (stackFiniteLocallyFree_pullback i
          (stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L))).carrier.val.map
            f.op (σ x) = σ x') ∧
      ∀ x, σ x = ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullbackIso
          ((Pseudofunctor.CoGrothendieck.map i).obj x)).inv.app
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map i).obj x))))
          ((((Scheme.Modules.pullbackId
              ((Pseudofunctor.CoGrothendieck.map i).obj x).base).inv.app
            ((stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)).pullback
              ((Pseudofunctor.CoGrothendieck.map i).obj x)).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b _))))) := by
  let F := stackFiniteLocallyFree_tensor M (stackFiniteLocallyFree_dual L)
  let iMap := Pseudofunctor.CoGrothendieck.map i
  refine ⟨fun x =>
    (F.pullbackIso (iMap.obj x)).inv.app (op (Over.mk (𝟙 (iMap.obj x))))
      (((Scheme.Modules.pullbackId (iMap.obj x).base).inv.app (F.pullback (iMap.obj x)).obj).val.app
        (op ⊤) (Scheme.Modules.unitHomEquivTop _ (sectionOfFLFHom (b (iMap.obj x))))),
    fun f => sectionOfFLFHom_trans_compat M L b hb (iMap.map f), fun x => rfl⟩

/-- A family `σ` of big-site sections of `F` is compatible when restricting `σ x` along
every morphism `f : x' ⟶ x` gives `σ x'`. Named over free `F` and `σ` so that applying
a lemma concluding this predicate to a concrete module compares only the arguments. -/
def IsPullbackSectionFamily {Z : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Z)
    (σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck, F.carrier.val.obj (op x)) : Prop :=
  ∀ {x' x : Z.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
    F.carrier.val.map f.op (σ x) = σ x'

/-- `IsPullbackSectionFamily F σ` unfolds to the compatibility equation for `σ`. -/
theorem isPullbackSectionFamily_iff {Z : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule Z)
    (σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck, F.carrier.val.obj (op x)) :
    IsPullbackSectionFamily F σ ↔
      ∀ {x' x : Z.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
        F.carrier.val.map f.op (σ x) = σ x' :=
  Iff.rfl

/-- The module `q^*E ⊗ 𝒪(1)` on the projective completion, as a named definition for
elaboration economy. -/
abbrev projectiveCompletionTensorDual {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r) :
    StackFiniteLocallyFreeModule (projectiveCompletionProjPair X hX E hE).1.X :=
  stackFiniteLocallyFree_tensor
    (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E)
    (stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line)

/-- Specialization of `pullback_section_family` to the coordinate `b_y` on the projective
completion `P_X(E ⊕ 𝒪_X)`. -/
theorem pullback_section_family_projectiveCompletion {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    {Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom Z (projectiveCompletionProjPair X hX E hE).1.X) :
    ∃ σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
        (stackFiniteLocallyFree_pullback i
          (projectiveCompletionTensorDual X hX E hE)).carrier.val.obj (op x),
      IsPullbackSectionFamily
          (stackFiniteLocallyFree_pullback i
            (projectiveCompletionTensorDual X hX E hE)) σ ∧
      ∀ x, σ x = ((projectiveCompletionTensorDual X hX E hE).pullbackIso
          ((Pseudofunctor.CoGrothendieck.map i).obj x)).inv.app
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map i).obj x))))
          ((((Scheme.Modules.pullbackId
              ((Pseudofunctor.CoGrothendieck.map i).obj x).base).inv.app
            ((projectiveCompletionTensorDual X hX E hE).pullback
              ((Pseudofunctor.CoGrothendieck.map i).obj x)).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _
              (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE _))))) := by
  have hbc : ∀ {y' y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck}
        (f : y' ⟶ y),
      (stackFiniteLocallyFree_trans (projectiveCompletionTaut X hX E hE).line f).hom.hom ≫
          projectiveCompletionCoordBAtPoint X hX E hE y' =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((projectiveCompletionTaut X hX E hE).line.pullback y)) ≫
          (Scheme.Modules.pullback f.base).map
            (projectiveCompletionCoordBAtPoint X hX E hE y) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_pullback
              (projectiveCompletionProjPair X hX E hE).2.left E).pullback y)).symm ≫
          (stackFiniteLocallyFree_trans
            (stackFiniteLocallyFree_pullback
              (projectiveCompletionProjPair X hX E hE).2.left E) f).hom.hom :=
    fun f => projectiveCompletion_coordBAtPoint_baseChange_eq X hX E hE f
  obtain ⟨σ, hσ, hσ_eq⟩ := pullback_section_family i _ _
    (projectiveCompletionCoordBAtPoint X hX E hE)
    (by intro z' z f; convert hbc f using 2 <;> rfl)
  exact ⟨σ, hσ, hσ_eq⟩

end HodgeAtoms.Stack
