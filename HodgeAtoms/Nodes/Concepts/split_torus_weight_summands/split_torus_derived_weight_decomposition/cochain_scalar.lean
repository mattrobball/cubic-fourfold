module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_projector_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.conjugation
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- For an invertible cochain comparison, the scalar action comparison
is automatic. Thus one compatible endomorphism square suffices. -/
theorem cochain_scalar_coefficients {X P : StackInGroupoids.{u}}
    {I : Type (u + 1)} [DecidableEq I] (χ : I)
    {L : DifferentialStackModules X ⥤ DifferentialStackModules P}
    {U : DifferentialStackModules P ⥤ DifferentialStackModules X}
    [L.PreservesZeroMorphisms] [U.PreservesZeroMorphisms] (a : L ⊣ U)
    {D : DerivedCategory.{u + 1} (DifferentialStackModules X) ⥤
      DerivedCategory.{u + 1} (DifferentialStackModules P)}
    {R : DerivedCategory.{u + 1} (DifferentialStackModules P) ⥤
      DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (adj : D ⊣ R)
    (c : DerivedCategory.Q ⋙ D ⟶ L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (C : CochainComplex (DifferentialStackModules X) ℤ) [IsIso (c.app C)]
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (iso : DerivedCategory.Q.obj C ≅ K)
    (σ : I → (𝟙_ (DifferentialStackModules P) ⟶ 𝟙_ (DifferentialStackModules P)))
    (π : ∀ n, U.obj (L.obj (C.X n)) ⟶ C.X n) (q : R.obj (D.obj K) ⟶ K)
    (e : C ⟶ C) :
    let M := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    let s (i : I) (n : ℤ) := (λ_ (M.X n)).inv ≫ (σ i ▷ M.X n) ≫ (λ_ (M.X n)).hom
    let j (i : I) (n : ℤ) := a.homEquiv (C.X n) (L.obj (C.X n)) (s i n)
    ∀ (α : M ⟶ M) (β : D.obj K ⟶ D.obj K),
      (∀ n, IsColimit (Cofan.mk _ (fun i => j i n))) →
      (∀ i n, j i n ≫ π n = if i = χ then 𝟙 _ else 0) →
      (∀ n, e.f n = a.homEquiv (C.X n) (L.obj (C.X n)) (α.f n) ≫ π n) →
      (∀ i, adj.homEquiv K (D.obj K) (derivedUnitAction (Z := P) (σ i) (D.obj K)) ≫ q =
        if i = χ then 𝟙 _ else 0) →
      D.map iso.hom ≫ β ≫ D.map iso.inv ≫ c.app C = c.app C ≫ DerivedCategory.Q.map α →
      DerivedCategory.Q.map e ≫ iso.hom = iso.hom ≫ adj.homEquiv K (D.obj K) β ≫ q := by
  intro M scal j α β hj hp he hq hsquare
  let F := DerivedCategory.Q (C := DifferentialStackModules X)
  let G := DerivedCategory.Q (C := DifferentialStackModules P)
  have : PreservesColimitsOfShape (Discrete I) F :=
    Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (DifferentialStackModules X) I
  let s (i : I) : M ⟶ M :=
    { f := fun n => (λ_ (M.X n)).inv ≫ (σ i ▷ M.X n) ≫ (λ_ (M.X n)).hom
      comm' := fun j k _ => unit_action_naturality (σ i) (M.d j k) }
  let z (i : I) := derivedUnitAction (Z := P) (σ i) (D.obj K)
  let b : G.obj M ⟶ D.obj K := inv (c.app C) ≫ D.map iso.hom
  have hβ : D.map iso.hom ≫ β = c.app C ≫ G.map α ≫ b :=
    comparison_conjugation (D.mapIso iso) (c.app C) β (G.map α) hsquare
  have hz (i : I) : D.map iso.hom ≫ z i = c.app C ≫ G.map (s i) ≫ b := by
    have h : derivedUnitAction (Z := P) (σ i) (G.obj M) = G.map (s i) :=
      derivedUnitAction_Q_obj (Z := P) (σ i) M (s i) (fun _ => rfl)
    have hb : c.app C ≫ b = D.map iso.hom := IsIso.hom_inv_id_assoc _ _
    rw [← h, derivedUnitAction_naturality (Z := P) (σ := σ i) b, ← Category.assoc, hb]
  exact cochainProjector_comparison χ a F G adj c C iso α s hj π hp e he b β z hβ hz q hq

end HodgeAtoms
