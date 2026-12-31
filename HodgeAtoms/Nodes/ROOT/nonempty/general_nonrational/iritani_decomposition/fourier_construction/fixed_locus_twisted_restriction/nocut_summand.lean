module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)

/-- The unitor cell on the fixed domain induces the identity on its
relative cotangent complex. -/
theorem bigJFixed_nocut_unitor {Q B : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    (f : St Q ⟶ St B) (F : RelativeDmCotangentPresentation f) :
    let t := (λ_ f) ≪≫ Iso.refl f ≪≫ (ρ_ f).symm
    (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ hB) ≫
      (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _) t F F).val = 𝟙 _ := by
  intro t
  let c := (λ_ f) ≪≫ (ρ_ f).symm
  have ht : t = c := by simp only [t,c,Iso.refl_trans]
  have h := (relativeDmCotangent_pasting hQ hQ hQ hB hB hB
    (𝟙 (St Q)) (𝟙 (St B)) (𝟙 (St Q)) (𝟙 (St B)) c c F F F).1
  rw [ht,h]
  exact (dmDerivedPullbackIdentityIso Q hQ).inv_hom_id_app _

/-- On the identity section, the projected comparison in the absolute
obstruction triangle is invertible at every nontrivial separated weight. -/
theorem bigJFixed_nocut_summand {Q B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S))
    (f : St Q ⟶ St B) (b : St B ⟶ St (schemeStack S))
    {F : RelativeDmCotangentPresentation f} {G : RelativeDmCotangentPresentation (f ≫ b)}
    (T : StackCotangentTransitivityForComposite f b hQ hB hS F G)
    (y : T.pullback ≅ T.pullback)
    (σ : SheafOfModules.unit (ringCatSheaf Ret[Q]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[Q]))
    (sep : ∀ A : D[Q], IsIso (𝟙 A - derivedUnitAction (Z := Q) σ A)) :
    let t := (λ_ f) ≪≫ Iso.refl f ≪≫ (ρ_ f).symm
    let v := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ hB) ≫
      (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _) t F F).val
    v ≫ T.transitivity = T.transitivity ≫ y.hom⟦(1 : ℤ)⟧' →
    y.hom⟦(1 : ℤ)⟧' ≫ T.middle = T.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' →
    let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := Q) σ (T.pullback⟦(1 : ℤ)⟧)
    ∀ {W X Y : D[Q]} (P : Retract W (T.pullback⟦(1 : ℤ)⟧)),
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P →
    ∀ {a : X ⟶ Y} {q : Y ⟶ W} {δ : W ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk a q δ ∈ distTriang D[Q] → IsIso a := by
  intro t v hb hc x W X Y P hP a q δ proj
  let z := relativeDmCotangentChangeBaseMap b _ T.chartComparison hQ hB hS
  have lower : Triangle.mk z T.transitivity T.middle ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    have ht := T.distinguished
    rw [T.boundary_eq] at ht
    exact ht
  have hv : v = 𝟙 _ := bigJFixed_nocut_unitor hQ hB f F
  rw [hv,Category.id_comp] at hb
  refine bigJFixed_nocut_weight lower _ hb.symm (hc.trans ?_)
    (derivedUnitAction (Z := Q) σ) (fun l => derivedUnitAction_naturality l)
    (derivedUnitAction_shift σ _ 1) sep P hP proj
  rw [(shiftFunctor D[Q] (1 : ℤ)).map_id,Category.comp_id]

end HodgeAtoms.Stack
