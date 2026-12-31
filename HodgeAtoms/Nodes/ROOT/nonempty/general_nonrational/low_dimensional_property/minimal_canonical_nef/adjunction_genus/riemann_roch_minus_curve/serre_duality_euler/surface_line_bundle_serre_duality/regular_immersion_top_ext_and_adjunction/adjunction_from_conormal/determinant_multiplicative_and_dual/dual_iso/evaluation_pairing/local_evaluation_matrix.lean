module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_finite_locally_free.restriction_internal_hom_isomorphism
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.compatible_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.presheaf_determinant_pairing_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.determinant_dual_pairing_sheafification

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

universe u in
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.local_evaluation_matrix"]
theorem determinant_dual_evaluation_local_matrix
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (r : ℕ)
    (A B : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (ev : A ⊗ B ⟶ SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
    (eA : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf R) (ULift (Fin r)) ≅ A)
    (eB : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf R) (ULift (Fin r)) ≅ B)
    (hframe :
      ∀ (j k : Fin r),
        (SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf R) (ULift.up j) ⊗ₘ
          SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf R) (ULift.up k)) ≫
            (eA.hom ⊗ₘ eB.hom) ≫ ev =
          if j = k then
            (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom
          else 0) :
    ∀ (X : C) (j k : Fin r),
      let x : A.val.obj (.op X) :=
        (A.freeHomEquiv eA.hom (ULift.up j)).val (.op X)
      let y : B.val.obj (.op X) :=
        (B.freeHomEquiv eB.hom (ULift.up k)).val (.op X)
      ((TauCeti.SheafOfModules.forgetLaxMonoidal R).μ A B ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map ev).app' (.op X)
        (x ⊗ₜ y) =
        if j = k then (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) else 0 := by
  classical
  intro X j k
  dsimp only
  have hρ :
      Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom =
      (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom := by
    have h := (Functor.LaxMonoidal.right_unitality
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm
    have step1 :
        Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
            (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom =
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ◁
          Functor.LaxMonoidal.ε
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
          Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
            (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom := by
      have hw : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ◁
          Functor.LaxMonoidal.ε
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) = 𝟙 _ := by
        rw [TauCeti.SheafOfModules.forget_ε]
        exact CategoryTheory.MonoidalCategory.whiskerLeft_id _ _
      rw [hw]
      exact (Category.id_comp _).symm
    exact step1.trans h
  let φ : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R) ⟶ A :=
    SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf R) (ULift.up j) ≫ eA.hom
  let ψ : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R) ⟶ B :=
    SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf R) (ULift.up k) ≫ eB.hom
  let x : A.val.obj (.op X) := (A.freeHomEquiv eA.hom (ULift.up j)).val (.op X)
  let y : B.val.obj (.op X) := (B.freeHomEquiv eB.hom (ULift.up k)).val (.op X)
  have hnat : ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map φ ⊗ₘ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map ψ) ≫
        Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A B =
      Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map (φ ⊗ₘ ψ) :=
    Functor.LaxMonoidal.μ_natural
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) φ ψ
  have key : ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map φ ⊗ₘ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map ψ) ≫
        (Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A B ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map ev) =
      Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          ((φ ⊗ₘ ψ) ≫ ev) := by
    have h1 := (Category.assoc
      ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map φ ⊗ₘ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map ψ)
      (Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A B)
      ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map ev)).symm
    rw [hnat] at h1
    simp only [Category.assoc, ← Functor.map_comp] at h1
    exact h1
  have hφψ : (φ ⊗ₘ ψ) ≫ ev =
      if j = k then
        (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom
      else 0 := by
    have h := hframe j k
    simp only [φ, ψ, ← tensorHom_comp_tensorHom, Category.assoc]
    exact h
  have happ := congrArg
    (fun (f : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ⊗
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))) =>
      f.app' (.op X)
        ((1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
          (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)))) key
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl] at hφψ
    rw [hφψ, hρ] at happ
    have hρapp : (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom.app'
          (.op X)
          ((1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))) =
        (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) := by
      show (ρ_ (ModuleCat.of ↑(R.obj.obj (.op X)) ↑(R.obj.obj (.op X)))).hom
          ((1 : ↑(R.obj.obj (.op X))) ⊗ₜ (1 : ↑(R.obj.obj (.op X)))) =
        (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))
      exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply
        (M := ModuleCat.of ↑(R.obj.obj (.op X)) ↑(R.obj.obj (.op X)))
        (1 : ↑(R.obj.obj (.op X))) (1 : ↑(R.obj.obj (.op X)))).trans (one_smul _ _)
    change (Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A B ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map ev).app'
        (.op X) (x ⊗ₜ y) =
      (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom.app'
        (.op X)
        ((1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
          (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))) at happ
    simp only [hρapp] at happ
    rw [if_pos rfl]
    exact happ
  · rw [if_neg hjk] at hφψ
    rw [hφψ] at happ
    rw [if_neg hjk]
    exact happ

end HodgeAtoms
