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

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- Given an invertible internal-Hom restriction comparison, the frame dual transported from
finite-free duality evaluates against the original frame by the Kronecker delta. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.dual_frame_evaluation.dual_frame_evaluation_under_comparison"]
theorem dual_frame_evaluation_under_comparison
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) (U : Y.Opens)
    (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ F.over U) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    IsIso ((SheafOfModules.overIhomComparison Y.sheaf U F).app
      (SheafOfModules.unit Y.ringCatSheaf)) →
    ∃ eDual : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
        Fdual.over U,
      ∀ (j k : Fin r),
        letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
          TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
        (SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j) ⊗ₘ
          SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up k)) ≫
          (eDual.hom ⊗ₘ e.hom) ≫ (Fdual.overTensorIso F U).inv ≫
          (SheafOfModules.overFunctor Y.ringCatSheaf U).map
            ((β_ Fdual F).hom ≫
              ((ihom.adjunction F).homEquiv Fdual
                (SheafOfModules.unit Y.ringCatSheaf)).symm (𝟙 Fdual)) ≫
          (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom =
        if j = k then
          (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).hom
        else 0 := by
  let R : Sheaf (Opens.grothendieckTopology Y) CommRingCat := Y.sheaf
  let Rcat := TauCeti.SheafOfModules.ringCatSheaf R
  let Ru := TauCeti.SheafOfModules.ringCatSheaf (R.over U)
  let : MonoidalCategory (SheafOfModules Rcat) :=
    TauCeti.SheafOfModules.monoidalCategory R
  let : MonoidalClosed (SheafOfModules Rcat) :=
    TauCeti.SheafOfModules.monoidalClosed R
  let : SymmetricCategory (SheafOfModules Rcat) :=
    TauCeti.SheafOfModules.symmetricCategory R
  let : MonoidalCategory (SheafOfModules Ru) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  let : MonoidalClosed (SheafOfModules Ru) :=
    TauCeti.SheafOfModules.monoidalClosed (R.over U)
  let : SymmetricCategory (SheafOfModules Ru) :=
    TauCeti.SheafOfModules.symmetricCategory (R.over U)
  intro Fdual hcmp
  change SheafOfModules Rcat at F
  let T : SheafOfModules Rcat ⥤ SheafOfModules Ru :=
    SheafOfModules.overFunctor Rcat U
  let : T.Monoidal := SheafOfModules.overFunctorMonoidal R U
  let : T.Braided := SheafOfModules.overFunctorBraided R U
  let N := SheafOfModules.unit Rcat
  let D := (ihom F).obj N
  let Nu := SheafOfModules.unit Ru
  let G := SheafOfModules.free (R := Ru) (ULift.{u} (Fin r))
  change G ≅ T.obj F at e
  change IsIso ((SheafOfModules.overIhomComparison R U F).app N) at hcmp
  let u : T.obj N ≅ Nu := SheafOfModules.overUnitIso (R := R) U
  let eFreeDual : G ≅ (ihom G).obj Nu :=
    (TauCeti.SheafOfModules.dualFreeIso (R := R.over U) (ULift.{u} (Fin r))).symm
  let pIso : (ihom G).obj Nu ≅ (ihom (T.obj F)).obj Nu := by
    refine ⟨(MonoidalClosed.pre e.inv).app Nu,
      (MonoidalClosed.pre e.hom).app Nu, ?_, ?_⟩
    · have h := congrArg (fun t => t.app Nu) (MonoidalClosed.pre_map e.hom e.inv)
      simpa using h.symm
    · have h := congrArg (fun t => t.app Nu) (MonoidalClosed.pre_map e.inv e.hom)
      simpa using h.symm
  let cIso : T.obj D ≅ (ihom (T.obj F)).obj (T.obj N) :=
    @asIso (SheafOfModules Ru) _ (T.obj D) ((ihom (T.obj F)).obj (T.obj N))
      ((SheafOfModules.overIhomComparison R U F).app N) hcmp
  let eDual := eFreeDual.trans
    (pIso.trans ((Functor.mapIso (ihom (T.obj F)) u.symm).trans cIso.symm))
  let m : T.obj D ⊗ T.obj F ⟶ T.obj (D ⊗ F) :=
    (D.overTensorIso F U).inv
  have hm : m = Functor.LaxMonoidal.μ T D F :=
    SheafOfModules.overTensorIso_inv (R := R) U D F
  have hcmpEv :
      (T.obj F) ◁ cIso.hom ≫ (ihom.ev (T.obj F)).app (T.obj N) =
      Functor.LaxMonoidal.μ T F D ≫ T.map ((ihom.ev F).app N) := by
    exact SheafOfModules.overIhomComparison_ev R U F N
  have hunc : ((ihom.adjunction F).homEquiv D N).symm (𝟙 D) =
      (ihom.ev F).app N :=
    (MonoidalClosed.homEquiv_symm_apply_eq (𝟙 D)).trans
      (MonoidalClosed.uncurry_id_eq_ev F N)
  have htransport :
      Functor.LaxMonoidal.μ T D F ≫
        T.map ((β_ D F).hom ≫ ((ihom.adjunction F).homEquiv D N).symm
          (𝟙 D)) ≫ u.hom =
      (β_ (T.obj D) (T.obj F)).hom ≫
        (T.obj F) ◁ cIso.hom ≫ (ihom.ev (T.obj F)).app (T.obj N) ≫ u.hom := by
    simp only [hunc, Functor.map_comp, Category.assoc]
    rw [Functor.LaxBraided.braided_assoc]
    rw [← reassoc_of% hcmpEv]
  have hd : eDual.hom ≫ cIso.hom =
      eFreeDual.hom ≫ pIso.hom ≫ (ihom (T.obj F)).map u.inv := by
    dsimp only [eDual, Iso.trans, Iso.symm, Functor.mapIso]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have heval :
      (e.hom ⊗ₘ eDual.hom) ≫ (T.obj F) ◁ cIso.hom ≫
        (ihom.ev (T.obj F)).app (T.obj N) ≫ u.hom =
      (𝟙 G ⊗ₘ eFreeDual.hom) ≫ (ihom.ev G).app Nu := by
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← whiskerLeft_comp_assoc, hd, whiskerLeft_comp, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [ihom.ev_naturality_assoc]
    simp only [Iso.inv_hom_id, Category.comp_id]
    change e.hom ▷ G ≫ (T.obj F) ◁ eFreeDual.hom ≫
      (T.obj F) ◁ (MonoidalClosed.pre e.inv).app Nu ≫ (ihom.ev (T.obj F)).app Nu = _
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev, ← whisker_exchange_assoc]
    simp only [hom_inv_whiskerRight_assoc, id_whiskerRight,
      Category.id_comp]
  change ∃ eDual : G ≅ T.obj D, ∀ (j k : Fin r),
    (SheafOfModules.ιFree (R := Ru) (ULift.up j) ⊗ₘ
      SheafOfModules.ιFree (R := Ru) (ULift.up k)) ≫
      (eDual.hom ⊗ₘ e.hom) ≫ m ≫
      T.map ((β_ D F).hom ≫ ((ihom.adjunction F).homEquiv D N).symm
        (𝟙 D)) ≫ u.hom = if j = k then (ρ_ Nu).hom else 0
  refine ⟨eDual, ?_⟩
  intro j k
  rw [hm, htransport, BraidedCategory.braiding_naturality_assoc eDual.hom e.hom,
    BraidedCategory.braiding_naturality_assoc]
  rw [heval]
  have hdualFree (i : Fin r) :
      SheafOfModules.ιFree (R := Ru) (ULift.up i) ≫ eFreeDual.hom =
        TauCeti.SheafOfModules.dualFreeι (R := R.over U) (ULift.up i) := by
    apply (cancel_mono (TauCeti.SheafOfModules.dualFreeIso
      (R := R.over U) (ULift.{u} (Fin r))).hom).1
    simp only [eFreeDual, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, TauCeti.SheafOfModules.dualFreeι_comp_dualFreeIso_hom]
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, hdualFree]
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    have hb :
        (SheafOfModules.ιFree (R := Ru) (ULift.up j) ⊗ₘ
          TauCeti.SheafOfModules.dualFreeι (R := R.over U) (ULift.up j)) ≫
          (ihom.ev G).app Nu = (ρ_ Nu).hom := by
      exact TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev
        (R := R.over U) (ULift.up j)
    rw [hb]
    exact (braiding_rightUnitor _).trans unitors_equal
  · rw [ite_eq_right h]
    have hne : (ULift.up k : ULift.{u} (Fin r)) ≠ ULift.up j :=
      fun heq => h (congrArg ULift.down heq).symm
    have hb :
        (SheafOfModules.ιFree (R := Ru) (ULift.up k) ⊗ₘ
          TauCeti.SheafOfModules.dualFreeι (R := R.over U) (ULift.up j)) ≫
          (ihom.ev G).app Nu = 0 := by
      exact TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev_of_ne
        (R := R.over U) hne
    rw [hb]
    simp only [Limits.comp_zero]

end HodgeAtoms
