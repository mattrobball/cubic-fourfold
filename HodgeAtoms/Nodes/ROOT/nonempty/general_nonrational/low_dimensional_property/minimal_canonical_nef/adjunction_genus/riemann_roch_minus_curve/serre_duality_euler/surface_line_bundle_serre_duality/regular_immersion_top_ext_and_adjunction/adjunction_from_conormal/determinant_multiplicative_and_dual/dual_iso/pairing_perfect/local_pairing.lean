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

set_option backward.isDefEq.respectTransparency false in
/-- If a pairing of sheaves of modules sends a pair of chosen local unit generators to the
unit section, its transpose is an isomorphism after restriction to that open. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.pairing_perfect.local_pairing"]
theorem determinant_dual_pairing_perfect_local
    (Y : Scheme.{u}) (L M : Y.Modules)
    (ev : L ⊗ M ⟶ SheafOfModules.unit Y.ringCatSheaf) (U : Y.Opens)
    (θL : SheafOfModules.unit (Y.ringCatSheaf.over U) ≅ L.over U)
    (θM : SheafOfModules.unit (Y.ringCatSheaf.over U) ≅ M.over U)
    (h :
      letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
      (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).inv ≫
          ((θM).hom ⊗ₘ (θL).hom) ≫
          (M.overTensorIso L U).inv ≫
          (SheafOfModules.overFunctor Y.ringCatSheaf U).map ((β_ M L).hom ≫ ev) ≫
          (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom =
        𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U))) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    IsIso ((SheafOfModules.overFunctor Y.ringCatSheaf U).map
      (((ihom.adjunction L).homEquiv M (SheafOfModules.unit Y.ringCatSheaf)) ev)) := by
  letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
  letI : MonoidalClosed (SheafOfModules (Y.ringCatSheaf.over U)) :=
    TauCeti.SheafOfModules.monoidalClosed (Y.sheaf.over U)
  letI : SymmetricCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
    TauCeti.SheafOfModules.symmetricCategory (Y.sheaf.over U)
  let iUnit : 𝟙_ (SheafOfModules (Y.ringCatSheaf.over U)) ≅
      SheafOfModules.unit (Y.ringCatSheaf.over U) :=
    Iso.refl (SheafOfModules.unit (Y.ringCatSheaf.over U))
  let eL := iUnit.trans θL
  let eM := iUnit.trans θM
  letI : ExactPairing (L.over U) (M.over U) :=
    CategoryTheory.exactPairingCongr eL.symm eM.symm
  letI : ExactPairing (M.over U) (L.over U) :=
    CategoryTheory.BraidedCategory.exactPairing_swap (L.over U) (M.over U)
  let evFlip := (M.overTensorIso L U).inv ≫
    (SheafOfModules.overFunctor Y.ringCatSheaf U).map ((β_ M L).hom ≫ ev) ≫
      (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom
  have hactual :
      (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).inv ≫
          (θM.hom ⊗ₘ θL.hom) ≫ evFlip =
        𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U)) := h
  have heL : eL.hom = θL.hom := by
    dsimp [eL]
    simp [iUnit]
    exact Category.id_comp _
  have heM : eM.hom = θM.hom := by
    dsimp [eM]
    simp [iUnit]
    exact Category.id_comp _
  have hactualE :
      (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).inv ≫
          (eM.hom ⊗ₘ eL.hom) ≫ evFlip =
        𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U)) := by
    rw [heM, heL]
    exact hactual
  let iCancel := (asIso (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).inv).trans
    (eM ⊗ᵢ eL)
  have hcancel : iCancel.hom =
      (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).inv ≫
        (eM.hom ⊗ₘ eL.hom) := by
    dsimp [iCancel]
  have hpair : iCancel.hom ≫ evFlip = 𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U)) := by
    rw [hcancel]
    exact hactualE
  have hevalFlip : evFlip = iCancel.inv := by
    apply (cancel_epi iCancel.hom).1
    calc
      iCancel.hom ≫ evFlip = 𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U)) := hpair
      _ = iCancel.hom ≫ iCancel.inv := by simp
  have hevalPair : ε_ (L.over U) (M.over U) = iCancel.inv := by
    change (M.over U) ◁ eL.symm.hom ≫
      eM.symm.hom ▷ (𝟙_ (SheafOfModules (Y.ringCatSheaf.over U))) ≫
        (ρ_ (𝟙_ (SheafOfModules (Y.ringCatSheaf.over U)))).hom = iCancel.inv
    simp [iCancel, MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← whisker_exchange_assoc]
    simp [Category.assoc]
  have hevalFlipPair : evFlip = ε_ (L.over U) (M.over U) :=
    hevalFlip.trans hevalPair.symm
  have hlocalTransposeIso : IsIso
      ((ihom.adjunction (L.over U)).homEquiv (M.over U)
        (SheafOfModules.unit (Y.ringCatSheaf.over U))
          (ε_ (M.over U) (L.over U))) := by
    change IsIso (MonoidalClosed.curry (ε_ (M.over U) (L.over U)))
    rw [← TauCeti.ihomUnitIso_inv]
    infer_instance
  haveI : IsIso evFlip := by
    rw [hevalFlip]
    infer_instance
  let R := Y.sheaf
  let T := SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf R) U
  let : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory R
  let : SymmetricCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.symmetricCategory R
  let : T.Monoidal := SheafOfModules.overFunctorMonoidal R U
  let : T.Braided := SheafOfModules.overFunctorBraided R U
  let N := SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)
  let Nu := SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over U)
  let u : T.obj N ≅ Nu := SheafOfModules.overUnitIso (R := R) U
  let D := (ihom L).obj N
  let hcmp := _root_.restriction_internal_hom_isomorphism Y U L N
  let cIso₀ : T.obj D ≅ (ihom (L.over U)).obj (T.obj N) :=
    @asIso (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) _ (T.obj D)
      ((ihom (L.over U)).obj (T.obj N))
      ((SheafOfModules.overIhomComparison R U L).app N) hcmp
  let cIso := cIso₀.trans (Functor.mapIso (ihom (L.over U)) u)
  let g := ((ihom.adjunction L).homEquiv M N) ev
  let localEv :=
    Functor.LaxMonoidal.μ T L M ≫ T.map ev ≫ u.hom
  have hcmpEvRaw :
      (L.over U) ◁ (SheafOfModules.overIhomComparison R U L).app N ≫
          (ihom.ev (L.over U)).app (T.obj N) =
        Functor.LaxMonoidal.μ T L D ≫ T.map ((ihom.ev L).app N) := by
    rw [SheafOfModules.overIhomComparison_def R U L]
    exact CategoryTheory.Functor.ihomComparison_ev T L N
  have hcmpEv :
      (L.over U) ◁ cIso.hom ≫ (ihom.ev (L.over U)).app Nu =
        Functor.LaxMonoidal.μ T L D ≫ T.map ((ihom.ev L).app N) ≫ u.hom := by
    change (L.over U) ◁
        ((SheafOfModules.overIhomComparison R U L).app N ≫
          (ihom (L.over U)).map u.hom) ≫
      (ihom.ev (L.over U)).app Nu =
        Functor.LaxMonoidal.μ T L D ≫ T.map ((ihom.ev L).app N) ≫ u.hom
    rw [MonoidalCategory.whiskerLeft_comp_assoc,
      ihom.ev_naturality (L.over U) u.hom]
    rw [← Category.assoc, hcmpEvRaw, Category.assoc]
  have hlocalEv : localEv = ε_ (M.over U) (L.over U) := by
    have hflipRestriction : (β_ (L.over U) (M.over U)).hom ≫ evFlip = localEv := by
      dsimp [evFlip, localEv, u]
      rw [SheafOfModules.overTensorIso_inv (R := R) U M L]
      rw [← Functor.LaxBraided.braided_assoc]
      simp [Functor.map_comp, Category.assoc, R]
      rfl
    calc
      localEv = (β_ (L.over U) (M.over U)).hom ≫ evFlip := hflipRestriction.symm
      _ = (β_ (L.over U) (M.over U)).hom ≫ ε_ (L.over U) (M.over U) := by
        rw [hevalFlipPair]
      _ = ε_ (M.over U) (L.over U) := by
        rfl
  have hunc :
      L ◁ g ≫ (ihom.ev L).app N = ev := by
    change MonoidalClosed.uncurry (MonoidalClosed.curry ev) = ev
    exact MonoidalClosed.uncurry_curry ev
  have htranspose :
      T.map g ≫ cIso.hom = MonoidalClosed.curry localEv := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc,
      hcmpEv, Functor.LaxMonoidal.μ_natural_right_assoc]
    rw [← T.map_comp_assoc (L ◁ g) ((ihom.ev L).app N) u.hom, hunc,
      MonoidalClosed.uncurry_curry]
  haveI : IsIso (T.map g ≫ cIso.hom) := by
    rw [htranspose, hlocalEv]
    exact hlocalTransposeIso
  haveI : IsIso cIso.hom := inferInstance
  exact IsIso.of_isIso_comp_right (T.map g) cIso.hom

end HodgeAtoms
