module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.paired_lines_first_chern_neg
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.restrict_generator_frame_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing.nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.dual_pullback.evaluation.geometric_section.dual_iso_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.pullback_sections_le_delta_tmul
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.comb

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open TopologicalSpace.Opens
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Evaluation pairing of sections of an inverted sheaf with sections of its dual. -/
private noncomputable def evSecPi {W : Scheme} (M : W.Modules) (U : W.Opens)
    (sD : Γ((ihom M).obj (𝟙_ W.Modules), U)) (sL : Γ(M, U)) : Γ(W, U) :=
  ((ihom.ev M).app (𝟙_ W.Modules)).val.app (Opposite.op U)
    ((CategoryTheory.Functor.LaxMonoidal.μ
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
        ((ihom M).obj (𝟙_ W.Modules))).app (Opposite.op U)
      (sL ⊗ₜ[Γ(W, U)] sD))

/-- Evaluation pairing of sections of an invertible sheaf `L` with sections of `L.dual`. -/
private noncomputable def pairSecYPi {W : Scheme} (L : InvertibleSheaf W) (U : W.Opens)
    (sD : Γ(L.dual.obj, U)) (sL : Γ(L.obj, U)) : Γ(W, U) :=
  evSecPi L.obj U
    ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (Opposite.op U) sD) sL

/-- The evaluation pairing is linear in the dual section. -/
private theorem evSecPi_smul_left {W : Scheme} (M : W.Modules) (U : W.Opens) (a : Γ(W, U))
    (sD : Γ((ihom M).obj (𝟙_ W.Modules), U)) (sL : Γ(M, U)) :
    evSecPi M U (a • sD) sL = a • evSecPi M U sD sL := by
  show ((ihom.ev M).app (𝟙_ W.Modules)).val.app (Opposite.op U)
      ((CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
          ((ihom M).obj (𝟙_ W.Modules))).app (Opposite.op U)
        (sL ⊗ₜ[Γ(W, U)] (a • sD))) =
    a • ((ihom.ev M).app (𝟙_ W.Modules)).val.app (Opposite.op U)
      ((CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
          ((ihom M).obj (𝟙_ W.Modules))).app (Opposite.op U)
        (sL ⊗ₜ[Γ(W, U)] sD))
  have ht : sL ⊗ₜ[Γ(W, U)] (a • sD) = a • (sL ⊗ₜ[Γ(W, U)] sD) :=
    TensorProduct.tmul_smul a sL sD
  erw [ht, map_smul, map_smul] <;> rfl

/-- The evaluation pairing is linear in the section of `M`. -/
private theorem evSecPi_smul_right {W : Scheme} (M : W.Modules) (U : W.Opens) (a : Γ(W, U))
    (sD : Γ((ihom M).obj (𝟙_ W.Modules), U)) (sL : Γ(M, U)) :
    evSecPi M U sD (a • sL) = a • evSecPi M U sD sL := by
  show ((ihom.ev M).app (𝟙_ W.Modules)).val.app (Opposite.op U)
      ((CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
          ((ihom M).obj (𝟙_ W.Modules))).app (Opposite.op U)
        ((a • sL) ⊗ₜ[Γ(W, U)] sD)) =
    a • ((ihom.ev M).app (𝟙_ W.Modules)).val.app (Opposite.op U)
      ((CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
          ((ihom M).obj (𝟙_ W.Modules))).app (Opposite.op U)
        (sL ⊗ₜ[Γ(W, U)] sD))
  have ht : (a • sL) ⊗ₜ[Γ(W, U)] sD = a • (sL ⊗ₜ[Γ(W, U)] sD) :=
    (TensorProduct.smul_tmul a sL sD).trans (TensorProduct.tmul_smul a sL sD)
  erw [ht, map_smul, map_smul] <;> rfl

/-- The evaluation pairing commutes with restriction of sections. -/
private theorem evSecPi_map {W : Scheme} (M : W.Modules) {U V : W.Opens} (h : V ≤ U)
    (sD : Γ((ihom M).obj (𝟙_ W.Modules), U)) (sL : Γ(M, U)) :
    W.presheaf.map (homOfLE h).op (evSecPi M U sD sL) =
      evSecPi M V ((((ihom M).obj (𝟙_ W.Modules)).presheaf.map (homOfLE h).op sD))
        (M.presheaf.map (homOfLE h).op sL) := by
  show (𝟙_ W.Modules).presheaf.map (homOfLE h).op
      (((ihom.ev M).app (𝟙_ W.Modules)).val.app (Opposite.op U)
        ((CategoryTheory.Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
            ((ihom M).obj (𝟙_ W.Modules))).app (Opposite.op U)
          (sL ⊗ₜ[Γ(W, U)] sD))) =
    ((ihom.ev M).app (𝟙_ W.Modules)).val.app (Opposite.op V)
      ((CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
          ((ihom M).obj (𝟙_ W.Modules))).app (Opposite.op V)
        ((M.presheaf.map (homOfLE h).op sL) ⊗ₜ[Γ(W, V)]
          (((ihom M).obj (𝟙_ W.Modules)).presheaf.map (homOfLE h).op sD)))
  erw [← PresheafOfModules.naturality_apply ((ihom.ev M).app (𝟙_ W.Modules)).val]
  congr 1
  erw [← PresheafOfModules.naturality_apply
    (CategoryTheory.Functor.LaxMonoidal.μ
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf W.sheaf)) M
        ((ihom M).obj (𝟙_ W.Modules)))]
  congr 1

/-- The invertible-sheaf evaluation pairing is linear in the dual section. -/
private theorem pairSecYPi_smul_left {W : Scheme} (L : InvertibleSheaf W) (U : W.Opens)
    (a : Γ(W, U)) (sD : Γ(L.dual.obj, U)) (sL : Γ(L.obj, U)) :
    pairSecYPi L U (a • sD) sL = a • pairSecYPi L U sD sL := by
  show evSecPi L.obj U
      ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (Opposite.op U) (a • sD)) sL =
    a • evSecPi L.obj U
      ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (Opposite.op U) sD) sL
  erw [map_smul]
  exact evSecPi_smul_left L.obj U a _ sL

/-- The invertible-sheaf evaluation pairing is linear in the section of `L`. -/
private theorem pairSecYPi_smul_right {W : Scheme} (L : InvertibleSheaf W) (U : W.Opens)
    (a : Γ(W, U)) (sD : Γ(L.dual.obj, U)) (sL : Γ(L.obj, U)) :
    pairSecYPi L U sD (a • sL) = a • pairSecYPi L U sD sL := by
  exact evSecPi_smul_right L.obj U a _ sL

/-- The invertible-sheaf evaluation pairing commutes with restriction. -/
private theorem pairSecYPi_map {W : Scheme} (L : InvertibleSheaf W) {U V : W.Opens} (h : V ≤ U)
    (sD : Γ(L.dual.obj, U)) (sL : Γ(L.obj, U)) :
    W.presheaf.map (homOfLE h).op (pairSecYPi L U sD sL) =
      pairSecYPi L V (L.dual.obj.presheaf.map (homOfLE h).op sD)
        (L.obj.presheaf.map (homOfLE h).op sL) := by
  calc W.presheaf.map (homOfLE h).op (pairSecYPi L U sD sL)
      = evSecPi L.obj V (((ihom L.obj).obj (𝟙_ W.Modules)).presheaf.map (homOfLE h).op
          ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (Opposite.op U) sD))
          (L.obj.presheaf.map (homOfLE h).op sL) :=
        evSecPi_map L.obj h _ sL
    _ = pairSecYPi L V (L.dual.obj.presheaf.map (homOfLE h).op sD)
          (L.obj.presheaf.map (homOfLE h).op sL) := by
        show evSecPi L.obj V (((ihom L.obj).obj (𝟙_ W.Modules)).presheaf.map (homOfLE h).op
            ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (Opposite.op U) sD)) _ =
          evSecPi L.obj V ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (Opposite.op V)
            (L.dual.obj.presheaf.map (homOfLE h).op sD)) _
        congr 1
        exact (PresheafOfModules.naturality_apply
          (eqToHom (InvertibleSheaf.dual_obj L)).val (homOfLE h).op sD).symm

/-- The transition unit is the canonical coordinate of the `a`-th frame generator
in the `b`-th frame over the overlap. -/
private theorem topologicalLineBundleOnPointsTransitionUnit_coe
    {K : Type} [NontriviallyNormedField K] (Yov : Over (Spec ↧K)) (M : Yov.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M) (a b : t.I) :
    (topologicalLineBundleOnPointsTransitionUnit Yov M t a b : Γ(Yov.left, t.X a ⊓ t.X b)) =
      Scheme.Modules.trivializationCoordinate M (t.iso b) (infLERight (t.X a) (t.X b))
        (M.presheaf.map (infLELeft (t.X a) (t.X b)).op
          (Scheme.Modules.trivializationGenerator M (t.iso a))) := by
  have h := congrArg (Scheme.Modules.trivializationCoordinate M (t.iso b)
    (infLERight (t.X a) (t.X b))) (topologicalLineBundleOnPointsTransitionUnit_spec Yov M t a b)
  rw [LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
    smul_eq_mul, mul_one] at h
  exact h.symm

/-- An isomorphism of sheaves of modules sends a restricted frame generator
to a unit multiple of the restricted frame generator of the target. -/
private theorem isUnit_smul_map_trivializationGenerator {W : Scheme} {M N : W.Modules}
    (φ : M ≅ N) (tM : TauCeti.SheafOfModules.LocalTrivializations M)
    (tN : TauCeti.SheafOfModules.LocalTrivializations N) (iM : tM.I) (iN : tN.I)
    {U : W.Opens} (hU : U ≤ tM.X iM) (hUN : U ≤ tN.X iN) :
    ∃ r : Γ(W, U), IsUnit r ∧
      Scheme.Modules.Hom.app φ.hom U
          (M.presheaf.map (homOfLE hU).op
            (Scheme.Modules.trivializationGenerator M (tM.iso iM))) =
        r • (N.presheaf.map (homOfLE hUN).op
          (Scheme.Modules.trivializationGenerator N (tN.iso iN))) := by
  obtain ⟨r', hr'⟩ := (Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
    N (tN.iso iN) (homOfLE hUN)
    (Scheme.Modules.Hom.app φ.hom U
      (M.presheaf.map (homOfLE hU).op
        (Scheme.Modules.trivializationGenerator M (tM.iso iM))))).exists
  obtain ⟨s', hs', -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
    M (tM.iso iM) (homOfLE hU)
    (Scheme.Modules.Hom.app φ.inv U
      (N.presheaf.map (homOfLE hUN).op
        (Scheme.Modules.trivializationGenerator N (tN.iso iN))))
  obtain ⟨u, -, huniq⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
    M (tM.iso iM) (homOfLE hU)
    (M.presheaf.map (homOfLE hU).op (Scheme.Modules.trivializationGenerator M (tM.iso iM)))
  have step1 : Scheme.Modules.Hom.app φ.inv U
        (Scheme.Modules.Hom.app φ.hom U
          (M.presheaf.map (homOfLE hU).op
            (Scheme.Modules.trivializationGenerator M (tM.iso iM)))) =
      M.presheaf.map (homOfLE hU).op
        (Scheme.Modules.trivializationGenerator M (tM.iso iM)) := by
    have hId : φ.hom ≫ φ.inv = 𝟙 _ := Iso.hom_inv_id φ
    calc Scheme.Modules.Hom.app φ.inv U
          (Scheme.Modules.Hom.app φ.hom U
            (M.presheaf.map (homOfLE hU).op
              (Scheme.Modules.trivializationGenerator M (tM.iso iM))))
        = Scheme.Modules.Hom.app (φ.hom ≫ φ.inv) U
            (M.presheaf.map (homOfLE hU).op
              (Scheme.Modules.trivializationGenerator M (tM.iso iM))) :=
          (congrArg (fun f : Γ(M, U) ⟶ Γ(M, U) =>
              ConcreteCategory.hom f
                (M.presheaf.map (homOfLE hU).op
                  (Scheme.Modules.trivializationGenerator M (tM.iso iM))))
            (Scheme.Modules.Hom.comp_app φ.hom φ.inv (U := U))).symm
      _ = Scheme.Modules.Hom.app (𝟙 _) U
            (M.presheaf.map (homOfLE hU).op
              (Scheme.Modules.trivializationGenerator M (tM.iso iM))) :=
          congrArg (fun ψ : M ⟶ M => Scheme.Modules.Hom.app ψ U
              (M.presheaf.map (homOfLE hU).op
                (Scheme.Modules.trivializationGenerator M (tM.iso iM)))) hId
      _ = M.presheaf.map (homOfLE hU).op
            (Scheme.Modules.trivializationGenerator M (tM.iso iM)) :=
          congrArg (fun f : Γ(M, U) ⟶ Γ(M, U) =>
              ConcreteCategory.hom f
                (M.presheaf.map (homOfLE hU).op
                  (Scheme.Modules.trivializationGenerator M (tM.iso iM))))
            (Scheme.Modules.Hom.id_app M (U := U))
  have hr's' : r' * s' = 1 := by
    have h1 : r' * s' = u := by
      apply huniq
      calc M.presheaf.map (homOfLE hU).op
            (Scheme.Modules.trivializationGenerator M (tM.iso iM))
          = Scheme.Modules.Hom.app φ.inv U
              (Scheme.Modules.Hom.app φ.hom U
                (M.presheaf.map (homOfLE hU).op
                  (Scheme.Modules.trivializationGenerator M (tM.iso iM)))) := step1.symm
        _ = Scheme.Modules.Hom.app φ.inv U
              (r' • (N.presheaf.map (homOfLE hUN).op
                (Scheme.Modules.trivializationGenerator N (tN.iso iN)))) := congrArg _ hr'
        _ = r' • Scheme.Modules.Hom.app φ.inv U
              (N.presheaf.map (homOfLE hUN).op
                (Scheme.Modules.trivializationGenerator N (tN.iso iN))) :=
            Scheme.Modules.Hom.app_smul _ _ _
        _ = r' • (s' • (M.presheaf.map (homOfLE hU).op
              (Scheme.Modules.trivializationGenerator M (tM.iso iM)))) := congrArg _ hs'
        _ = (r' * s') • (M.presheaf.map (homOfLE hU).op
              (Scheme.Modules.trivializationGenerator M (tM.iso iM))) := smul_smul _ _ _
    have h2 : (1 : Γ(W, U)) = u := by
      apply huniq
      have hcoord := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        M (tM.iso iM) (homOfLE hU)
        (M.presheaf.map (homOfLE hU).op
          (Scheme.Modules.trivializationGenerator M (tM.iso iM)))
      rw [hcoord]
      congr 1
      exact Scheme.Modules.trivializationCoordinate_map_trivializationGenerator _ _ _
    exact h1.trans h2.symm
  exact ⟨r', ⟨⟨r', s', hr's', by rw [mul_comm]; exact hr's'⟩, rfl⟩, hr'⟩

/-- A unit section of the structure sheaf evaluates to a nonzero complex
number at every complex point of its open. -/
private theorem evaluate_isUnit_ne_zero {Y : Scheme} (pY : Y ⟶ S) (U : Y.Opens) (s : Γ(Y, U))
    (hs : IsUnit s) (y : ComplexPoint (Over.mk pY)) (hy : y ∈ Point.overOpen U) :
    Point.evaluate U s y ≠ 0 := by
  rw [Point.evaluate, dite_eq_left (show y.underlying ∈ U from hy)]
  exact IsUnit.ne_zero (IsUnit.map (ConcreteCategory.hom y.stalkHom)
    (IsUnit.map (ConcreteCategory.hom (Y.presheaf.germ U y.underlying hy)) hs))

/-- Evaluation of a scalar multiple of structure-sheaf sections at a complex point. -/
private theorem evaluate_smul {Y : Scheme} (pY : Y ⟶ S) (U : Y.Opens) (a b : Γ(Y, U))
    (y : ComplexPoint (Over.mk pY)) (hy : y ∈ Point.overOpen U) :
    Point.evaluate U (a • b) y = Point.evaluate U a y * Point.evaluate U b y := by
  simp only [Point.evaluate, dite_eq_left (show y.underlying ∈ U from hy), smul_eq_mul, map_mul]

/-- The dual comparison map for `L` pulled back along `b`. -/
private noncomputable def dualAtBPi {W Y : Scheme} (L : InvertibleSheaf Y) (b : W ⟶ Y) :
    (Scheme.Modules.pullback b).obj L.dual.obj ⟶
      (ihom ((Scheme.Modules.pullback b).obj L.obj)).obj (𝟙_ W.Modules) :=
  (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
    ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ Y.Modules) ≫
    (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
      (Scheme.Modules.pullbackObjUnitIso b).hom

/-- Evaluation pairing of pulled-back sections along `b`. -/
private noncomputable def pairSecBPi {W Y : Scheme} (L : InvertibleSheaf Y) (b : W ⟶ Y)
    (U : W.Opens)
    (sD : Γ((Scheme.Modules.pullback b).obj L.dual.obj, U))
    (sL : Γ((Scheme.Modules.pullback b).obj L.obj, U)) : Γ(W, U) :=
  evSecPi ((Scheme.Modules.pullback b).obj L.obj) U ((dualAtBPi L b).app U sD) sL

/-- The pulled-back evaluation pairing is linear in the dual section. -/
private theorem pairSecBPi_smul_left {W Y : Scheme} (L : InvertibleSheaf Y) (b : W ⟶ Y)
    (U : W.Opens) (a : Γ(W, U))
    (sD : Γ((Scheme.Modules.pullback b).obj L.dual.obj, U))
    (sL : Γ((Scheme.Modules.pullback b).obj L.obj, U)) :
    pairSecBPi L b U (a • sD) sL = a • pairSecBPi L b U sD sL := by
  show evSecPi ((Scheme.Modules.pullback b).obj L.obj) U
      ((dualAtBPi L b).app U (a • sD)) sL =
    a • evSecPi ((Scheme.Modules.pullback b).obj L.obj) U ((dualAtBPi L b).app U sD) sL
  rw [Scheme.Modules.Hom.app_smul]
  exact evSecPi_smul_left _ U a _ sL

/-- The pulled-back evaluation pairing is linear in the section of the pullback of `L`. -/
private theorem pairSecBPi_smul_right {W Y : Scheme} (L : InvertibleSheaf Y) (b : W ⟶ Y)
    (U : W.Opens) (a : Γ(W, U))
    (sD : Γ((Scheme.Modules.pullback b).obj L.dual.obj, U))
    (sL : Γ((Scheme.Modules.pullback b).obj L.obj, U)) :
    pairSecBPi L b U sD (a • sL) = a • pairSecBPi L b U sD sL := by
  exact evSecPi_smul_right _ U a _ sL

/-- The pulled-back evaluation pairing commutes with restriction. -/
private theorem pairSecBPi_map {W Y : Scheme} (L : InvertibleSheaf Y) (b : W ⟶ Y)
    {U V : W.Opens} (h : V ≤ U)
    (sD : Γ((Scheme.Modules.pullback b).obj L.dual.obj, U))
    (sL : Γ((Scheme.Modules.pullback b).obj L.obj, U)) :
    W.presheaf.map (homOfLE h).op (pairSecBPi L b U sD sL) =
      pairSecBPi L b V (((Scheme.Modules.pullback b).obj L.dual.obj).presheaf.map
          (homOfLE h).op sD)
        (((Scheme.Modules.pullback b).obj L.obj).presheaf.map (homOfLE h).op sL) := by
  calc W.presheaf.map (homOfLE h).op (pairSecBPi L b U sD sL)
      = evSecPi ((Scheme.Modules.pullback b).obj L.obj) V
          (((ihom ((Scheme.Modules.pullback b).obj L.obj)).obj (𝟙_ W.Modules)).presheaf.map
            (homOfLE h).op ((dualAtBPi L b).app U sD))
          (((Scheme.Modules.pullback b).obj L.obj).presheaf.map (homOfLE h).op sL) :=
        evSecPi_map _ h _ sL
    _ = pairSecBPi L b V (((Scheme.Modules.pullback b).obj L.dual.obj).presheaf.map
            (homOfLE h).op sD)
          (((Scheme.Modules.pullback b).obj L.obj).presheaf.map (homOfLE h).op sL) := by
        show evSecPi ((Scheme.Modules.pullback b).obj L.obj) V
            (((ihom ((Scheme.Modules.pullback b).obj L.obj)).obj (𝟙_ W.Modules)).presheaf.map
              (homOfLE h).op ((dualAtBPi L b).app U sD)) _ =
          evSecPi ((Scheme.Modules.pullback b).obj L.obj) V
            ((dualAtBPi L b).app V (((Scheme.Modules.pullback b).obj L.dual.obj).presheaf.map
              (homOfLE h).op sD)) _
        congr 1
        exact (PresheafOfModules.naturality_apply (dualAtBPi L b).val (homOfLE h).op sD).symm

/-- The evaluation morphism from the tensor product of `L` with its dual to
the unit sheaf, from the dual identification and `ihom.ev`. -/
private noncomputable def evSecMorph {W : Scheme} (L : InvertibleSheaf W) :
    L.obj ⊗ L.dual.obj ⟶ 𝟙_ W.Modules :=
  ((𝟙 L.obj) ⊗ₘ (eqToHom (InvertibleSheaf.dual_obj L) :
    L.dual.obj ⟶ (ihom L.obj).obj (𝟙_ W.Modules))) ≫
    (ihom.ev L.obj).app (𝟙_ W.Modules)

private instance isIso_evSecMorph {W : Scheme} (L : InvertibleSheaf W) : IsIso (evSecMorph L) := by
  haveI : TauCeti.SheafOfModules.IsInvertible (R := W.ringCatSheaf) L.obj := L.property
  haveI : IsIso ((ihom.ev L.obj).app (𝟙_ W.Modules)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := W.sheaf) L.obj
  haveI : IsIso (eqToHom (InvertibleSheaf.dual_obj L) :
      L.dual.obj ⟶ (ihom L.obj).obj (𝟙_ W.Modules)) :=
    (eqToIso (InvertibleSheaf.dual_obj L)).isIso_hom
  show IsIso (((𝟙 L.obj) ⊗ₘ (eqToHom (InvertibleSheaf.dual_obj L) :
      L.dual.obj ⟶ (ihom L.obj).obj (𝟙_ W.Modules))) ≫
    (ihom.ev L.obj).app (𝟙_ W.Modules))
  infer_instance

/-- The isomorphism from the tensor-product sheaf of `L` and its dual to the
unit sheaf, built from the tensor-product identifications and `evSecMorph`. -/
private noncomputable def dualPairIsoPi {W : Scheme} (L : InvertibleSheaf W) :
    (TauCeti.SheafOfModules.tensorProduct W.sheaf L.obj L.dual.obj : W.Modules) ≅
      𝟙_ W.Modules :=
  (TauCeti.SheafOfModules.tensorProductIso W.sheaf L.obj L.dual.obj :
    (TauCeti.SheafOfModules.tensorProduct W.sheaf L.obj L.dual.obj : W.Modules) ≅
      ((PresheafOfModules.sheafification (𝟙 (W.ringCatSheaf.obj))).obj
        (L.obj.val ⊗ L.dual.obj.val) : W.Modules)) ≪≫
    (L.obj.tensorUnderlyingIso L.dual.obj).symm ≪≫
    (asIso (evSecMorph L) : (L.obj ⊗ L.dual.obj) ≅ 𝟙_ W.Modules)

/-- On a sufficiently small open around a complex point, the tensor-pairing
isomorphism applied to the tensor frame generator is a scalar multiple (the product
of the two restricted transition units) of the restricted unit section. -/
private theorem pairSecY_on_overlap_eq_smul {Y : Scheme} (pY : Y ⟶ S) (L : InvertibleSheaf Y)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).I) (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I)
    (y : ComplexPoint (Over.mk pY))
    (hy : y ∈ Point.overOpen ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X k)) :
    ∃ (pT : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj) (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).I) (j₀ : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (𝟙_ Y.Modules)).I) (W' : Y.Opens) (aD aL : Γ(Y, W'))
      (hW'T : W' ≤ (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj) (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).X pT) (hW'j₀ : W' ≤ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (𝟙_ Y.Modules)).X j₀)
      (hW'Wok : W' ≤ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X k),
      y.underlying ∈ (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj) (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).X pT ∧ y.underlying ∈ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (𝟙_ Y.Modules)).X j₀ ∧
      y ∈ Point.overOpen W' ∧
      Scheme.Modules.Hom.app (dualPairIsoPi L).hom W'
          ((Scheme.Modules.presheaf
            (TauCeti.SheafOfModules.tensorProduct Y.sheaf L.obj L.dual.obj)).map
            (homOfLE hW'T).op
            (Scheme.Modules.trivializationGenerator
              (TauCeti.SheafOfModules.tensorProduct Y.sheaf L.obj L.dual.obj)
              ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj) (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).iso pT))) =
        (aD * aL) • (Y.presheaf.map (homOfLE hW'Wok).op
          (pairSecYPi L _
            (L.dual.obj.presheaf.map (infLELeft ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X k)).op
              (Scheme.Modules.trivializationGenerator L.dual.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).iso i)))
            (L.obj.presheaf.map (infLERight ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X k)).op
              (Scheme.Modules.trivializationGenerator L.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).iso k))))) := by
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesD := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj
  let genD : ∀ i : framesD.I, Γ(L.dual.obj, framesD.X i) :=
    fun i => Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso i)
  let genL : ∀ k : framesL.I, Γ(L.obj, framesL.X k) :=
    fun k => Scheme.Modules.trivializationGenerator L.obj (framesL.iso k)
  let uSec : ∀ (i : framesD.I) (k : framesL.I), Γ(Y, framesD.X i ⊓ framesL.X k) :=
    fun i k => pairSecYPi L (framesD.X i ⊓ framesL.X k)
      (L.dual.obj.presheaf.map (infLELeft (framesD.X i) (framesL.X k)).op (genD i))
      (L.obj.presheaf.map (infLERight (framesD.X i) (framesL.X k)).op (genL k))
  have hy1 : y.underlying ∈ framesD.X i := hy.1
  have hy2 : y.underlying ∈ framesL.X k := hy.2
  haveI : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L.obj := L.property
  let φT : (TauCeti.SheafOfModules.tensorProduct Y.sheaf L.obj L.dual.obj : Y.Modules) ⟶
      𝟙_ Y.Modules := (dualPairIsoPi L).hom
  let t₂ := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (𝟙_ Y.Modules)
  obtain ⟨j₀, hj₀⟩ := ((Opens.coversTop_iff (Y : Type) t₂.X).mp t₂.coversTop).exists_mem
    y.underlying
  let tT := TauCeti.SheafOfModules.LocalTrivializations.tensorProduct framesL framesD
  obtain ⟨pT, hpT⟩ := ((Opens.coversTop_iff (Y : Type) tT.X).mp tT.coversTop).exists_mem
    y.underlying
  let W' : Y.Opens := tT.X pT ⊓ t₂.X j₀ ⊓ framesL.X k ⊓ framesD.X i
  have hyW' : y ∈ Point.overOpen W' := ⟨⟨⟨hpT, hj₀⟩, hy2⟩, hy1⟩
  have hW'k : W' ≤ framesL.X k := le_trans inf_le_left inf_le_right
  have hW'i : W' ≤ framesD.X i := inf_le_right
  have hW'j₀ : W' ≤ t₂.X j₀ := le_trans inf_le_left (le_trans inf_le_left inf_le_right)
  have hW'Wok : W' ≤ framesD.X i ⊓ framesL.X k := le_inf hW'i hW'k
  let r := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement
    framesL.coversTop framesD.coversTop
  have hXp : tT.X pT = r.X ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I
      framesL framesD).mp pT) :=
    congrFun (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_X framesL framesD) pT
  have hU : W' ≤ tT.X pT := le_trans inf_le_left (le_trans inf_le_left inf_le_left)
  have hL : W' ≤ framesL.X (r.leftIndex
      ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)) :=
    le_trans hU (le_trans (le_of_eq hXp) (r.left _).le)
  have hR : W' ≤ framesD.X (r.rightIndex
      ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)) :=
    le_trans hU (le_trans (le_of_eq hXp) (r.right _).le)
  have hcomb := tensorProduct_trivializationGenerator_map Y L L.dual framesL framesD
    pT W' hU hL hR
  let genT := Scheme.Modules.trivializationGenerator
    (TauCeti.SheafOfModules.tensorProduct Y.sheaf L.obj L.dual.obj) (tT.iso pT)
  let genT' : Γ((TauCeti.SheafOfModules.tensorProduct Y.sheaf L.obj L.dual.obj : Y.Modules), W') :=
    (Scheme.Modules.presheaf (TauCeti.SheafOfModules.tensorProduct Y.sheaf L.obj L.dual.obj)).map
      (homOfLE hU).op genT
  let sL' : Γ(L.obj, W') :=
    L.obj.presheaf.map (homOfLE hL).op (genL (r.leftIndex ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)))
  let sD' : Γ(L.dual.obj, W') :=
    L.dual.obj.presheaf.map (homOfLE hR).op (genD (r.rightIndex ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)))
  have hφ1 : Scheme.Modules.Hom.app φT W' genT' = (evSecMorph L).app W'
      (Scheme.Modules.Hom.app (L.obj.tensorUnderlyingIso L.dual.obj).inv W'
        (Scheme.Modules.Hom.app
          (TauCeti.SheafOfModules.tensorProductIso Y.sheaf L.obj L.dual.obj).hom W'
          genT')) := by
    show Scheme.Modules.Hom.app (dualPairIsoPi L).hom W' genT' = _
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.comp_app, asIso_hom]
    simp only [ConcreteCategory.comp_apply]
    congr 1
  have hφ2 : Scheme.Modules.Hom.app (L.obj.tensorUnderlyingIso L.dual.obj).inv W'
        (Scheme.Modules.Hom.app
          (TauCeti.SheafOfModules.tensorProductIso Y.sheaf L.obj L.dual.obj).hom W'
          genT') =
      (CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
          L.obj L.dual.obj).app (Opposite.op W')
        (sL' ⊗ₜ[Γ(Y, W')] sD') := hcomb
  have hφ3 : (evSecMorph L).app W'
      ((CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
          L.obj L.dual.obj).app (Opposite.op W')
        (sL' ⊗ₜ[Γ(Y, W')] sD')) =
      pairSecYPi L W' sD' sL' := by
    show ((ihom.ev L.obj).app (𝟙_ Y.Modules)).val.app (Opposite.op W')
        ((((𝟙 L.obj) ⊗ₘ (eqToHom (InvertibleSheaf.dual_obj L) :
          L.dual.obj ⟶ (ihom L.obj).obj (𝟙_ Y.Modules))).val.app (Opposite.op W'))
          ((CategoryTheory.Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
              L.obj L.dual.obj).app (Opposite.op W') (sL' ⊗ₜ[Γ(Y, W')] sD'))) =
      evSecPi L.obj W'
        ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (Opposite.op W') sD') sL'
    have hnat := congrArg (fun φ => φ.app (Opposite.op W')
        (sL' ⊗ₜ[Γ(Y, W')] sD'))
      (CategoryTheory.Functor.LaxMonoidal.μ_natural
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
        (𝟙 L.obj) (eqToHom (InvertibleSheaf.dual_obj L) :
          L.dual.obj ⟶ (ihom L.obj).obj (𝟙_ Y.Modules)))
    simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
      SheafOfModules.forget_map, TensorProduct.map_tmul, Functor.map_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hnat
    exact (congrArg _ hnat).symm
  let aD : Γ(Y, W') := Y.presheaf.map (homOfLE (le_inf hR hW'i)).op
    ((topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD (r.rightIndex ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)) i : Γ((Over.mk pY).left, framesD.X (r.rightIndex ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)) ⊓ framesD.X i)))
  let aL : Γ(Y, W') := Y.presheaf.map (homOfLE (le_inf hL hW'k)).op
    ((topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL (r.leftIndex ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)) k : Γ((Over.mk pY).left, framesL.X (r.leftIndex ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I framesL framesD).mp pT)) ⊓ framesL.X k)))
  have htL : sL' = aL •
      (L.obj.presheaf.map (homOfLE hW'k).op (genL k)) :=
      (restrictGenerator_eq_frameChange_smul L.obj (framesL.iso _) (framesL.iso k) hL hW'k).trans
        (by simp only [aL, topologicalLineBundleOnPointsTransitionUnit_coe] <;> rfl)
  have htD : sD' = aD •
      (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i)) :=
      (restrictGenerator_eq_frameChange_smul L.dual.obj (framesD.iso _) (framesD.iso i) hR hW'i).trans
        (by simp only [aD, topologicalLineBundleOnPointsTransitionUnit_coe] <;> rfl)
  have hrestr : pairSecYPi L W'
      (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i))
      (L.obj.presheaf.map (homOfLE hW'k).op (genL k)) =
      Y.presheaf.map (homOfLE hW'Wok).op (uSec i k) := by
    have h3 := pairSecYPi_map L hW'Wok
      (L.dual.obj.presheaf.map (infLELeft (framesD.X i) (framesL.X k)).op (genD i))
      (L.obj.presheaf.map (infLERight (framesD.X i) (framesL.X k)).op (genL k))
    have e1 : L.dual.obj.presheaf.map (homOfLE hW'Wok).op
        (L.dual.obj.presheaf.map (infLELeft (framesD.X i) (framesL.X k)).op (genD i)) =
        L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2
    have e2 : L.obj.presheaf.map (homOfLE hW'Wok).op
        (L.obj.presheaf.map (infLERight (framesD.X i) (framesL.X k)).op (genL k)) =
        L.obj.presheaf.map (homOfLE hW'k).op (genL k) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2
    rw [e1, e2] at h3
    exact h3.symm
  have hφ : Scheme.Modules.Hom.app φT W' genT' =
      (aD *
        aL) •
        (Y.presheaf.map (homOfLE hW'Wok).op (uSec i k)) := by
    have hφ0 : Scheme.Modules.Hom.app φT W' genT' = pairSecYPi L W' sD' sL' :=
      hφ1.trans ((congrArg (fun x : Γ((L.obj ⊗ L.dual.obj : Y.Modules), W') =>
        Scheme.Modules.Hom.app (evSecMorph L) W' x) hφ2).trans hφ3)
    have hφa : pairSecYPi L W' sD' sL' = pairSecYPi L W'
          (aD •
            (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i)))
          (aL •
            (L.obj.presheaf.map (homOfLE hW'k).op (genL k))) := by
        rw [htD, htL]
    have hφb : pairSecYPi L W'
          (aD •
            (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i)))
          (aL •
            (L.obj.presheaf.map (homOfLE hW'k).op (genL k))) =
        aD •
            (aL •
              pairSecYPi L W' (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i))
                (L.obj.presheaf.map (homOfLE hW'k).op (genL k))) :=
      (pairSecYPi_smul_left L W' _ _ _).trans
        (congrArg _ (pairSecYPi_smul_right L W' _ _ _))
    have hφc : aD •
            (aL •
              pairSecYPi L W' (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i))
                (L.obj.presheaf.map (homOfLE hW'k).op (genL k))) =
        (aD *
              aL) •
            pairSecYPi L W' (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i))
              (L.obj.presheaf.map (homOfLE hW'k).op (genL k)) :=
      smul_smul _ _ _
    have hφd : (aD *
              aL) •
            pairSecYPi L W' (L.dual.obj.presheaf.map (homOfLE hW'i).op (genD i))
              (L.obj.presheaf.map (homOfLE hW'k).op (genL k)) =
        (aD *
              aL) •
            (Y.presheaf.map (homOfLE hW'Wok).op (uSec i k)) :=
      congrArg _ hrestr
    exact hφ0.trans (hφa.trans (hφb.trans (hφc.trans hφd)))
  exact ⟨pT, j₀, W', aD, aL, hU, hW'j₀, hW'Wok, hpT, hj₀, hyW', hφ⟩

/-- If an isomorphism sends a generator to a unit multiple of a unit-sheaf
generator, and the tensor pairing equals a scalar multiple of a unit section,
then that unit section evaluates nonzero at the point. -/
private theorem evalPairSecY_ne_of_smul_eq {Y : Scheme} (pY : Y ⟶ S) (W' : Y.Opens)
    (y : ComplexPoint (Over.mk pY)) (hyW' : y ∈ Point.overOpen W')
    {M : Y.Modules} (φT : M ⟶ 𝟙_ Y.Modules) (genT' : Γ(M, W')) (gen₂' : Γ(𝟙_ Y.Modules, W'))
    (t₂ : TauCeti.SheafOfModules.LocalTrivializations (𝟙_ Y.Modules)) (j₀ : t₂.I)
    (hW'j₀ : W' ≤ t₂.X j₀)
    (hgen₂' : gen₂' = (𝟙_ Y.Modules).presheaf.map (homOfLE hW'j₀).op
      (Scheme.Modules.trivializationGenerator (𝟙_ Y.Modules) (t₂.iso j₀)))
    (aD aL uSecW' : Γ(Y, W'))
    (hr' : ∃ r : Γ(Y, W'), IsUnit r ∧ Scheme.Modules.Hom.app φT W' genT' = r • gen₂')
    (hφ : Scheme.Modules.Hom.app φT W' genT' = (aD * aL) • uSecW') :
    Point.evaluate W' uSecW' y ≠ 0 := by
  obtain ⟨r', hr'unit, hr'⟩ := hr'
  have heval_gen₂ : Point.evaluate W' gen₂' y ≠ 0 := by
    rw [hgen₂']
    have h1eq : (1 : Γ(Y, W')) =
        Scheme.Modules.trivializationCoordinate (𝟙_ Y.Modules) (t₂.iso j₀)
          (homOfLE hW'j₀) (1 : Γ(Y, W')) •
            ((𝟙_ Y.Modules).presheaf.map (homOfLE hW'j₀).op
              (Scheme.Modules.trivializationGenerator (𝟙_ Y.Modules) (t₂.iso j₀))) :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        (𝟙_ Y.Modules) (t₂.iso j₀) (homOfLE hW'j₀) (1 : Γ(Y, W'))
    have hev1 : Point.evaluate W' (1 : Γ(Y, W')) y = 1 := by
      simp only [Point.evaluate, dite_eq_left (show y.underlying ∈ W' from hyW'), map_one]
    have hev2 : Point.evaluate W' (1 : Γ(Y, W')) y =
        Point.evaluate W' (Scheme.Modules.trivializationCoordinate (𝟙_ Y.Modules)
          (t₂.iso j₀) (homOfLE hW'j₀) (1 : Γ(Y, W'))) y *
          Point.evaluate W' ((𝟙_ Y.Modules).presheaf.map (homOfLE hW'j₀).op
            (Scheme.Modules.trivializationGenerator (𝟙_ Y.Modules) (t₂.iso j₀))) y := by
      calc Point.evaluate W' (1 : Γ(Y, W')) y
          = Point.evaluate W'
              (Scheme.Modules.trivializationCoordinate (𝟙_ Y.Modules) (t₂.iso j₀)
                (homOfLE hW'j₀) (1 : Γ(Y, W')) •
                  ((𝟙_ Y.Modules).presheaf.map (homOfLE hW'j₀).op
                    (Scheme.Modules.trivializationGenerator (𝟙_ Y.Modules) (t₂.iso j₀)))) y :=
            congrArg (fun s => Point.evaluate W' s y) h1eq
        _ = _ := evaluate_smul pY W' _ _ y hyW'
    rw [hev1] at hev2
    intro hz
    rw [hz, mul_zero] at hev2
    exact one_ne_zero hev2
  have hevalφ : Point.evaluate W' (Scheme.Modules.Hom.app φT W' genT') y ≠ 0 := by
    rw [hr']
    have hmul : Point.evaluate W' (r' • gen₂') y =
        Point.evaluate W' r' y * Point.evaluate W' gen₂' y :=
      evaluate_smul pY W' r' gen₂' y hyW'
    rw [hmul]
    exact mul_ne_zero (evaluate_isUnit_ne_zero pY W' r' hr'unit y hyW') heval_gen₂
  have hev : Point.evaluate W' (Scheme.Modules.Hom.app φT W' genT') y =
      Point.evaluate W' (aD * aL) y * Point.evaluate W' uSecW' y := by
    rw [hφ, evaluate_smul pY W' _ _ y hyW']
  have hne2 : Point.evaluate W' uSecW' y ≠ 0 :=
    (mul_ne_zero_iff.mp (hev ▸ hevalφ)).2
  exact hne2

/-- The unit section obtained by pairing frame generators of the dual and
of `L` on an overlap. -/
private noncomputable def pairUnitSectionPi {Y : Scheme} (pY : Y ⟶ S) (L : InvertibleSheaf Y)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).I)
    (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I) :
    Γ(Y, (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X i ⊓
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X k) :=
  dualAnalytificationPairing (Over.mk pY) L i k

/-- The scalar by which the pairing of frame generators evaluates at a point,
using the charts chosen by the line bundles at that point. -/
private noncomputable def pairEvalFunPi {Y : Scheme} (pY : Y ⟶ S) (L : InvertibleSheaf Y) :
    ComplexPoint (Over.mk pY) → ℂ := fun y =>
  Point.evaluate _
    (pairUnitSectionPi pY L
      ((topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).indexAt y)
      ((topologicalLineBundleOnPoints (Over.mk pY) L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).indexAt y)) y

/-- The fibrewise pairing of the topological lines of `L` and of its dual,
scaled by the evaluated unit section. -/
private noncomputable def pairFunPi {Y : Scheme} (pY : Y ⟶ S) (L : InvertibleSheaf Y)
    (y : ComplexPoint (Over.mk pY)) :
    (topologicalLineBundleOnPoints (Over.mk pY) L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber y →L[ℂ]
      (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber y →L[ℂ] ℂ :=
  by
    letI : IsNormableSpace ℂ ((generalAnalyticLineBundle (Over.mk pY) L).Fiber y) := by
      rw [generalAnalyticLineBundle_eq]
      change IsNormableSpace ℂ ℂ
      infer_instance
    letI : IsNormableSpace ℂ ((generalAnalyticLineBundle (Over.mk pY) L.dual).Fiber y) := by
      rw [generalAnalyticLineBundle_eq]
      change IsNormableSpace ℂ ℂ
      infer_instance
    exact (dualAnalytificationIso (Over.mk pY) L y).toContinuousLinearMap.flip

/-- On fixed charts containing a point, the fibrewise pairing equals the product
of the two chart coordinates and the evaluated unit section for those charts:
the transition-unit factors from the point's own charts cancel by the cocycle. -/
private theorem pairFunPi_apply_on_chart {Y : Scheme} (pY : Y ⟶ S) (L : InvertibleSheaf Y)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I)
    (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).I)
    (y : ComplexPoint (Over.mk pY))
    (hyi : y ∈ Point.overOpen
      ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i))
    (hyk : y ∈ Point.overOpen
      ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X k))
    (v : (topologicalLineBundleOnPoints (Over.mk pY) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber y)
    (w : (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber y) :
    pairFunPi pY L y v w =
      ((topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).localTriv i
        ⟨y, v⟩).2 *
      ((topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).localTriv k
        ⟨y, w⟩).2 *
      Point.evaluate
        ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X k ⊓
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i)
        (pairUnitSectionPi pY L k i) y := by
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesD := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj
  let coreL := topologicalLineBundleOnPoints (Over.mk pY) L.obj framesL
  let coreD := topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj framesD
  have hyL : y ∈ Point.overOpen (framesL.X (coreL.indexAt y)) := by
    rw [← topologicalLineBundleOnPoints_baseSet]
    exact coreL.mem_baseSet_at y
  have hyD : y ∈ Point.overOpen (framesD.X (coreD.indexAt y)) := by
    rw [← topologicalLineBundleOnPoints_baseSet]
    exact coreD.mem_baseSet_at y
  have hyi' : y ∈ coreL.baseSet i := hyi
  have hyk' : y ∈ coreD.baseSet k := hyk
  have hsndL : (coreL.localTriv i ⟨y, v⟩).2 =
      Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
          (coreL.indexAt y) i) y * (show ℂ from v) := by
    erw [VectorBundleCore.localTriv_apply, topologicalLineBundleOnPoints_coordChange_apply,
      smul_eq_mul]
  have hsndD : (coreD.localTriv k ⟨y, w⟩).2 =
      Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
          (coreD.indexAt y) k) y * (show ℂ from w) := by
    erw [VectorBundleCore.localTriv_apply, topologicalLineBundleOnPoints_coordChange_apply,
      smul_eq_mul]
  have hv_eq : (show ℂ from v) =
      Point.evaluate (framesL.X i ⊓ framesL.X (coreL.indexAt y))
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL i
          (coreL.indexAt y)) y * (coreL.localTriv i ⟨y, v⟩).2 := by
    calc (show ℂ from v)
        = coreL.coordChange i (coreL.indexAt y) y
            (coreL.coordChange (coreL.indexAt y) i y (show ℂ from v)) := by
          rw [coreL.coordChange_comp (coreL.indexAt y) i (coreL.indexAt y) y
            ⟨⟨coreL.mem_baseSet_at y, hyi'⟩, coreL.mem_baseSet_at y⟩ (show ℂ from v),
            coreL.coordChange_self (coreL.indexAt y) y (coreL.mem_baseSet_at y)
              (show ℂ from v)]
      _ = Point.evaluate (framesL.X i ⊓ framesL.X (coreL.indexAt y))
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL i
              (coreL.indexAt y)) y *
          (Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
              (coreL.indexAt y) i) y * (show ℂ from v)) := by
          erw [topologicalLineBundleOnPoints_coordChange_apply,
            topologicalLineBundleOnPoints_coordChange_apply, smul_eq_mul, smul_eq_mul]
      _ = Point.evaluate (framesL.X i ⊓ framesL.X (coreL.indexAt y))
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL i
              (coreL.indexAt y)) y * (coreL.localTriv i ⟨y, v⟩).2 := by
          rw [hsndL]
  have hw_eq : (show ℂ from w) =
      Point.evaluate (framesD.X k ⊓ framesD.X (coreD.indexAt y))
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD k
          (coreD.indexAt y)) y * (coreD.localTriv k ⟨y, w⟩).2 := by
    calc (show ℂ from w)
        = coreD.coordChange k (coreD.indexAt y) y
            (coreD.coordChange (coreD.indexAt y) k y (show ℂ from w)) := by
          rw [coreD.coordChange_comp (coreD.indexAt y) k (coreD.indexAt y) y
            ⟨⟨coreD.mem_baseSet_at y, hyk'⟩, coreD.mem_baseSet_at y⟩ (show ℂ from w),
            coreD.coordChange_self (coreD.indexAt y) y (coreD.mem_baseSet_at y)
              (show ℂ from w)]
      _ = Point.evaluate (framesD.X k ⊓ framesD.X (coreD.indexAt y))
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD k
              (coreD.indexAt y)) y *
          (Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
              (coreD.indexAt y) k) y * (show ℂ from w)) := by
          erw [topologicalLineBundleOnPoints_coordChange_apply,
            topologicalLineBundleOnPoints_coordChange_apply, smul_eq_mul, smul_eq_mul]
      _ = Point.evaluate (framesD.X k ⊓ framesD.X (coreD.indexAt y))
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD k
              (coreD.indexAt y)) y * (coreD.localTriv k ⟨y, w⟩).2 := by
          rw [hsndD]
  have heFun_eq : pairEvalFunPi pY L y =
      Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
          (coreD.indexAt y) k) y *
      (Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
          (coreL.indexAt y) i) y *
      Point.evaluate (framesD.X k ⊓ framesL.X i) (pairUnitSectionPi pY L k i) y) := by
    let W'' : Y.Opens := ((framesD.X k ⊓ framesL.X i) ⊓
      framesD.X (coreD.indexAt y)) ⊓ framesL.X (coreL.indexAt y)
    have hyW'' : y ∈ Point.overOpen W'' := by
      have h1 : y.underlying ∈ framesD.X k := hyk
      have h2 : y.underlying ∈ framesL.X i := hyi
      have h3 : y.underlying ∈ framesD.X (coreD.indexAt y) := hyD
      have h4 : y.underlying ∈ framesL.X (coreL.indexAt y) := hyL
      have h12 : y.underlying ∈ framesD.X k ⊓ framesL.X i := ⟨h1, h2⟩
      have h123 : y.underlying ∈ (framesD.X k ⊓ framesL.X i) ⊓
          framesD.X (coreD.indexAt y) := ⟨h12, h3⟩
      exact ⟨h123, h4⟩
    have hW''aD : W'' ≤ framesD.X (coreD.indexAt y) := le_trans inf_le_left inf_le_right
    have hW''aL : W'' ≤ framesL.X (coreL.indexAt y) := inf_le_right
    have hW''k : W'' ≤ framesD.X k :=
      le_trans (le_trans inf_le_left inf_le_left) inf_le_left
    have hW''i : W'' ≤ framesL.X i :=
      le_trans (le_trans inf_le_left inf_le_left) inf_le_right
    have hW''le : W'' ≤ framesD.X (coreD.indexAt y) ⊓ framesL.X (coreL.indexAt y) :=
      le_inf hW''aD hW''aL
    have hW''ki : W'' ≤ framesD.X k ⊓ framesL.X i := le_inf hW''k hW''i
    have hW''aDk : W'' ≤ framesD.X (coreD.indexAt y) ⊓ framesD.X k :=
      le_inf hW''aD hW''k
    have hW''aLi : W'' ≤ framesL.X (coreL.indexAt y) ⊓ framesL.X i :=
      le_inf hW''aL hW''i
    have hgenD : L.dual.obj.presheaf.map (homOfLE hW''aD).op
        (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso (coreD.indexAt y))) =
        (((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aD hW''k)).op
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
            (coreD.indexAt y) k :
            Γ((Over.mk pY).left, framesD.X (coreD.indexAt y) ⊓ framesD.X k))) •
          (L.dual.obj.presheaf.map (homOfLE hW''k).op
            (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso k)))) :=
      (restrictGenerator_eq_frameChange_smul L.dual.obj (framesD.iso _) (framesD.iso k)
        hW''aD hW''k).trans (by rw [topologicalLineBundleOnPointsTransitionUnit_coe] <;> rfl)
    have hgenL : L.obj.presheaf.map (homOfLE hW''aL).op
        (Scheme.Modules.trivializationGenerator L.obj (framesL.iso (coreL.indexAt y))) =
        (((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aL hW''i)).op
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
            (coreL.indexAt y) i :
            Γ((Over.mk pY).left, framesL.X (coreL.indexAt y) ⊓ framesL.X i))) •
          (L.obj.presheaf.map (homOfLE hW''i).op
            (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i)))) :=
      (restrictGenerator_eq_frameChange_smul L.obj (framesL.iso _) (framesL.iso i)
        hW''aL hW''i).trans (by rw [topologicalLineBundleOnPointsTransitionUnit_coe] <;> rfl)
    have hsec : (Over.mk pY).left.presheaf.map (homOfLE hW''le).op
        (pairUnitSectionPi pY L (coreD.indexAt y) (coreL.indexAt y)) =
        (((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aD hW''k)).op
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
            (coreD.indexAt y) k :
            Γ((Over.mk pY).left, framesD.X (coreD.indexAt y) ⊓ framesD.X k))) *
        ((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aL hW''i)).op
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
            (coreL.indexAt y) i :
            Γ((Over.mk pY).left, framesL.X (coreL.indexAt y) ⊓ framesL.X i)))) •
        ((Over.mk pY).left.presheaf.map (homOfLE hW''ki).op (pairUnitSectionPi pY L k i)) := by
      calc (Over.mk pY).left.presheaf.map (homOfLE hW''le).op
            (pairUnitSectionPi pY L (coreD.indexAt y) (coreL.indexAt y))
          = pairSecYPi L W''
              (L.dual.obj.presheaf.map (homOfLE hW''aD).op
                (Scheme.Modules.trivializationGenerator L.dual.obj
                  (framesD.iso (coreD.indexAt y))))
              (L.obj.presheaf.map (homOfLE hW''aL).op
                (Scheme.Modules.trivializationGenerator L.obj
                  (framesL.iso (coreL.indexAt y)))) := by
            have hev := dualAnalytificationPairing_evaluation pY L (coreD.indexAt y)
              (coreL.indexAt y)
            dsimp only at hev
            rw [pairUnitSectionPi, hev]
            show (Over.mk pY).left.presheaf.map (homOfLE hW''le).op
                (pairSecYPi L (framesD.X (coreD.indexAt y) ⊓ framesL.X (coreL.indexAt y))
                  (L.dual.obj.presheaf.map (infLELeft _ _).op
                    (Scheme.Modules.trivializationGenerator L.dual.obj
                      (framesD.iso (coreD.indexAt y))))
                  (L.obj.presheaf.map (infLERight _ _).op
                    (Scheme.Modules.trivializationGenerator L.obj
                      (framesL.iso (coreL.indexAt y))))) = _
            rw [pairSecYPi_map]
            congr 1
            · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
              congr 2
            · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
              congr 2
        _ = pairSecYPi L W''
              ((((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aD hW''k)).op
                (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
                  (coreD.indexAt y) k :
                  Γ((Over.mk pY).left, framesD.X (coreD.indexAt y) ⊓ framesD.X k))) •
                (L.dual.obj.presheaf.map (homOfLE hW''k).op
                  (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso k)))))
              ((((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aL hW''i)).op
                (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
                  (coreL.indexAt y) i :
                  Γ((Over.mk pY).left, framesL.X (coreL.indexAt y) ⊓ framesL.X i))) •
                (L.obj.presheaf.map (homOfLE hW''i).op
                  (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i))))) := by
            rw [hgenD, hgenL]
        _ = (((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aD hW''k)).op
              (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
                (coreD.indexAt y) k :
                Γ((Over.mk pY).left, framesD.X (coreD.indexAt y) ⊓ framesD.X k))) *
              ((Over.mk pY).left.presheaf.map (homOfLE (le_inf hW''aL hW''i)).op
                (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
                  (coreL.indexAt y) i :
                  Γ((Over.mk pY).left, framesL.X (coreL.indexAt y) ⊓ framesL.X i)))) •
              ((Over.mk pY).left.presheaf.map (homOfLE hW''ki).op (pairUnitSectionPi pY L k i)) := by
            rw [pairSecYPi_smul_left, pairSecYPi_smul_right, smul_smul]
            congr 1
            show pairSecYPi L W'' _ _ = (Over.mk pY).left.presheaf.map (homOfLE hW''ki).op
              (pairUnitSectionPi pY L k i)
            have hev := dualAnalytificationPairing_evaluation pY L k i
            dsimp only at hev
            rw [pairUnitSectionPi, hev]
            show pairSecYPi L W'' _ _ = (Over.mk pY).left.presheaf.map (homOfLE hW''ki).op
              (pairSecYPi L (framesD.X k ⊓ framesL.X i)
                (L.dual.obj.presheaf.map (infLELeft _ _).op
                  (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso k)))
                (L.obj.presheaf.map (infLERight _ _).op
                  (Scheme.Modules.trivializationGenerator L.obj (framesL.iso i))))
            rw [pairSecYPi_map]
            congr 1
            · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
              congr 2
            · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
              congr 2
    calc pairEvalFunPi pY L y
        = Point.evaluate W''
            ((Over.mk pY).left.presheaf.map (homOfLE hW''le).op
              (pairUnitSectionPi pY L (coreD.indexAt y) (coreL.indexAt y))) y := by
          show Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesL.X (coreL.indexAt y))
              (pairUnitSectionPi pY L (coreD.indexAt y) (coreL.indexAt y)) y = _
          rw [Point.evaluate_res hW''le _ _ hyW'']
      _ = Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
              (coreD.indexAt y) k) y *
          (Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
            (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
              (coreL.indexAt y) i) y *
          Point.evaluate (framesD.X k ⊓ framesL.X i) (pairUnitSectionPi pY L k i) y) := by
          rw [hsec, ← smul_smul, evaluate_smul pY W'' _ _ _ hyW'',
            evaluate_smul pY W'' _ _ _ hyW'', ← Point.evaluate_res hW''aDk _ _ hyW'',
            ← Point.evaluate_res hW''aLi _ _ hyW'', ← Point.evaluate_res hW''ki _ _ hyW'']
  have hcL : Point.evaluate (framesL.X i ⊓ framesL.X (coreL.indexAt y))
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL i
          (coreL.indexAt y)) y *
      Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
          (coreL.indexAt y) i) y = 1 := by
    have hcoc := generalAnalyticLineBundle_transition_cocycle (Over.mk pY) L.obj framesL
      (fun a b => topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL a b)
      (fun a b => topologicalLineBundleOnPointsTransitionUnit_spec (Over.mk pY) L.obj framesL a b)
      i (coreL.indexAt y) i y ⟨⟨hyi, hyL⟩, hyi⟩
    have hself := generalAnalyticLineBundle_transition_self (Over.mk pY) L.obj framesL
      (fun a b => topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL a b)
      (fun a b => topologicalLineBundleOnPointsTransitionUnit_spec (Over.mk pY) L.obj framesL a b)
      i y hyi
    rw [mul_comm, hcoc, hself]
  have hcD : Point.evaluate (framesD.X k ⊓ framesD.X (coreD.indexAt y))
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD k
          (coreD.indexAt y)) y *
      Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
        (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
          (coreD.indexAt y) k) y = 1 := by
    have hcoc := generalAnalyticLineBundle_transition_cocycle (Over.mk pY) L.dual.obj framesD
      (fun a b => topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD a b)
      (fun a b => topologicalLineBundleOnPointsTransitionUnit_spec (Over.mk pY) L.dual.obj framesD a b)
      k (coreD.indexAt y) k y ⟨⟨hyk, hyD⟩, hyk⟩
    have hself := generalAnalyticLineBundle_transition_self (Over.mk pY) L.dual.obj framesD
      (fun a b => topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD a b)
      (fun a b => topologicalLineBundleOnPointsTransitionUnit_spec (Over.mk pY) L.dual.obj framesD a b)
      k y hyk
    rw [mul_comm, hcoc, hself]
  have hap : pairFunPi pY L y v w =
      (show ℂ from v) * (show ℂ from w) * pairEvalFunPi pY L y := by
    change dualAnalytificationIso (Over.mk pY) L y w v = _
    have h := dualPullbackEvaluation_geometric_section_dual_iso_apply
      (Over.mk pY) L y (show ℂ from w) (show ℂ from v)
    have hD := congrArg (fun c => c.indexAt y) (generalAnalyticLineBundle_eq (Over.mk pY) L.dual)
    have hL := congrArg (fun c => c.indexAt y) (generalAnalyticLineBundle_eq (Over.mk pY) L)
    erw [h]
    rw [hD, hL]
    change _ * _ * _ = _ * _ * Point.evaluate _ (dualAnalytificationPairing _ _ _ _) _
    ring
  calc pairFunPi pY L y v w
      = (show ℂ from v) * (show ℂ from w) * pairEvalFunPi pY L y := hap
    _ = (Point.evaluate (framesL.X i ⊓ framesL.X (coreL.indexAt y))
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL i
            (coreL.indexAt y)) y * (coreL.localTriv i ⟨y, v⟩).2) *
        (Point.evaluate (framesD.X k ⊓ framesD.X (coreD.indexAt y))
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD k
            (coreD.indexAt y)) y * (coreD.localTriv k ⟨y, w⟩).2) *
        (Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
            (coreD.indexAt y) k) y *
        (Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
          (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
            (coreL.indexAt y) i) y *
        Point.evaluate (framesD.X k ⊓ framesL.X i) (pairUnitSectionPi pY L k i) y)) := by
        nth_rewrite 1 [hv_eq]
        nth_rewrite 1 [hw_eq]
        rw [heFun_eq]
    _ = ((topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).localTriv i
        ⟨y, v⟩).2 *
      ((topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).localTriv k
        ⟨y, w⟩).2 *
      Point.evaluate
        ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X k ⊓
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i)
        (pairUnitSectionPi pY L k i) y := by
        have hreg : (Point.evaluate (framesL.X i ⊓ framesL.X (coreL.indexAt y))
              (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL i
                (coreL.indexAt y)) y * (coreL.localTriv i ⟨y, v⟩).2) *
            (Point.evaluate (framesD.X k ⊓ framesD.X (coreD.indexAt y))
              (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD k
                (coreD.indexAt y)) y * (coreD.localTriv k ⟨y, w⟩).2) *
            (Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
              (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
                (coreD.indexAt y) k) y *
            (Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
              (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
                (coreL.indexAt y) i) y *
            Point.evaluate (framesD.X k ⊓ framesL.X i) (pairUnitSectionPi pY L k i) y)) =
(Point.evaluate (framesL.X i ⊓ framesL.X (coreL.indexAt y))
                (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL i
                  (coreL.indexAt y)) y *
              Point.evaluate (framesL.X (coreL.indexAt y) ⊓ framesL.X i)
                (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.obj framesL
                  (coreL.indexAt y) i) y) *
            (Point.evaluate (framesD.X k ⊓ framesD.X (coreD.indexAt y))
                (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD k
                  (coreD.indexAt y)) y *
              Point.evaluate (framesD.X (coreD.indexAt y) ⊓ framesD.X k)
                (topologicalLineBundleOnPointsTransitionUnit (Over.mk pY) L.dual.obj framesD
                  (coreD.indexAt y) k) y) *
            ((coreL.localTriv i ⟨y, v⟩).2 * (coreD.localTriv k ⟨y, w⟩).2 *
              Point.evaluate (framesD.X k ⊓ framesL.X i) (pairUnitSectionPi pY L k i) y) := by
          ring
        rw [hreg, hcL, hcD]
        ring

/-- The fibrewise pairing of the topological lines of `L` and of its dual is
continuous on pairs of total-space points over a common base point. -/
private theorem pairFunPi_continuous {Y : Scheme} (pY : Y ⟶ S) (L : InvertibleSheaf Y) :
    Continuous (fun q : {p : Bundle.TotalSpace ℂ
          (topologicalLineBundleOnPoints (Over.mk pY) L.obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber ×
        Bundle.TotalSpace ℂ (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber //
        p.1.1 = p.2.1} =>
      pairFunPi pY L q.1.1.1 q.1.1.2
        (cast (congrArg (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber
            q.2.symm) q.1.2.2)) := by
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesD := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj
  let coreL := topologicalLineBundleOnPoints (Over.mk pY) L.obj framesL
  let coreD := topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj framesD
  have heval_cont : ∀ (U : Y.Opens) (s : Γ(Y, U)),
      ContinuousOn (fun z : ComplexPoint (Over.mk pY) => Point.evaluate U s z)
        (Point.overOpen U) := by
    intro U s
    rw [continuousOn_iff']
    intro V hV
    have hopen : IsOpen (Point.overOpen U ∩
        (Point.evaluate U s : ComplexPoint (Over.mk pY) → ℂ) ⁻¹' V) :=
      @Point.isOpen_overOpen_inter_preimage ℂ _ _ (Over.mk pY) _ _ _ U s V hV
    refine ⟨Point.overOpen U ∩ Point.evaluate U s ⁻¹' V, hopen, ?_⟩
    ext z
    simp only [Point.overOpen, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [continuous_iff_continuousAt]
  intro q0
  let i := coreL.indexAt q0.1.1.1
  let k := coreD.indexAt q0.1.1.1
  have hcont_fst : Continuous (fun q : {p : Bundle.TotalSpace ℂ
        (topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber ×
      Bundle.TotalSpace ℂ (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber //
      p.1.1 = p.2.1} => q.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hcont_snd : Continuous (fun q : {p : Bundle.TotalSpace ℂ
        (topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber ×
      Bundle.TotalSpace ℂ (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber //
      p.1.1 = p.2.1} => q.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hcont_proj : Continuous (fun q : {p : Bundle.TotalSpace ℂ
        (topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber ×
      Bundle.TotalSpace ℂ (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber //
      p.1.1 = p.2.1} => q.1.1.1) :=
    coreL.continuous_proj.comp hcont_fst
  let U : Set {p : Bundle.TotalSpace ℂ
        (topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber ×
      Bundle.TotalSpace ℂ (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber //
      p.1.1 = p.2.1} :=
    (fun q => q.1.1.1) ⁻¹' coreL.baseSet i ∩ (fun q => q.1.1.1) ⁻¹' coreD.baseSet k
  have hUopen : IsOpen U :=
    ((coreL.isOpen_baseSet i).preimage hcont_proj).inter
      ((coreD.isOpen_baseSet k).preimage hcont_proj)
  have hq0U : q0 ∈ U := ⟨coreL.mem_baseSet_at _, coreD.mem_baseSet_at _⟩
  refine ContinuousOn.continuousAt ?_ (hUopen.mem_nhds hq0U)
  have ha_cont : ContinuousOn (fun q => (coreL.localTriv i q.1.1).2) U := by
    refine continuous_snd.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine (coreL.localTriv i).toOpenPartialHomeomorph.continuousOn_toFun.comp
      hcont_fst.continuousOn ?_
    intro q hq
    rw [VectorBundleCore.mem_localTriv_source]
    exact hq.1
  have hb_cont : ContinuousOn (fun q => (coreD.localTriv k q.1.2).2) U := by
    refine continuous_snd.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine (coreD.localTriv k).toOpenPartialHomeomorph.continuousOn_toFun.comp
      hcont_snd.continuousOn ?_
    intro q hq
    rw [VectorBundleCore.mem_localTriv_source]
    exact q.2 ▸ hq.2
  have he_cont : ContinuousOn (fun q => Point.evaluate (framesD.X k ⊓ framesL.X i)
      (pairUnitSectionPi pY L k i) q.1.1.1) U :=
    (heval_cont (framesD.X k ⊓ framesL.X i) (pairUnitSectionPi pY L k i)).comp
      hcont_proj.continuousOn (by intro q hq; exact ⟨hq.2, hq.1⟩)
  refine ContinuousOn.congr (ContinuousOn.mul (ContinuousOn.mul ha_cont hb_cont) he_cont)
    (fun q hq => ?_)
  rw [pairFunPi_apply_on_chart pY L i k q.1.1.1
    (by rw [← topologicalLineBundleOnPoints_baseSet]; exact hq.1)
    (by rw [← topologicalLineBundleOnPoints_baseSet]; exact hq.2) q.1.1.2
    (cast (congrArg _ q.2.symm) q.1.2.2)]
  have hpt : (⟨q.1.1.1, cast (congrArg _ q.2.symm) q.1.2.2⟩ :
      Bundle.TotalSpace ℂ (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber) =
      q.1.2 := by
    exact Bundle.TotalSpace.ext q.2 (cast_heq (congrArg _ q.2.symm) q.1.2.2)
  congr 1
  congr 1
  exact congrArg (fun p => (coreD.localTriv k p).2) hpt

/-- The fibrewise pairing of the topological lines of `L` and of its dual is
invariant under the lifted torus actions from analytic realizations of a
linearization of `L` and a compatible linearization of its dual. -/
private theorem pairFunPi_invariant {Y : Scheme} (pY : Y ⟶ S) [ModObj T (Over.mk pY)]
    (L : InvertibleSheaf Y)
    (lin : CoherentLinearizationGeneral pY L.obj)
    (dl : CoherentLinearizationGeneral pY L.dual.obj)
    (hdual :
      let a := (ModObj.smul (M := T) (X := Over.mk pY)).left
      let q := (snd T (Over.mk pY)).left
      let unit := 𝟙_ ((Over.forget S).obj (T ⊗ Over.mk pY)).Modules
      let dualAt (b : (Over.forget S).obj (T ⊗ Over.mk pY) ⟶ Y) :=
        (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
          ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ Y.Modules) ≫
          (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
            (Scheme.Modules.pullbackObjUnitIso b).hom
      dualAt a ≫ (MonoidalClosed.pre lin.pullbackIso.inv).app unit =
        dl.pullbackIso.hom ≫ dualAt q)
    (aL : AnalyticLineLinearization pY _ L lin)
    (aD : AnalyticLineLinearization pY _ L.dual dl) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk pY))
      (v : (topologicalLineBundleOnPoints (Over.mk pY) L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber y)
      (w : (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber y),
      pairFunPi pY L (t • y) (aL.lift t y v) (aD.lift t y w) = pairFunPi pY L y v w := by
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro t y v w
  have hpre : ∀ {W : Scheme} {A B : W.Modules} (φ : B ⟶ A) (U : W.Opens)
      (x : Γ(B, U)) (d : Γ((ihom A).obj (𝟙_ W.Modules), U)),
      evSecPi B U (((MonoidalClosed.pre φ).app (𝟙_ W.Modules)).app U d) x =
        evSecPi A U d (φ.app U x) := by
    intro W A B φ U x d
    let D := (ihom A).obj (𝟙_ W.Modules)
    let ψ : D ⟶ (ihom B).obj (𝟙_ W.Modules) :=
      (MonoidalClosed.pre φ).app (𝟙_ W.Modules)
    let muSec := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) B D (x ⊗ₜ d)
    have hleft := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural_right (Scheme.Modules.sectionsFunctor U) B ψ) (x ⊗ₜ d)
    have hright := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) φ D) (x ⊗ₜ d)
    simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
      Scheme.Modules.sectionsFunctor_map] at hleft
    simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
      Scheme.Modules.sectionsFunctor_map] at hright
    have hm := congrArg (fun k => k.app U muSec)
      (MonoidalClosed.id_tensor_pre_app_comp_ev φ (𝟙_ W.Modules))
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hm
    change ((ihom.ev B).app (𝟙_ W.Modules)).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) B ((ihom B).obj (𝟙_ W.Modules))
          (x ⊗ₜ ψ.app U d)) =
      ((ihom.ev A).app (𝟙_ W.Modules)).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A D (φ.app U x ⊗ₜ d))
    exact (congrArg (((ihom.ev B).app (𝟙_ W.Modules)).app U) hleft).trans
      (hm.trans (congrArg (((ihom.ev A).app (𝟙_ W.Modules)).app U) hright.symm))
  let a := (ModObj.smul (M := T) (X := Over.mk pY)).left
  let q := (snd T (Over.mk pY)).left
  have htransport : ∀ (U : ((Over.forget S).obj (T ⊗ Over.mk pY)).Opens)
      (d : Γ((Scheme.Modules.pullback a).obj L.dual.obj, U))
      (x : Γ((Scheme.Modules.pullback a).obj L.obj, U)),
      pairSecBPi L q U (dl.pullbackIso.hom.app U d) (lin.pullbackIso.hom.app U x) =
        pairSecBPi L a U d x := by
    intro U d x
    change dualAtBPi L a ≫ (MonoidalClosed.pre lin.pullbackIso.inv).app _ =
      dl.pullbackIso.hom ≫ dualAtBPi L q at hdual
    have hd := congrArg (fun f => f.app U d) hdual
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hd
    have hx := congrArg (fun f => f.app U x) lin.pullbackIso.hom_inv_id
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hx
    change evSecPi ((Scheme.Modules.pullback q).obj L.obj) U
      ((dualAtBPi L q).app U (dl.pullbackIso.hom.app U d))
      (lin.pullbackIso.hom.app U x) = _
    rw [← hd]
    refine (hpre lin.pullbackIso.inv U (lin.pullbackIso.hom.app U x)
      ((dualAtBPi L a).app U d)).trans ?_
    rw [hx]
    rfl
  have hcat : ∀ {W : Scheme} (b : W ⟶ Y),
      ((Scheme.Modules.pullback b).obj L.obj ◁ dualAtBPi L b) ≫
          (ihom.ev ((Scheme.Modules.pullback b).obj L.obj)).app (𝟙_ W.Modules) =
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback b) L.obj L.dual.obj ≫
          (Scheme.Modules.pullback b).map (evSecMorph L) ≫
          (Scheme.Modules.pullbackObjUnitIso b).hom := by
    intro W b
    dsimp only [dualAtBPi, evSecMorph]
    simp only [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ihom.ev_naturality_assoc, ihom.ev_naturality,
      Functor.ihomComparison_ev_assoc, Functor.ihomComparison_ev,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, MonoidalCategory.id_tensorHom,
      Functor.map_comp]
    congr 1
    let F := Scheme.Modules.pullback b
    let c := (F.ihomComparison L.obj).app (𝟙_ Y.Modules)
    let u := (Scheme.Modules.pullbackObjUnitIso b).hom
    exact (MonoidalCategory.whiskerLeft_comp_assoc (F.obj L.obj) c
      ((ihom (F.obj L.obj)).map u) ((ihom.ev (F.obj L.obj)).app (𝟙_ W.Modules))).trans
      ((congrArg (fun k => (F.obj L.obj ◁ c) ≫ k)
        (ihom.ev_naturality (F.obj L.obj) u)).trans
        (Functor.ihomComparison_ev_assoc F L.obj (𝟙_ Y.Modules) u))
  have hsec : ∀ (U : Y.Opens) (d : Γ(L.dual.obj, U)) (x : Γ(L.obj, U)),
      (evSecMorph L).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj L.dual.obj (x ⊗ₜ d)) =
      pairSecYPi L U d x := by
    intro U d x
    have hn := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural_right (Scheme.Modules.sectionsFunctor U) L.obj
        (eqToHom (InvertibleSheaf.dual_obj L))) (x ⊗ₜ d)
    simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
      Scheme.Modules.sectionsFunctor_map] at hn
    change ((ihom.ev L.obj).app (𝟙_ Y.Modules)).app U
      (((𝟙 L.obj ⊗ₘ eqToHom (InvertibleSheaf.dual_obj L)) :
        L.obj ⊗ L.dual.obj ⟶ L.obj ⊗ (ihom L.obj).obj (𝟙_ Y.Modules)).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj L.dual.obj (x ⊗ₜ d))) = _
    rw [MonoidalCategory.id_tensorHom]
    exact congrArg (((ihom.ev L.obj).app (𝟙_ Y.Modules)).app U) hn.symm
  have hpull : ∀ {W : Scheme} (b : W ⟶ Y) (U : Y.Opens) (V : W.Opens)
      (hV : V ≤ b ⁻¹ᵁ U) (d : Γ(L.dual.obj, U)) (x : Γ(L.obj, U)),
      pairSecBPi L b V (b.pullbackSectionsLE L.dual.obj U V hV d)
        (b.pullbackSectionsLE L.obj U V hV x) = b.appLE U V hV (pairSecYPi L U d x) := by
    intro W b U V hV d x
    let F := Scheme.Modules.pullback b
    let e := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj L.dual.obj (x ⊗ₜ d)
    let z := b.pullbackSectionsLE (L.obj ⊗ L.dual.obj) U V hV e
    let bx := b.pullbackSectionsLE L.obj U V hV x
    let bd := b.pullbackSectionsLE L.dual.obj U V hV d
    let m := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) (F.obj L.obj)
      (F.obj L.dual.obj) (bx ⊗ₜ bd)
    have hdelta : (Functor.OplaxMonoidal.δ F L.obj L.dual.obj).app V z = m :=
      pullbackSectionsLE_delta_tmul b L.obj L.dual.obj U V hV x d
    have hmu : (Functor.LaxMonoidal.μ F L.obj L.dual.obj).app V m = z := by
      have hc := congrArg (fun f => f.app V z) (Functor.Monoidal.δ_μ F L.obj L.dual.obj)
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
        ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hc
      exact (congrArg ((Functor.LaxMonoidal.μ F L.obj L.dual.obj).app V) hdelta.symm).trans hc
    have hnat : (F.map (evSecMorph L)).app V z =
        b.pullbackSectionsLE (𝟙_ Y.Modules) U V hV (pairSecYPi L U d x) := by
      rw [← hsec U d x]
      exact b.pullbackSectionsLE_naturality (L.obj ⊗ L.dual.obj) U V hV (evSecMorph L) e
    have hleft : pairSecBPi L b V bd bx =
        (((F.obj L.obj ◁ dualAtBPi L b) ≫
          (ihom.ev (F.obj L.obj)).app (𝟙_ W.Modules)).app V) m := by
      have hn := ConcreteCategory.congr_hom
        (Functor.LaxMonoidal.μ_natural_right (Scheme.Modules.sectionsFunctor V) (F.obj L.obj)
          (dualAtBPi L b)) (bx ⊗ₜ bd)
      simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        Scheme.Modules.sectionsFunctor_map] at hn
      change _ = ((ihom.ev (F.obj L.obj)).app (𝟙_ W.Modules)).app V
        ((F.obj L.obj ◁ dualAtBPi L b).app V m)
      exact congrArg (((ihom.ev (F.obj L.obj)).app (𝟙_ W.Modules)).app V) hn
    have hmid := congrArg (fun f => f.app V m) (hcat b)
    have hlast : ((Functor.LaxMonoidal.μ F L.obj L.dual.obj ≫ F.map (evSecMorph L) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom).app V) m =
        b.appLE U V hV (pairSecYPi L U d x) := by
      change (Scheme.Modules.pullbackObjUnitIso b).hom.app V
        ((F.map (evSecMorph L)).app V ((Functor.LaxMonoidal.μ F L.obj L.dual.obj).app V m)) = _
      rw [hmu, hnat]
      exact pullbackObjUnitIso_pullbackSectionsLE b U V hV _
    exact hleft.trans (hmid.trans hlast)
  have hbasis : ∀ {W : Scheme} (b : W ⟶ Y) (N : InvertibleSheaf Y)
      (U : Y.Opens) (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) PUnit ≅ N.obj.over U)
      (V : W.Opens) (hV : V ≤ b ⁻¹ᵁ U) (s : Γ((Scheme.Modules.pullback b).obj N.obj, V)),
      ∃ r : Γ(W, V), s = r • b.pullbackSectionsLE N.obj U V hV
        (Scheme.Modules.trivializationGenerator N.obj e) := by
    intro W b N U e V hV s
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N.obj := N.property
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W
        ((Scheme.Modules.pullback b).obj N.obj) := ((InvertibleSheaf.pullback b).obj N).property
    let gen := b.pullbackSectionsLE N.obj U V hV (Scheme.Modules.trivializationGenerator N.obj e)
    have hgen : V ≤ ((Scheme.Modules.pullback b).obj N.obj).nonvanishingLocus gen := by
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact le_inf le_rfl hV
    obtain ⟨e', he'⟩ := exists_trivialization_generator_eq _ gen hgen
    refine ⟨Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback b).obj N.obj)
      e' (𝟙 V) s, ?_⟩
    have hc := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      ((Scheme.Modules.pullback b).obj N.obj) e' (𝟙 V) s
    have hid : ((Scheme.Modules.pullback b).obj N.obj).presheaf.map (𝟙 (Opposite.op V)) gen = gen := by
      have h := congrArg (fun f => f gen)
        (((Scheme.Modules.pullback b).obj N.obj).presheaf.map_id (Opposite.op V))
      exact h
    rw [he', op_id, hid] at hc
    exact hc
  obtain ⟨hzL, hliftL⟩ := aL.lift_eq t y v
  obtain ⟨hzD, hliftD⟩ := aD.lift_eq t y w
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesD := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj
  let coreL := topologicalLineBundleOnPoints (Over.mk pY) L.obj framesL
  let coreD := topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj framesD
  let tPoint : ComplexPoint T := toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
  let z : ComplexPoint (T ⊗ Over.mk pY) := CartesianMonoidalCategory.lift tPoint y
  let iL := coreL.indexAt y
  let jL := coreL.indexAt (t • y)
  let iD := coreD.indexAt y
  let jD := coreD.indexAt (t • y)
  let UL := q ⁻¹ᵁ framesL.X iL ⊓ a ⁻¹ᵁ framesL.X jL
  let UD := q ⁻¹ᵁ framesD.X iD ⊓ a ⁻¹ᵁ framesD.X jD
  let U := UL ⊓ UD
  change (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ UL at hzL
  change (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ UD at hzD
  have hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ U := le_inf hzL hzD
  have hqL : U ≤ q ⁻¹ᵁ framesL.X iL := le_trans inf_le_left inf_le_left
  have haL : U ≤ a ⁻¹ᵁ framesL.X jL := le_trans inf_le_left inf_le_right
  have hqD : U ≤ q ⁻¹ᵁ framesD.X iD := le_trans inf_le_right inf_le_left
  have haD : U ≤ a ⁻¹ᵁ framesD.X jD := le_trans inf_le_right inf_le_right
  let sqL := q.pullbackSectionsLE L.obj (framesL.X iL) U hqL
    (Scheme.Modules.trivializationGenerator L.obj (framesL.iso iL))
  let saL := a.pullbackSectionsLE L.obj (framesL.X jL) U haL
    (Scheme.Modules.trivializationGenerator L.obj (framesL.iso jL))
  let sqD := q.pullbackSectionsLE L.dual.obj (framesD.X iD) U hqD
    (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso iD))
  let saD := a.pullbackSectionsLE L.dual.obj (framesD.X jD) U haD
    (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso jD))
  obtain ⟨rL, hrL⟩ := hbasis q L (framesL.X iL) (framesL.iso iL) U hqL
    (lin.pullbackIso.hom.app U saL)
  obtain ⟨rD, hrD⟩ := hbasis q L.dual (framesD.X iD) (framesD.iso iD) U hqD
    (dl.pullbackIso.hom.app U saD)
  have hpair := htransport U saD saL
  change pairSecBPi L q U (dl.pullbackIso.hom.app U saD)
    (lin.pullbackIso.hom.app U saL) = pairSecBPi L a U saD saL at hpair
  rw [hrD, hrL, pairSecBPi_smul_left, pairSecBPi_smul_right, smul_smul] at hpair
  have hqpair : pairSecBPi L q U sqD sqL =
      q.appLE (framesD.X iD ⊓ framesL.X iL) U (le_inf hqD hqL)
        (pairUnitSectionPi pY L iD iL) := by
    have hev := dualAnalytificationPairing_evaluation pY L iD iL
    dsimp only at hev
    rw [pairUnitSectionPi, hev]
    have h := hpull q (framesD.X iD ⊓ framesL.X iL) U (le_inf hqD hqL)
      (L.dual.obj.presheaf.map (infLELeft _ _).op
        (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso iD)))
      (L.obj.presheaf.map (infLERight _ _).op
        (Scheme.Modules.trivializationGenerator L.obj (framesL.iso iL)))
    rw [q.pullbackSectionsLE_map L.dual.obj (framesD.X iD) U hqD
        (infLELeft _ _) (le_inf hqD hqL),
      q.pullbackSectionsLE_map L.obj (framesL.X iL) U hqL
        (infLERight _ _) (le_inf hqD hqL)] at h
    exact h
  have hapair : pairSecBPi L a U saD saL =
      a.appLE (framesD.X jD ⊓ framesL.X jL) U (le_inf haD haL)
        (pairUnitSectionPi pY L jD jL) := by
    have hev := dualAnalytificationPairing_evaluation pY L jD jL
    dsimp only at hev
    rw [pairUnitSectionPi, hev]
    have h := hpull a (framesD.X jD ⊓ framesL.X jL) U (le_inf haD haL)
      (L.dual.obj.presheaf.map (infLELeft _ _).op
        (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso jD)))
      (L.obj.presheaf.map (infLERight _ _).op
        (Scheme.Modules.trivializationGenerator L.obj (framesL.iso jL)))
    rw [a.pullbackSectionsLE_map L.dual.obj (framesD.X jD) U haD
        (infLELeft _ _) (le_inf haD haL),
      a.pullbackSectionsLE_map L.obj (framesL.X jL) U haL
        (infLERight _ _) (le_inf haD haL)] at h
    exact h
  rw [hqpair, hapair] at hpair
  have hzU : z ∈ Point.overOpen U := by
    change z.left (IsLocalRing.closedPoint ℂ) ∈ U
    exact hz (by trivial)
  have hvalue : ∀ (f : T ⊗ Over.mk pY ⟶ Over.mk pY) (V : Y.Opens)
      (hU : U ≤ f.left ⁻¹ᵁ V) (s : Γ(Y, V)),
      Point.evaluate U (f.left.appLE V U hU s) z = Point.evaluate V s (Point.map f z) := by
    intro f V hU s
    change Point.evaluate U
      (((T ⊗ Over.mk pY).left.presheaf.map (homOfLE hU).op) (f.left.app V s)) z = _
    exact (Point.evaluate_res hU (f.left.app V s) z hzU).symm.trans
      (Point.evaluate_map f V s z).symm
  have hqmap : Point.map (snd T (Over.mk pY)) z = y := by
    change z ≫ snd T (Over.mk pY) = y
    exact CartesianMonoidalCategory.lift_snd tPoint y
  have hamap : Point.map (ModObj.smul (M := T) (X := Over.mk pY)) z = t • y := by
    let g : 𝟙_ (Over S) ⟶ T := ClosedPointAction.pointsEquiv.symm t
    have hu : toUnit (Over.mk (𝟙 S)) = 𝟙 (𝟙_ (Over S)) := Subsingleton.elim _ _
    have ht : toUnit (Over.mk (𝟙 S)) ≫ g = g :=
      (congrArg (fun f : 𝟙_ (Over S) ⟶ 𝟙_ (Over S) => f ≫ g) hu).trans
        (Category.id_comp g)
    have ha : CartesianMonoidalCategory.lift g y ≫
        (ModObj.smul (M := T) (X := Over.mk pY)) = t • y :=
      (CategoryTheory.Hom.smul_def (𝟙_ (Over S)) g y).symm
    change CartesianMonoidalCategory.lift (toUnit (Over.mk (𝟙 S)) ≫ g) y ≫
      (ModObj.smul (M := T) (X := Over.mk pY)) = t • y
    exact (congrArg (fun k : ComplexPoint T =>
      CartesianMonoidalCategory.lift k y ≫ (ModObj.smul (M := T) (X := Over.mk pY))) ht).trans ha
  have hpairEval :
      (Point.evaluate U rD z * Point.evaluate U rL z) * pairEvalFunPi pY L y =
        pairEvalFunPi pY L (t • y) := by
    let qSection : Γ((T ⊗ Over.mk pY).left, U) :=
      q.appLE (framesD.X iD ⊓ framesL.X iL) U (le_inf hqD hqL) (pairUnitSectionPi pY L iD iL)
    let aSection : Γ((T ⊗ Over.mk pY).left, U) :=
      a.appLE (framesD.X jD ⊓ framesL.X jL) U (le_inf haD haL) (pairUnitSectionPi pY L jD jL)
    have hqval : Point.evaluate U qSection z = pairEvalFunPi pY L y :=
      (hvalue (snd T (Over.mk pY)) (framesD.X iD ⊓ framesL.X iL) (le_inf hqD hqL) (pairUnitSectionPi pY L iD iL)).trans
        (congrArg (fun w : ComplexPoint (Over.mk pY) =>
          Point.evaluate (framesD.X iD ⊓ framesL.X iL) (pairUnitSectionPi pY L iD iL) w) hqmap)
    have haval : Point.evaluate U aSection z = pairEvalFunPi pY L (t • y) :=
      (hvalue (ModObj.smul (M := T) (X := Over.mk pY)) (framesD.X jD ⊓ framesL.X jL) (le_inf haD haL)
        (pairUnitSectionPi pY L jD jL)).trans
        (congrArg (fun w : ComplexPoint (Over.mk pY) =>
          Point.evaluate (framesD.X jD ⊓ framesL.X jL) (pairUnitSectionPi pY L jD jL) w) hamap)
    have hm : Point.evaluate U (rD * rL) z = Point.evaluate U rD z * Point.evaluate U rL z :=
      evaluate_smul ((T ⊗ Over.mk pY).hom) U rD rL z hzU
    have hsm : Point.evaluate U ((rD * rL) • qSection) z =
        Point.evaluate U (rD * rL) z * Point.evaluate U qSection z :=
      evaluate_smul ((T ⊗ Over.mk pY).hom) U (rD * rL) qSection z hzU
    have hp : (rD * rL) • qSection = aSection := hpair
    exact (congrArg₂ (fun x y : ℂ => x * y) hm.symm hqval.symm).trans
      (hsm.symm.trans ((congrArg (fun s : Γ((T ⊗ Over.mk pY).left, U) =>
        Point.evaluate U s z) hp).trans haval))

  let srcL0 := q.pullbackSectionsLE L.obj (framesL.X iL) UL inf_le_left
    (Scheme.Modules.trivializationGenerator L.obj (framesL.iso iL))
  let tgtL0 := a.pullbackSectionsLE L.obj (framesL.X jL) UL inf_le_right
    (Scheme.Modules.trivializationGenerator L.obj (framesL.iso jL))
  let srcD0 := q.pullbackSectionsLE L.dual.obj (framesD.X iD) UD inf_le_left
    (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso iD))
  let tgtD0 := a.pullbackSectionsLE L.dual.obj (framesD.X jD) UD inf_le_right
    (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso jD))
  have hsrcL : ((Scheme.Modules.pullback q).obj L.obj).presheaf.map (homOfLE inf_le_left).op srcL0 = sqL :=
    q.presheaf_map_pullbackSectionsLE L.obj (framesL.X iL) UL inf_le_left
      (homOfLE inf_le_left) (Scheme.Modules.trivializationGenerator L.obj (framesL.iso iL))
  have htgtL : ((Scheme.Modules.pullback a).obj L.obj).presheaf.map (homOfLE inf_le_left).op tgtL0 = saL :=
    a.presheaf_map_pullbackSectionsLE L.obj (framesL.X jL) UL inf_le_right
      (homOfLE inf_le_left) (Scheme.Modules.trivializationGenerator L.obj (framesL.iso jL))
  have hsrcD : ((Scheme.Modules.pullback q).obj L.dual.obj).presheaf.map (homOfLE inf_le_right).op srcD0 = sqD :=
    q.presheaf_map_pullbackSectionsLE L.dual.obj (framesD.X iD) UD inf_le_left
      (homOfLE inf_le_right) (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso iD))
  have htgtD : ((Scheme.Modules.pullback a).obj L.dual.obj).presheaf.map (homOfLE inf_le_right).op tgtD0 = saD :=
    a.presheaf_map_pullbackSectionsLE L.dual.obj (framesD.X jD) UD inf_le_right
      (homOfLE inf_le_right) (Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso jD))
  have hlinL : ((Scheme.Modules.pullback q).obj L.obj).presheaf.map (homOfLE inf_le_left).op
      (lin.pullbackIso.hom.app UL tgtL0) = lin.pullbackIso.hom.app U saL := by
    rw [← htgtL]
    exact (PresheafOfModules.naturality_apply lin.pullbackIso.hom.val (homOfLE inf_le_left).op tgtL0).symm
  have hlinD : ((Scheme.Modules.pullback q).obj L.dual.obj).presheaf.map (homOfLE inf_le_right).op
      (dl.pullbackIso.hom.app UD tgtD0) = dl.pullbackIso.hom.app U saD := by
    rw [← htgtD]
    exact (PresheafOfModules.naturality_apply dl.pullbackIso.hom.val (homOfLE inf_le_right).op tgtD0).symm

  have hpoint (r : Γ((T ⊗ Over.mk pY).left, U)) :
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appLE U ⊤ hz r) = Point.evaluate U r z := by
    let idp : ComplexPoint (Over.mk (𝟙 S)) := 𝟙 _
    have hmap := Point.evaluate_map z U r idp
    have hid : Point.map z idp = z := Category.id_comp z
    have hres := Point.evaluate_res hz (z.left.app U r) idp (by trivial)
    have htop := ComplexPoint.evaluate_top_eq_appTop (z.left.appLE U ⊤ hz r) idp
    have he : Point.evaluate ⊤ (z.left.appLE U ⊤ hz r) idp =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appLE U ⊤ hz r) := by
      simpa only [idp, Over.id_left, Scheme.Hom.id_appTop, ConcreteCategory.id_apply] using htop
    change Point.evaluate (z.left ⁻¹ᵁ U) (z.left.app U r) idp =
      Point.evaluate ⊤ (z.left.appLE U ⊤ hz r) idp at hres
    exact ((congrArg (fun p : ComplexPoint (T ⊗ Over.mk pY) => Point.evaluate U r p) hid).symm.trans
      (hmap.trans (hres.trans he))).symm
  have hpbSrcL := z.left.pullbackSectionsLE_map ((Scheme.Modules.pullback q).obj L.obj)
    UL ⊤ hzL (homOfLE inf_le_left) hz srcL0
  have hpbTgtL := z.left.pullbackSectionsLE_map ((Scheme.Modules.pullback q).obj L.obj)
    UL ⊤ hzL (homOfLE inf_le_left) hz (lin.pullbackIso.hom.app UL tgtL0)
  rw [hsrcL] at hpbSrcL
  rw [hlinL] at hpbTgtL
  have hpbSrcD := z.left.pullbackSectionsLE_map ((Scheme.Modules.pullback q).obj L.dual.obj)
    UD ⊤ hzD (homOfLE inf_le_right) hz srcD0
  have hpbTgtD := z.left.pullbackSectionsLE_map ((Scheme.Modules.pullback q).obj L.dual.obj)
    UD ⊤ hzD (homOfLE inf_le_right) hz (dl.pullbackIso.hom.app UD tgtD0)
  rw [hsrcD] at hpbSrcD
  rw [hlinD] at hpbTgtD
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (aL.lift t y v : ℂ)) •
    z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) UL ⊤ hzL
      (lin.pullbackIso.hom.app UL tgtL0) =
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (v : ℂ)) •
      z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) UL ⊤ hzL srcL0 at hliftL
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (aD.lift t y w : ℂ)) •
    z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.dual.obj) UD ⊤ hzD
      (dl.pullbackIso.hom.app UD tgtD0) =
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (w : ℂ)) •
      z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.dual.obj) UD ⊤ hzD srcD0 at hliftD
  have hL : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (aL.lift t y v : ℂ)) •
    z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) U ⊤ hz
      (lin.pullbackIso.hom.app U saL) =
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (v : ℂ)) •
      z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) U ⊤ hz sqL :=
    (congrArg (fun x => ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
      (aL.lift t y v : ℂ)) • x) hpbTgtL).trans
      (hliftL.trans (congrArg (fun x => ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        (v : ℂ)) • x) hpbSrcL.symm))
  have hD : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (aD.lift t y w : ℂ)) •
    z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.dual.obj) U ⊤ hz
      (dl.pullbackIso.hom.app U saD) =
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (w : ℂ)) •
      z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.dual.obj) U ⊤ hz sqD :=
    (congrArg (fun x => ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
      (aD.lift t y w : ℂ)) • x) hpbTgtD).trans
      (hliftD.trans (congrArg (fun x => ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        (w : ℂ)) • x) hpbSrcD.symm))
  have hcancel (N : InvertibleSheaf (T ⊗ Over.mk pY).left) :
      letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ N.obj := N.property
      ∀ (s d : Γ(N.obj, U)) (r : Γ((T ⊗ Over.mk pY).left, U)) (α β : ℂ),
      U ≤ N.obj.nonvanishingLocus s → d = r • s →
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom α) •
          z.left.pullbackSectionsLE N.obj U ⊤ hz d =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom β) •
          z.left.pullbackSectionsLE N.obj U ⊤ hz s →
      α * Point.evaluate U r z = β := by
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ N.obj := N.property
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
        ((Scheme.Modules.pullback z.left).obj N.obj) := ((InvertibleSheaf.pullback z.left).obj N).property
    intro s d r α β hs hd hl
    have hnonv : (⊤ : (S).Opens) ≤ ((Scheme.Modules.pullback z.left).obj N.obj).nonvanishingLocus
        (z.left.pullbackSectionsLE N.obj U ⊤ hz s) := by
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
      exact le_inf le_rfl (le_trans hz (Set.preimage_mono hs))
    have hinj := Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnonv
    have hm := (z.left.pullbackSectionsLE N.obj U ⊤ hz).map_smulₛₗ r s
    rw [hd, hm, smul_smul] at hl
    have heq := hinj hl
    have hv := congrArg (fun c : Γ(S, ⊤) => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom c) heq
    simpa only [map_mul, Iso.inv_hom_id_apply, hpoint] using hv
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ ((Scheme.Modules.pullback q).obj L.obj) :=
    ((InvertibleSheaf.pullback q).obj L).property
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ ((Scheme.Modules.pullback q).obj L.dual.obj) :=
    ((InvertibleSheaf.pullback q).obj L.dual).property
  have hnonvL : U ≤ ((Scheme.Modules.pullback q).obj L.obj).nonvanishingLocus sqL := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl hqL
  have hnonvD : U ≤ ((Scheme.Modules.pullback q).obj L.dual.obj).nonvanishingLocus sqD := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl hqD
  let vLift : ℂ := aL.lift t y v
  let wLift : ℂ := aD.lift t y w
  let vScalar : ℂ := v
  let wScalar : ℂ := w
  have hcL : vLift * Point.evaluate U rL z = vScalar :=
    hcancel ((InvertibleSheaf.pullback q).obj L) sqL (lin.pullbackIso.hom.app U saL)
      rL vLift vScalar hnonvL hrL hL
  have hcD : wLift * Point.evaluate U rD z = wScalar :=
    hcancel ((InvertibleSheaf.pullback q).obj L.dual) sqD (dl.pullbackIso.hom.app U saD)
      rD wLift wScalar hnonvD hrD hD
  have hap : ∀ (y' : ComplexPoint (Over.mk pY))
      (v' : (topologicalLineBundleOnPoints (Over.mk pY) L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber y')
      (w' : (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj)).Fiber y'),
      pairFunPi pY L y' v' w' =
        (show ℂ from v') * (show ℂ from w') * pairEvalFunPi pY L y' := by
    intro y' v' w'
    change dualAnalytificationIso (Over.mk pY) L y' w' v' = _
    have h := dualPullbackEvaluation_geometric_section_dual_iso_apply
      (Over.mk pY) L y' (show ℂ from w') (show ℂ from v')
    have hD := congrArg (fun c => c.indexAt y') (generalAnalyticLineBundle_eq (Over.mk pY) L.dual)
    have hL := congrArg (fun c => c.indexAt y') (generalAnalyticLineBundle_eq (Over.mk pY) L)
    erw [h]
    rw [hD, hL]
    change _ * _ * _ = _ * _ * Point.evaluate _ (dualAnalytificationPairing _ _ _ _) _
    ring
  rw [hap, hap]
  change vLift * wLift * pairEvalFunPi pY L (t • y) =
    vScalar * wScalar * pairEvalFunPi pY L y
  rw [← hpairEval]
  calc
    vLift * wLift * ((Point.evaluate U rD z * Point.evaluate U rL z) * pairEvalFunPi pY L y) =
      (vLift * Point.evaluate U rL z) * (wLift * Point.evaluate U rD z) *
        pairEvalFunPi pY L y := by ring
    _ = vScalar * wScalar * pairEvalFunPi pY L y := by rw [hcL, hcD]

/-- For an invertible sheaf `L` with linearization `lin` and a linearization `dl` of `L.dual`
satisfying the evaluation comparison equation, any analytic realizations of `lin` and `dl`
have opposite equivariant first Chern classes: `c₁ᵀ(L.dual) = -c₁ᵀ(L)`. -/
@[blueprint "analytic_dual_chern_neg"]
theorem analyticDualChern_neg
    {Y : Scheme} (pY : Y ⟶ S) [ModObj T (Over.mk pY)]
    (L : InvertibleSheaf Y)
    (lin : CoherentLinearizationGeneral pY L.obj)
    (dl : CoherentLinearizationGeneral pY L.dual.obj)
    (hdual :
      let a := (ModObj.smul (M := T) (X := Over.mk pY)).left
      let q := (snd T (Over.mk pY)).left
      let unit := 𝟙_ ((Over.forget S).obj (T ⊗ Over.mk pY)).Modules
      let dualAt (b : (Over.forget S).obj (T ⊗ Over.mk pY) ⟶ Y) :=
        (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
          ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ Y.Modules) ≫
          (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
            (Scheme.Modules.pullbackObjUnitIso b).hom
      dualAt a ≫ (MonoidalClosed.pre lin.pullbackIso.inv).app unit =
        dl.pullbackIso.hom ≫ dualAt q)
    (aL : AnalyticLineLinearization pY _ L lin)
    (aD : AnalyticLineLinearization pY _ L.dual dl) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (Over.mk pY)
    equivariantFirstChernClass (ComplexPoint (Over.mk pY))
        (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
        aD.lift aD.lift_one aD.lift_mul aD.lift_continuous =
      -equivariantFirstChernClass (ComplexPoint (Over.mk pY))
        (topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
        aL.lift aL.lift_one aL.lift_mul aL.lift_continuous := by
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (Over.mk pY)
  show equivariantFirstChernClass (ComplexPoint (Over.mk pY))
        (topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
        aD.lift aD.lift_one aD.lift_mul aD.lift_continuous =
      -equivariantFirstChernClass (ComplexPoint (Over.mk pY))
        (topologicalLineBundleOnPoints (Over.mk pY) L.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
        aL.lift aL.lift_one aL.lift_mul aL.lift_continuous
  -- Frames and bundles.
  let framesL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let framesD := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj
  let coreL := topologicalLineBundleOnPoints (Over.mk pY) L.obj framesL
  let coreD := topologicalLineBundleOnPoints (Over.mk pY) L.dual.obj framesD
  let aM : (Over.forget S).obj (T ⊗ Over.mk pY) ⟶ Y :=
    (ModObj.smul (M := T) (X := Over.mk pY)).left
  let qM : (Over.forget S).obj (T ⊗ Over.mk pY) ⟶ Y := (snd T (Over.mk pY)).left
  -- The evaluation pairing of sections via `ihom.ev`.
  let pairSecY : ∀ (U : Y.Opens), Γ(L.dual.obj, U) → Γ(L.obj, U) → Γ(Y, U) :=
    pairSecYPi L
  let pairSecB : ∀ {W : Scheme} (b : W ⟶ Y) (U : W.Opens),
      Γ((Scheme.Modules.pullback b).obj L.dual.obj, U) →
      Γ((Scheme.Modules.pullback b).obj L.obj, U) → Γ(W, U) :=
    pairSecBPi L

  let genD : ∀ i : framesD.I, Γ(L.dual.obj, framesD.X i) :=
    fun i => Scheme.Modules.trivializationGenerator L.dual.obj (framesD.iso i)
  let genL : ∀ k : framesL.I, Γ(L.obj, framesL.X k) :=
    fun k => Scheme.Modules.trivializationGenerator L.obj (framesL.iso k)
  let uSec : ∀ (i : framesD.I) (k : framesL.I), Γ(Y, framesD.X i ⊓ framesL.X k) :=
    pairUnitSectionPi pY L
  let eFun : ComplexPoint (Over.mk pY) → ℂ := pairEvalFunPi pY L
  let pairFun : ∀ y : ComplexPoint (Over.mk pY),
      coreL.Fiber y →L[ℂ] coreD.Fiber y →L[ℂ] ℂ :=
    pairFunPi pY L
  have hpairFun_apply : ∀ (y : ComplexPoint (Over.mk pY)) (v : coreL.Fiber y)
      (w : coreD.Fiber y), pairFun y v w =
        (show ℂ from v) * (show ℂ from w) * eFun y := by
    intro y v w
    have hap : pairFunPi pY L y v w =
        (show ℂ from v) * (show ℂ from w) * pairEvalFunPi pY L y := by
      change dualAnalytificationIso (Over.mk pY) L y w v = _
      have h := dualPullbackEvaluation_geometric_section_dual_iso_apply
        (Over.mk pY) L y (show ℂ from w) (show ℂ from v)
      have hD := congrArg (fun c => c.indexAt y) (generalAnalyticLineBundle_eq (Over.mk pY) L.dual)
      have hL := congrArg (fun c => c.indexAt y) (generalAnalyticLineBundle_eq (Over.mk pY) L)
      erw [h]
      rw [hD, hL]
      change _ * _ * _ = _ * _ * Point.evaluate _ (dualAnalytificationPairing _ _ _ _) _
      ring
    exact hap

  -- Linearity and restriction for the section evaluation pairing.
  have evSecPi_smul_left : ∀ {W : Scheme} (M : W.Modules) (U : W.Opens) (a : Γ(W, U))
      (sD : Γ((ihom M).obj (𝟙_ W.Modules), U)) (sL : Γ(M, U)),
      evSecPi M U (a • sD) sL = a • evSecPi M U sD sL := by
    intro W M U a sD sL
    exact evSecPi_smul_left M U a sD sL
  have evSecPi_smul_right : ∀ {W : Scheme} (M : W.Modules) (U : W.Opens) (a : Γ(W, U))
      (sD : Γ((ihom M).obj (𝟙_ W.Modules), U)) (sL : Γ(M, U)),
      evSecPi M U sD (a • sL) = a • evSecPi M U sD sL := by
    intro W M U a sD sL
    exact evSecPi_smul_right M U a sD sL
  have evSecPi_map : ∀ {W : Scheme} (M : W.Modules) {U V : W.Opens} (h : V ≤ U)
      (sD : Γ((ihom M).obj (𝟙_ W.Modules), U)) (sL : Γ(M, U)),
      W.presheaf.map (homOfLE h).op (evSecPi M U sD sL) =
        evSecPi M V (((ihom M).obj (𝟙_ W.Modules)).presheaf.map (homOfLE h).op sD)
          (M.presheaf.map (homOfLE h).op sL) := by
    intro W M U V h sD sL
    exact evSecPi_map M h sD sL
  -- Derived linearity/restriction for `pairSecY` and `pairSecB`.
  have hpairSecY_smul_left : ∀ (U : Y.Opens) (a : Γ(Y, U)) (sD : Γ(L.dual.obj, U))
      (sL : Γ(L.obj, U)), pairSecY U (a • sD) sL = a • pairSecY U sD sL := by
    intro U a sD sL
    exact pairSecYPi_smul_left L U a sD sL
  have hpairSecY_smul_right : ∀ (U : Y.Opens) (a : Γ(Y, U)) (sD : Γ(L.dual.obj, U))
      (sL : Γ(L.obj, U)), pairSecY U sD (a • sL) = a • pairSecY U sD sL := by
    intro U a sD sL
    exact pairSecYPi_smul_right L U a sD sL
  have hpairSecY_map : ∀ {U V : Y.Opens} (h : V ≤ U) (sD : Γ(L.dual.obj, U))
      (sL : Γ(L.obj, U)), Y.presheaf.map (homOfLE h).op (pairSecY U sD sL) =
      pairSecY V (L.dual.obj.presheaf.map (homOfLE h).op sD)
        (L.obj.presheaf.map (homOfLE h).op sL) := by
    intro U V h sD sL
    exact pairSecYPi_map L h sD sL
  have hpairSecB_smul_left : ∀ {W : Scheme} (b : W ⟶ Y) (U : W.Opens) (a : Γ(W, U))
      (sD : Γ((Scheme.Modules.pullback b).obj L.dual.obj, U))
      (sL : Γ((Scheme.Modules.pullback b).obj L.obj, U)),
      pairSecB b U (a • sD) sL = a • pairSecB b U sD sL := by
    intro W b U a sD sL
    exact pairSecBPi_smul_left L b U a sD sL

  have hpairSecB_smul_right : ∀ {W : Scheme} (b : W ⟶ Y) (U : W.Opens) (a : Γ(W, U))
      (sD : Γ((Scheme.Modules.pullback b).obj L.dual.obj, U))
      (sL : Γ((Scheme.Modules.pullback b).obj L.obj, U)),
      pairSecB b U sD (a • sL) = a • pairSecB b U sD sL := by
    intro W b U a sD sL
    exact pairSecBPi_smul_right L b U a sD sL

  have hpairSecB_map : ∀ {W : Scheme} (b : W ⟶ Y) {U V : W.Opens} (h : V ≤ U)
      (sD : Γ((Scheme.Modules.pullback b).obj L.dual.obj, U))
      (sL : Γ((Scheme.Modules.pullback b).obj L.obj, U)),
      W.presheaf.map (homOfLE h).op (pairSecB b U sD sL) =
      pairSecB b V (((Scheme.Modules.pullback b).obj L.dual.obj).presheaf.map (homOfLE h).op sD)
        (((Scheme.Modules.pullback b).obj L.obj).presheaf.map (homOfLE h).op sL) := by
    intro W b U V h sD sL
    exact pairSecBPi_map L b h sD sL

  -- Evaluation of unit sections and of scalar multiples at a complex point.
  have heval_unit_ne : ∀ (U : Y.Opens) (s : Γ(Y, U)), IsUnit s →
      ∀ y : ComplexPoint (Over.mk pY), y ∈ Point.overOpen U →
      Point.evaluate U s y ≠ 0 := by
    intro U s hs y hy
    exact evaluate_isUnit_ne_zero pY U s hs y hy

  have heval_smul : ∀ (U : Y.Opens) (a b : Γ(Y, U))
      (y : ComplexPoint (Over.mk pY)) (hy : y ∈ Point.overOpen U),
      Point.evaluate U (a • b) y = Point.evaluate U a y * Point.evaluate U b y := by
    intro U a b y hy
    exact evaluate_smul pY U a b y hy

  -- The overlap unit section evaluates nonzero at every point of the overlap.
  have heval_uSec_ne : ∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).I) (k : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I)
      (y : ComplexPoint (Over.mk pY)),
      y ∈ Point.overOpen ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X k) →
      Point.evaluate ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X k) (pairUnitSectionPi pY L i k) y ≠ 0 := by
    intro i k y hy
    have hz : y ∈ (generalAnalyticLineBundle (Over.mk pY) L.dual).baseSet i ∩
        (generalAnalyticLineBundle (Over.mk pY) L).baseSet k := by
      rw [generalAnalyticLineBundle_eq, generalAnalyticLineBundle_eq,
        topologicalLineBundleOnPoints_baseSet, topologicalLineBundleOnPoints_baseSet]
      exact hy
    exact dualAnalytificationPairing_nonvanishing (Over.mk pY) L i k y hz
  refine equivariantFirstChernClass_neg_of_perfectPairing _ _ aL.lift aL.lift_one
    aL.lift_mul aL.lift_continuous aD.lift aD.lift_one aD.lift_mul aD.lift_continuous
    pairFun ?_ ?_ ?_
  · exact pairFunPi_continuous pY L
  · intro t y v w
    exact pairFunPi_invariant pY L lin dl hdual aL aD t y v w
  · intro y v w hv hw
    rw [hpairFun_apply]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact hv
    · exact hw
    · exact heval_uSec_ne _ _ y ⟨coreD.mem_baseSet_at y, coreL.mem_baseSet_at y⟩

end HodgeAtoms
