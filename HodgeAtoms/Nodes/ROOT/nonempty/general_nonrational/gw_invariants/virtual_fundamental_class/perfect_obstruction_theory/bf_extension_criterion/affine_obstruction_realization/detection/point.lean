module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.conormal_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.section_pair_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

local notation "Φ(" f ", " U ", " T ")" =>
  inducedEtaleRingedToposMorphism (schemeStackMap f) (D(U)) (D(T))

/-- Test the particular coefficient map supplied by conormal base change
on global sections and detect degree-one classes with this very map. -/
theorem affine_conormal_evaluation_injective {T U : Scheme.{u}} (f : T ⟶ U)
    [IsAffineHom f] [IsAffine U]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (O(U)))) [L.IsLE 0]
    {M : SheafOfModules.{u + 1} (O(U))} {N : SheafOfModules.{u + 1} (O(T))}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (k : (modulePullback _ _ (Φ(f, U, T))).obj M ⟶ N)
    (hk : ∀ p : ((Φ(f, U, T)).geometric.L.obj
        ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U))))).obj.obj (op (I(T))),
      Function.Bijective (fun m : M.val.obj (op (I(U))) =>
        (k.val.app (op (I(T)))).hom (modulePullbackPointValue (Φ(f, U, T)) M p m))) :
    let φ := Φ(f, U, T)
    let P := ringedToposTotalLeftPullback _ _ φ
    Function.Injective (fun ξ : L ⟶ (DerivedCategory.singleFunctor _ (-1)).obj M =>
      P.map ξ ≫ ringedToposSinglePullbackComparison φ (-1) M ≫
        (DerivedCategory.singleFunctor _ (-1)).map k) := by
  refine fun ξ₁ ξ₂ hξ => ?_
  have := (modulePullback_moduleDirectImage_additive (schemeStackMap f) (D(U)) (D(T))).2
  have h : IsPullback f (𝟙 T) (𝟙 U) f :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨⟨s, hs⟩, hu⟩ := schemeChart_sectionPair_universal f
    (Scheme.Etale.mk (𝟙 U)) (Scheme.Etale.mk (𝟙 T)) f h
  exact ringedTopos_conormal_evaluation_injective_of_point (Φ(f, U, T)) L M N k
    (affineDirectImage_isIso_of_terminal f hM hN _)
    ((sectionPairsToEtaleInverseImage (D(U)) (D(T)) (schemeStackMap f) (I(U))).hom.app (op (I(T))) s)
    (evaluateDirectImageSection_sectionPair_bijective (schemeStackMap f) (D(U)) (D(T))
      (I(U)) (I(T)) s (hu s hs)
      ((SheafOfModules.toSheaf (O(T)) ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N))
    (hk _) hξ

end HodgeAtoms.Stack
