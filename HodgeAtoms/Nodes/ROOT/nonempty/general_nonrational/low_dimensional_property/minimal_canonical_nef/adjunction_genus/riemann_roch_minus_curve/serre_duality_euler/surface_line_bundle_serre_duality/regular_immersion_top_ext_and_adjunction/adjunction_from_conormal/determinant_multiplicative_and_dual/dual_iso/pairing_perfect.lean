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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.pairing_perfect.local_pairing

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- A pairing `L ⊗ M ⟶ 𝒪` of sheaves of modules on a scheme which, on each open of a cover,
sends a pair of local generators of `L` and `M` to the unit section is perfect: its transpose
`M ⟶ Hom(L, 𝒪)` is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.pairing_perfect"]
theorem determinant_dual_pairing_perfect
    (Y : Scheme.{u}) (L M : Y.Modules) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    ∀ (ev : L ⊗ M ⟶ SheafOfModules.unit Y.ringCatSheaf)
      (I : Type u) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U →
      ∀ (θL : ∀ i, SheafOfModules.unit (Y.ringCatSheaf.over (U i)) ≅ L.over (U i))
        (θM : ∀ i, SheafOfModules.unit (Y.ringCatSheaf.over (U i)) ≅ M.over (U i)),
      (∀ i,
        letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over (U i))) :=
          TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over (U i))
        (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over (U i)))).inv ≫
            ((θM i).hom ⊗ₘ (θL i).hom) ≫
            (M.overTensorIso L (U i)).inv ≫
            (SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map ((β_ M L).hom ≫ ev) ≫
            (SheafOfModules.overUnitIso (R := Y.sheaf) (U i)).hom =
          𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over (U i)))) →
      IsIso (((ihom.adjunction L).homEquiv M (SheafOfModules.unit Y.ringCatSheaf)) ev) := by
  intro ev I U hU θL θM h
  let f := (ihom.adjunction L).homEquiv M (SheafOfModules.unit Y.ringCatSheaf) ev
  have hf : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map f) := by
    apply CategoryTheory.Sheaf.isIso_of_coversTop hU
    intro i
    have hfi : IsIso ((SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map f) :=
      determinant_dual_pairing_perfect_local Y L M ev (U i) (θL i) (θM i) (h i)
    change IsIso ((SheafOfModules.toSheaf (Y.ringCatSheaf.over (U i))).map
      ((SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map f))
    exact @Functor.map_isIso _ _ _ _ _ _
      (SheafOfModules.toSheaf (Y.ringCatSheaf.over (U i)))
      ((SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map f) hfi
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  let G := sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat
  have : (F ⋙ G).ReflectsIsomorphisms :=
    inferInstanceAs
      (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.toPresheaf _).ReflectsIsomorphisms
  have hreflect : F.ReflectsIsomorphisms := reflectsIsomorphisms_of_comp F G
  exact (@isIso_iff_of_reflects_iso _ _ _ _ _ _ f F hreflect).mp hf

end HodgeAtoms
