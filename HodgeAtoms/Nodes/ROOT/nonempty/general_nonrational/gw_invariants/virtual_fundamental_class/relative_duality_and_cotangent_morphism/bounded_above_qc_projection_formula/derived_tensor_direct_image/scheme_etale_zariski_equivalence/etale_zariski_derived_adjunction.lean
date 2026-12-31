module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_exact_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.absolute_right_derived_of_k_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The derived adjunction of the canonical change-of-topology module functors. Pullback is
exact, so its total left derived functor is its degreewise action on the localization.
Direct image is derived on all unbounded cochain complexes using K-injective replacements. -/
@[blueprint "etale_zariski_derived_adjunction"]
def etaleZariskiDerivedAdjunction (X : Scheme.{u}) :
    Σ (L : DerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)) ⥤
        DerivedCategory (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor))),
      Σ (R : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)) ⥤
          DerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X))), L ⊣ R := by
  let A := etaleZariskiModuleAdjunction X
  let L := A.1
  let R := A.2.1
  let adj := A.2.2
  letI : PreservesFiniteLimits L := private_decl% (etaleZariskiExactPullback X)
  letI : PreservesColimitsOfSize.{0, 0} L := adj.leftAdjoint_preservesColimits
  letI : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L inferInstance
  letI : R.Additive := adj.right_adjoint_additive
  let c := ComplexShape.up ℤ
  let Y := (schemeStack X).toSchPseudofunctor
  let ZariskiModules := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)
  let EtaleModules := SheafOfModules.{u + 1} (structureSheaf Y)
  let WL := HomologicalComplex.quasiIso ZariskiModules c
  let WR := HomologicalComplex.quasiIso EtaleModules c
  let QL := DerivedCategory.Q (C := ZariskiModules)
  let QR := DerivedCategory.Q (C := EtaleModules)
  let Ld := L.mapDerivedCategory
  let T := R.mapHomologicalComplex c ⋙ QL
  let h := absoluteRightDerivedOfKInjective
    (B := DerivedCategory EtaleModules) R
    (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject Y)
      (etaleTopology Y) (structureSheaf Y) K)
  letI : T.HasRightDerivedFunctor WR := h.choose
  let Rd := T.totalRightDerived QR WR
  let β := T.totalRightDerivedUnit QR WR
  let α := L.mapDerivedCategoryFactors
  letI : Ld.IsLeftDerivedFunctor α.hom WL :=
    Functor.isLeftDerivedFunctor_of_inverts WL Ld α
  letI : (Ld ⋙ Rd).IsLeftDerivedFunctor
      ((Functor.associator QL Ld Rd).inv ≫ Functor.whiskerRight α.hom Rd) WL :=
    Functor.isLeftDerivedFunctor_of_inverts WL (Ld ⋙ Rd)
      ((Functor.associator QL Ld Rd).symm ≪≫ Functor.isoWhiskerRight α Rd)
  letI : (Rd ⋙ Ld).IsRightDerivedFunctor
      (Functor.whiskerRight β Ld ≫ (Functor.associator QR Rd Ld).hom) WR :=
    h.choose_spec Ld
  exact ⟨Ld, Rd, ((Adjunction.mapHomologicalComplex adj) c).derived WL WR α.hom β⟩

end HodgeAtoms.SchemeEtaleZariski
