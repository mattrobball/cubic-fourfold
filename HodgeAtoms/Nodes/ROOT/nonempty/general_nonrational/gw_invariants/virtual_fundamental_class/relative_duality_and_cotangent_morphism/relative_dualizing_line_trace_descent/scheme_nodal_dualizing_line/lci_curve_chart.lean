module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- An étale chart over `C` with a regular embedding into a smooth `S`-scheme,
of virtual relative dimension one. -/
@[blueprint "lci_curve_chart"]
structure LCICurveChart {C S : Scheme.{u}} (f : C ⟶ S) where
  W : Scheme.{u}
  e : W ⟶ C
  etale : Etale e
  P : Scheme.{u}
  p : P ⟶ S
  d : ℕ
  positive : 1 ≤ d
  smooth : SmoothOfRelativeDimension d p
  i : W ⟶ P
  regular : HodgeAtoms.IsRegularClosedImmersion i
  comm : i ≫ p = e ≫ f
  conormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
    Nonempty
      (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ regular.1)).obj).over U)

/-- The smooth `S`-scheme of an lci curve chart is smooth over `S`. -/
instance {S C : Scheme.{u}} {f : C ⟶ S} (A : LCICurveChart f) : Smooth A.p := by
  have : SmoothOfRelativeDimension A.d A.p := A.smooth
  exact SmoothOfRelativeDimension.smooth A.d A.p

end HodgeAtoms
