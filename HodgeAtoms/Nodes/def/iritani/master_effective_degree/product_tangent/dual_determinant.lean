module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.fixed_rank_determinant_short_exact_iso

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- For a short exact sequence of finite locally free sheaves, the determinant of the dual of the
middle term is the product of the determinants of the duals of the two outer terms. -/
theorem determinant_iso_of_dual_shortExact {Z : Scheme.{u}} {a b c : ℕ} (h : c = a + b)
    (A B D : FiniteLocallyFreeSheaf Z) (f : A.obj ⟶ B.obj) (g : B.obj ⟶ D.obj) (hfg : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g hfg).ShortExact)
    (TA : FiniteLocallyFreeSheaf.FixedRank Z b) (TB : FiniteLocallyFreeSheaf.FixedRank Z c)
    (TD : FiniteLocallyFreeSheaf.FixedRank Z a)
    (eA : TA.obj.obj ≅ A.dual.obj) (eB : TB.obj.obj ≅ B.dual.obj) (eD : TD.obj.obj ≅ D.dual.obj) :
    Nonempty ((FiniteLocallyFreeSheaf.determinant Z c).obj TB ≅
      InvertibleSheaf.tensorProduct ((FiniteLocallyFreeSheaf.determinant Z a).obj TD)
        ((FiniteLocallyFreeSheaf.determinant Z b).obj TA)) := by
  have hD : Scheme.Modules.isFiniteLocallyFree Z D.obj := D.property
  haveI : D.obj.IsLocallyFree := hD.1
  haveI : D.obj.IsFiniteType :=
    letI : SheafOfModules.isFinitePresentation Z.ringCatSheaf D.obj := hD.2
    inferInstance
  obtain ⟨h0, hdual⟩ := shortExactDualOfLocallyFree (R := Z.sheaf) f g hfg hseq
  obtain ⟨f', g', hfg', hseq'⟩ := exists_shortExact_of_iso
    (T := ShortComplex.mk (C := Z.Modules) _ _ h0) hdual
    (eD ≪≫ eqToIso (FiniteLocallyFreeSheaf.dual_obj D))
    (eB ≪≫ eqToIso (FiniteLocallyFreeSheaf.dual_obj B))
    (eA ≪≫ eqToIso (FiniteLocallyFreeSheaf.dual_obj A))
  exact fixedRankDeterminantShortExactIso h TD TB TA f' g' hfg' hseq'

end HodgeAtoms
