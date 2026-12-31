module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import StacksFrontier.AlgebraicGeometry.DeRham.SmoothFormsLocalKunneth
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothFormallySmoothTag
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.PullbackStableLocallyFree
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- A short exact sequence whose terms are the duals of locally free sheaves `A`, `B`, `D` of finite
rank gives a short exact sequence `0 → D → B → A → 0`. -/
@[blueprint "HodgeAtoms.exists_shortExact_of_dual_terms"]
theorem exists_shortExact_of_dual_terms {Y : Scheme.{0}} (A B D : FiniteLocallyFreeSheaf Y)
    {K : ShortComplex Y.Modules} (hK : K.ShortExact) (i₁ : A.dual.obj ≅ K.X₁)
    (i₂ : B.dual.obj ≅ K.X₂) (i₃ : D.dual.obj ≅ K.X₃) :
    ∃ (f : D.obj ⟶ B.obj) (g : B.obj ⟶ A.obj) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact := by
  obtain ⟨u, v, huv, hs⟩ := exists_shortExact_of_iso hK i₁ i₂ i₃
  have hD : Scheme.Modules.isFiniteLocallyFree Y D.dual.obj := D.dual.property
  haveI : D.dual.obj.IsLocallyFree := hD.1
  haveI : D.dual.obj.IsFiniteType :=
    letI : SheafOfModules.isFinitePresentation Y.ringCatSheaf D.dual.obj := hD.2
    inferInstance
  obtain ⟨h0, hdual⟩ := shortExactDualOfLocallyFree (R := Y.sheaf) u v huv hs
  exact exists_shortExact_of_iso (T := ShortComplex.mk (C := Y.Modules) _ _ h0) hdual
    ((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalIso D) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.dual_obj D.dual))
    ((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalIso B) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.dual_obj B.dual))
    ((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalIso A) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.dual_obj A.dual))

/-- The tangent sequence of a smooth morphism `f : Y ⟶ B` over a base, for `B` smooth over the base,
pulled back to any scheme: the relative tangent sheaf, the tangent sheaf of `Y` and the tangent sheaf
of `B` form a short exact sequence. A tangent sheaf is a locally free sheaf whose dual is the sheaf of
differentials. -/
@[blueprint "HodgeAtoms.exists_pullback_tangent_shortExact"]
theorem exists_pullback_tangent_shortExact {S₀ B Y C : Scheme.{0}} (f : Y ⟶ B) (b : B ⟶ S₀)
    [Smooth f] [Smooth b] (c : C ⟶ Y) (Tv Tan : FiniteLocallyFreeSheaf Y)
    (TB : FiniteLocallyFreeSheaf B)
    (hv : Nonempty (Tv.dual.obj ≅ Stacks.Smooth.cotangentSheaf f))
    (hTan : Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf (f ≫ b)))
    (hB : Nonempty (TB.dual.obj ≅ Stacks.Smooth.cotangentSheaf b)) :
    ∃ Sc : ShortComplex C.Modules, Sc.ShortExact ∧
      Nonempty (Sc.X₁ ≅ (Scheme.Modules.pullback c).obj Tv.obj) ∧
      Nonempty (Sc.X₂ ≅ (Scheme.Modules.pullback c).obj Tan.obj) ∧
      Nonempty (Sc.X₃ ≅ (Scheme.Modules.pullback (c ≫ f)).obj TB.obj) := by
  obtain ⟨iv⟩ := hv
  obtain ⟨iT⟩ := hTan
  obtain ⟨iB⟩ := hB
  have hK := Stacks.AlgebraicGeometry.Scheme.Hom.shortExact_relativeDifferentialsShortComplex f b
    (Stacks.Smooth.formallySmoothScheme_of_smooth f)
  obtain ⟨u, v, huv, hs⟩ := exists_shortExact_of_dual_terms
    ((FiniteLocallyFreeSheaf.pullback f).obj TB) Tan Tv hK
    ((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso f TB).symm ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f TB.dual) ≪≫
      (Scheme.Modules.pullback f).mapIso
        (iB ≪≫ (Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso b).symm))
    (iT ≪≫ (Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso (f ≫ b)).symm)
    (iv ≪≫ (Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso f).symm)
  refine ⟨(ShortComplex.mk u v huv).map (Scheme.Modules.pullback c),
    Stacks.AlgebraicGeometry.shortExact_map_pullback_of_isLocallyFree c hs
      ((FiniteLocallyFreeSheaf.pullback f).obj TB).property.1, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨?_⟩⟩
  exact (Scheme.Modules.pullback c).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f TB)) ≪≫
    (Scheme.Modules.pullbackComp c f).app TB.obj

end HodgeAtoms
