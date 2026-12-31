module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line

import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.StructureSheafSplitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

/-- An endomorphism of the nodal line that is the identity on a section is the identity. -/
theorem schemeNodalDualizingLine_end_eq_id_of_section {R : Type u} [CommRing R] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (hs : s ≫ f = 𝟙 _) (v : ω[f] ⟶ ω[f]) (hv : (pullback s).map v = 𝟙 _) : v = 𝟙 _ := by
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C (ω[f]) :=
    schemeNodalDualizingLine_isInvertible (𝟙 (Spec (CommRingCat.of R))) f f (Category.comp_id f)
  have hGR : GeometricallyReduced f :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      (TauCeti.AlgebraicGeometry.PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f))
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation f :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hfib : ∀ s : Spec (CommRingCat.of R), Function.Bijective
      ((Scheme.ΓSpecIso ((Spec (CommRingCat.of R)).residueField s)).inv ≫
        (f.fiberToSpecResidueField s).appTop) :=
    fun s => Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.bijective_fiber_appTop_of_geomReducedConnected f s
  have hc : IsIso f.c :=
    (Stacks.AlgebraicGeometry.ProperFlatStructureSheafSplitting.properFlat_structureSheaf_splitting
      f hfp hfib).1.1
  have hfbij : Function.Bijective f.appTop :=
    (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff f).mp hc ⊤
  obtain ⟨r, hr, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.existsUnique_globalSectionsSmul_eq (M := ω[f]) v
  have hpull :
      AlgebraicGeometry.Scheme.Modules.globalSectionsSmul
        ((AlgebraicGeometry.Scheme.Modules.pullback s).obj (ω[f])) (s.appTop r) =
        𝟙 ((AlgebraicGeometry.Scheme.Modules.pullback s).obj (ω[f])) := by
    have hp := AlgebraicGeometry.Scheme.Modules.pullback_map_globalSectionsSmul s (ω[f]) r
    rw [hr] at hp
    rw [hp] at hv
    exact hv
  have hInvPull : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (CommRingCat.of R))
      ((AlgebraicGeometry.Scheme.Modules.pullback s).obj (ω[f])) :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback s (ω[f])
  have hs_r : s.appTop r = 1 := by
    apply AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_injective
      ((AlgebraicGeometry.Scheme.Modules.pullback s).obj (ω[f]))
    rw [hpull, AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_one]
  have hleft (x : Γ(Spec (CommRingCat.of R), ⊤)) : s.appTop (f.appTop x) = x := by
    have h := congrArg (fun φ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) =>
      φ.appTop) hs
    simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply,
      CommRingCat.id_apply] using ConcreteCategory.congr_hom h x
  have hsr : f.appTop (s.appTop r) = r := by
    obtain ⟨x, hx⟩ := hfbij.surjective r
    have hsx : s.appTop r = x := by
      rw [← hx]
      exact hleft x
    rw [hsx, hx]
  have hr1 : r = 1 := by
    rw [← hsr, hs_r]
    exact (f.appTop.hom).map_one
  rw [← hr, hr1, AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_one]

end HodgeAtoms
