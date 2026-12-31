module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclQCompat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclDualEqAux
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclBaseChangeCore

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation3 (prettyPrint := false) "δ[" A ", " B "] " f:max =>
  (ObjectProperty.homMk ((MonoidalClosed.pre
      (InducedCategory.Hom.hom (show A ⟶ B from f))).app (𝟙_ _)) :
    FiniteLocallyFreeSheaf.dual B ⟶ FiniteLocallyFreeSheaf.dual A)

local notation3 (prettyPrint := false) "FFt[" g ", " E ", " E' ", " e "]" =>
  @Scheme.Modules.projectiveBundleMap _ _ g (dualQuasicoherent E).obj (dualQuasicoherent E').obj
    (dualQuasicoherent E).property (dualQuasicoherent E').property
    (dualPullbackIsoOfIso g E E' e).hom (IsIso.epi_of_iso (dualPullbackIsoOfIso g E E' e).hom)

local notation3 (prettyPrint := false) "PIE[" E "]" =>
  Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj

local notation3 (prettyPrint := false) "QQ[" E "]" =>
  (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
      (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj) (FiniteLocallyFreeSheaf.dual E)) ≫
        schemeDegreeOneQuotient E) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).obj (FiniteLocallyFreeSheaf.dual E) ⟶
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E)))

/-- The tautological inclusions commute with base change of scheme projective bundles. -/
theorem schemeTautologicalIncl_baseChange {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    ∀ (hsq : FFt[g, E, E', e] ≫ PIE[E] = PIE[E'] ≫ g),
    ∀ (iE : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E)) ⟶
        (FiniteLocallyFreeSheaf.pullback PIE[E]).obj E),
      iE.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj PIE[E] E) =
        schemeTautologicalIncl E →
    ∀ (iE' : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E')) ⟶
        (FiniteLocallyFreeSheaf.pullback PIE[E']).obj E'),
      iE'.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj PIE[E'] E') =
        schemeTautologicalIncl E' →
    ∀ (φ : (InvertibleSheaf.pullback FFt[g, E, E', e]).obj (schemeTautologicalO1 (dualQuasicoherent E)) ≅ (schemeTautologicalO1 (dualQuasicoherent E'))),
      (Scheme.Modules.pullbackComp PIE[E'] g).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hsq.symm).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackComp FFt[g, E, E', e] PIE[E]).inv.app E.dual.obj ≫
          (Scheme.Modules.pullback FFt[g, E, E', e]).map (schemeDegreeOneQuotient E) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj FFt[g, E, E', e] (schemeTautologicalO1 (dualQuasicoherent E))).symm ≫ φ.hom.hom =
        (Scheme.Modules.pullback PIE[E']).map (dualPullbackIsoOfIso g E E' e).hom ≫ schemeDegreeOneQuotient E' →
    ∀ (h₁ : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E)) =
        FiniteLocallyFreeSheaf.dual ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E))))
      (h₂ : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E')) =
        FiniteLocallyFreeSheaf.dual ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E'))))
      (h₃ : (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E))) =
        (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback FFt[g, E, E', e]).obj (schemeTautologicalO1 (dualQuasicoherent E))))
      (lam : (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E))) ⟶
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E'))),
      lam = (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).map (eqToHom h₁) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso FFt[g, E, E', e]
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E)))).hom ≫
        δ[(InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E')),
          (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).obj
            ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E)))]
          ((InvertibleSheaf.toFiniteLocallyFree _).map φ.inv ≫ eqToHom h₃.symm) ≫
        eqToHom h₂.symm →
    lam ≫ iE' =
      (FiniteLocallyFreeSheaf.pullback FFt[g, E, E', e]).map iE ≫
        (FiniteLocallyFreeSheaf.pullbackComp FFt[g, E, E', e] PIE[E]).hom.app E ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hsq) ≫
        (FiniteLocallyFreeSheaf.pullbackComp PIE[E'] g).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback PIE[E']).map e.hom := by
  intro hsq iE hiE iE' hiE' φ hφ h₁ h₂ h₃ lam hlam
  have hd := schemeTautologicalIncl_dual_eq_aux E h₁ iE hiE QQ[E] rfl
  have hd' := schemeTautologicalIncl_dual_eq_aux E' h₂ iE' hiE' QQ[E'] rfl
  have hq := schemeTautologicalInclQCompat' g E E' e hsq φ hφ h₃ QQ[E] rfl QQ[E'] rfl _ rfl
  have key := schemeTautologicalInclBaseChangeCore FFt[g, E, E', e] PIE[E] PIE[E'] g hsq E E' e
    iE iE' QQ[E] QQ[E'] h₁ h₂ (by with_reducible exact hd) (by with_reducible exact hd')
    (eqToIso h₃ ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso φ)
    ((InvertibleSheaf.toFiniteLocallyFree _).map φ.inv ≫ eqToHom h₃.symm) rfl
    (by with_reducible exact hq) lam (by with_reducible exact hlam)
  with_reducible exact key

end HodgeAtoms.Stack
