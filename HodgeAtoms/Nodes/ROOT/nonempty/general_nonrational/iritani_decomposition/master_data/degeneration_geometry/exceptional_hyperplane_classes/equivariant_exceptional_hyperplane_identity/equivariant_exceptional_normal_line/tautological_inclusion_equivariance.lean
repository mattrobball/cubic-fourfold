module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.pulled_inclusion_equivariance
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.dual_inclusion_equivariance

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback
local notation "pf" => FiniteLocallyFreeSheaf.pullback
local notation "D[" f "]" => FiniteLocallyFreeSheaf.dualFunctor.map (Quiver.Hom.op f)
local notation "δ" => FiniteLocallyFreeSheaf.pullbackDualIso
local notation "ev" => FiniteLocallyFreeSheaf.evalIso

private theorem fullEqToHomHom {C : Type*} [Category C] {P : ObjectProperty C}
    {X Y : P.FullSubcategory} (h : X = Y) (h' : X.obj = Y.obj) :
    (eqToHom h).hom = eqToHom h' := by
  subst h
  rfl

private theorem dualDataOfFacts {Z P : Scheme.{0}} (p : P ⟶ Z) (E : FiniteLocallyFreeSheaf Z)
    (A0 B0 : FiniteLocallyFreeSheaf P) (h₁ : B0 = A0.dual) (inclf : B0 ⟶ (pf p).obj E)
    (Qf : (pf p).obj E.dual ⟶ A0) {Tm Am : P.Modules} (hT : B0.obj = Tm)
    (t : Tm ⟶ (pback p).obj E.obj) (hA : Am = A0.obj)
    (q : (pback p).obj E.dual.obj ⟶ Am)
    (hincl : inclf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E) = eqToHom hT ≫ t)
    (hQ : Qf.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E.dual) ≫ q ≫ eqToHom hA)
    (hdual : (δ p E).hom ≫ D[inclf] =
      Qf ≫ (ev A0).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op A0.dual) (Y := Opposite.op B0) (eqToHom h₁).op) :
    ∃ (dB0 : B0 ⟶ A0.dual) (Q : (pf p).obj E.dual ⟶ A0) (incl0 : B0 ⟶ (pf p).obj E),
      incl0 = dB0 ≫ D[Q] ≫ (δ p E.dual).inv ≫ (pf p).map (ev E).inv ∧
      (∃ hB : B0.obj = Tm,
        eqToHom hB ≫ t = incl0.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E)) ∧
      (∃ hA' : Am = A0.obj,
        Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E.dual) ≫ q ≫ eqToHom hA') ∧
      (∃ h : B0.obj = A0.dual.obj, dB0.hom = eqToHom h) :=
  ⟨eqToHom h₁, Qf, inclf, dualInclusion_of_dual_eq p E A0 B0 (eqToHom h₁) inclf Qf hdual,
    ⟨hT, hincl.symm⟩, ⟨hA, hQ⟩,
    ⟨congrArg (fun F => F.obj) h₁, fullEqToHomHom h₁ _⟩⟩

/-- The tautological inclusion of the projective bundle of a finite locally free sheaf is the
dual of its degree one quotient, stated in the finite locally free category. -/
theorem tautologicalInclusion_dualData {Z : Scheme.{0}} (E : FiniteLocallyFreeSheaf Z) :
    ∃ (A0 B0 : FiniteLocallyFreeSheaf
        (Scheme.Modules.projectiveBundle (Stack.dualQuasicoherent E).obj))
      (dB0 : B0 ⟶ A0.dual)
      (Q : (pf (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj)).obj E.dual ⟶ A0)
      (incl0 : B0 ⟶
        (pf (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj)).obj E),
      incl0 = dB0 ≫ D[Q] ≫
          (δ (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj) E.dual).inv ≫
          (pf (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj)).map
            (ev E).inv ∧
      A0 = (InvertibleSheaf.toFiniteLocallyFree _).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent E)) ∧
      B0 = (InvertibleSheaf.toFiniteLocallyFree _).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent E)) ∧
      (∃ hB : B0.obj = (Stack.schemeTautologicalLine (Stack.dualQuasicoherent E)).obj,
        eqToHom hB ≫ Stack.schemeTautologicalIncl E = incl0.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
            (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj) E)) ∧
      (∃ hA : (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent E)).obj = A0.obj,
        Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
            (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj) E.dual) ≫
          Stack.schemeDegreeOneQuotient E ≫ eqToHom hA) ∧
      (∃ h : B0.obj = A0.dual.obj, dB0.hom = eqToHom h) := by
  obtain ⟨inclf, Qf, _, hincl, hQ, _⟩ := Stack.schemeTautologicalIncl_flf E
  have h₁ : (InvertibleSheaf.toFiniteLocallyFree _).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent E)) =
      FiniteLocallyFreeSheaf.dual ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent E))) :=
    ObjectProperty.FullSubcategory.ext
      (InvertibleSheaf.dual_obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent E)))
  have hQ' : Qf.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj) E.dual) ≫
      Stack.schemeDegreeOneQuotient E := (eqToHom_comp_iff _ _ _).1 hQ
  have hd := Stack.schemeTautologicalIncl_dual_eq_api E h₁ inclf hincl Qf hQ'
  obtain ⟨dB0, Q, incl0, h0, hB, hA, hd0⟩ := dualDataOfFacts
    (Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent E).obj) E _ _ h₁ inclf Qf rfl
    (Stack.schemeTautologicalIncl E) rfl (Stack.schemeDegreeOneQuotient E)
    (hincl.trans (Category.id_comp _).symm)
    (hQ'.trans (whisker_eq _ (Category.comp_id _).symm)) hd
  exact ⟨_, _, dB0, Q, incl0, h0, rfl, rfl, hB, hA, hd0⟩

end HodgeAtoms
