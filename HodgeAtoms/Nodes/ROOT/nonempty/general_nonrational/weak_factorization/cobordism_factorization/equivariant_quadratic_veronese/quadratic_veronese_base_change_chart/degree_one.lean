module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Map
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart_aux
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Applying `eqToHom` for two proofs of the same module equality transports an
element in the same way. -/
theorem quadraticVeroneseBaseChangeChart_eqToHom_app_eq {T : Scheme} (W : T.Opens)
    {M N : T.Modules} (e1 e2 : M = N) (x : Γ(M, W)) :
    (eqToHom e1).app W x = (eqToHom e2).app W x := by
  cases e1
  cases e2
  rfl

/-- Applying an `eqToHom` transport on sections is injective. -/
theorem quadraticVeroneseBaseChangeChart_eqToHom_app_injective {T : Scheme} {M N : T.Modules}
    (h : M = N) (W : T.Opens) :
    Function.Injective (Scheme.Modules.Hom.app (eqToHom h) W) := by
  cases h
  exact fun x y hxy => by simpa using hxy

/-- Applying two `eqToHom` transports in succession is the transport along the
composite equality. -/
theorem quadraticVeroneseBaseChangeChart_eqToHom_app_merge2 {T : Scheme}
    {M N P : T.Modules} (a : M = N) (b : N = P) (W : T.Opens) (x : Γ(M, W)) :
    Scheme.Modules.Hom.app (eqToHom b) W (Scheme.Modules.Hom.app (eqToHom a) W x) =
      Scheme.Modules.Hom.app (eqToHom (a.trans b)) W x :=
  congrArg (fun ψ => Scheme.Modules.Hom.app ψ W x) (eqToHom_trans a b)

/-- The adjunction equation for the quadratic Veronese algebra homomorphism,
read on sections over an open. -/
private theorem quadraticVeroneseBaseChangeChart_veroneseHom_one_aux {T : Scheme}
    (E : QuasicoherentSheaf T)
    (hE : ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj : T.Modules) =
      (GradedQuasicoherentAlgebra.degreeOne.obj
        (veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2)).obj)
    (hEq : quadraticVeroneseAlgebraHom E =
      gradedSymmetricAlgebraLift (ObjectProperty.homMk (eqToHom hE)))
    (W : T.Opens) (t : Γ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, W)) :
    Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2) 1).symm) W
        (Scheme.Modules.Hom.app ((quadraticVeroneseAlgebraHom E).hom.hom.hom 1) W
          (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
                ((gradedSymmetricAlgebra T).obj
                  ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩) 1)) W
            (Scheme.Modules.Hom.app (eqToHom (degree_obj_gradedSymmetricAlgebra_obj
                    ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ 1).symm) W
              (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso T.sheaf).inv.app
                ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj)) W t)))) =
      Scheme.Modules.Hom.app (eqToHom hE) W t := by
  have hadj := congrArg (fun φ : (⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj,
        inferInstance⟩ : QuasicoherentSheaf T) ⟶
      GradedQuasicoherentAlgebra.degreeOne.obj
        (veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2) => φ.hom)
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift (X := T)
      (ObjectProperty.homMk (eqToHom hE) :
        (⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ :
          QuasicoherentSheaf T) ⟶
        GradedQuasicoherentAlgebra.degreeOne.obj
          (veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2)))
  rw [← hEq] at hadj
  simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom] at hadj
  have h1 := congrArg (fun ψ : ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj : T.Modules) ⟶
      (GradedQuasicoherentAlgebra.degreeOne.obj
        (veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2)).obj =>
    Scheme.Modules.Hom.app ψ W t) hadj
  simp only [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom,
    GradedQuasicoherentAlgebra.degree_map_hom, Scheme.Modules.Hom.comp_app] at h1
  exact h1

/-- The degree-one component of the quadratic Veronese algebra homomorphism, through
the identification of the second symmetric power with degree one of the Veronese
algebra. -/
theorem quadraticVeroneseBaseChangeChart_veroneseHom_one_app {T : Scheme}
    (E : QuasicoherentSheaf T)
    (hE : ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj : T.Modules) =
      (GradedQuasicoherentAlgebra.degreeOne.obj
        (veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2)).obj)
    (hEq : quadraticVeroneseAlgebraHom E =
      gradedSymmetricAlgebraLift (ObjectProperty.homMk (eqToHom hE)))
    (W : T.Opens) (t : Γ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, W)) :
    Scheme.Modules.Hom.app ((quadraticVeroneseAlgebraHom E).hom.hom.hom 1) W
        ((gradedSymmetricAlgebraXOneIso
          ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩).inv.app W t) =
      Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          (veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2) 1)) W
        (Scheme.Modules.Hom.app (eqToHom hE) W t) := by
  have h1 := quadraticVeroneseBaseChangeChart_veroneseHom_one_aux E hE hEq W t
  have hinner : ((gradedSymmetricAlgebraXOneIso
        ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩).inv.app W t) =
      Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((gradedSymmetricAlgebra T).obj
            ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩) 1)) W
        (Scheme.Modules.Hom.app (eqToHom (degree_obj_gradedSymmetricAlgebra_obj
            ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ 1).symm) W
          (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso T.sheaf).inv.app
            ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj)) W t)) :=
    calc ((gradedSymmetricAlgebraXOneIso
          ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩).inv.app W t)
        = Scheme.Modules.Hom.app (eqToHom (gradedSymmetricAlgebra_obj_obj_X
            ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ 1).symm) W
            (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso T.sheaf).inv.app
              ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj)) W t) := by
          erw [gradedSymmetricAlgebraXOneIso_inv, Scheme.Modules.Hom.comp_app]
          rfl
      _ = Scheme.Modules.Hom.app (eqToHom ((degree_obj_gradedSymmetricAlgebra_obj
              ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ 1).symm.trans
            (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra T).obj
                ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩) 1))) W
            (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso T.sheaf).inv.app
              ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj)) W t) :=
          quadraticVeroneseBaseChangeChart_eqToHom_app_eq W _ _ _
      _ = Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra T).obj
                ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩) 1)) W
            (Scheme.Modules.Hom.app (eqToHom (degree_obj_gradedSymmetricAlgebra_obj
                ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ 1).symm) W
              (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso T.sheaf).inv.app
                ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj)) W t)) :=
          (quadraticVeroneseBaseChangeChart_eqToHom_app_merge2
            (degree_obj_gradedSymmetricAlgebra_obj
              ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ 1).symm
            (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra T).obj
                ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩) 1) W _).symm
  erw [hinner, ← h1]
  exact (Scheme.Modules.eqToHom_app_eqToHom_symm_app _ _ _).symm

end HodgeAtoms
