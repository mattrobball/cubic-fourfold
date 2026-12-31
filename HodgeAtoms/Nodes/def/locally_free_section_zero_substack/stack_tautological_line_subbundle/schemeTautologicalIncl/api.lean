module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {T : Scheme.{u}}

/-- Unfolding equation for `schemeTautologicalIncl`: it is obtained by dualizing
`schemeDegreeOneQuotient` and identifying `(π^* E^∨)^∨ ≅ π^* E`. -/
theorem schemeTautologicalIncl_def (E : FiniteLocallyFreeSheaf T) :
    let D := dualQuasicoherent E
    let P := Scheme.Modules.projectiveBundle (D.obj : T.Modules)
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let Eπ := (FiniteLocallyFreeSheaf.pullback π).obj E
    let ePull := FiniteLocallyFreeSheaf.pullbackDualIso π E
    let eEval := FiniteLocallyFreeSheaf.evalIso Eπ
    have hPullObj :
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual).obj =
          (Scheme.Modules.pullback π).obj D.obj := by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
      rfl
    schemeTautologicalIncl E =
      eqToHom (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E))) ≫
        (MonoidalClosed.pre (schemeDegreeOneQuotient E)).app (𝟙_ P.Modules) ≫
        eqToHom (congrArg (fun M : P.Modules => SheafOfModules.dual.{u} M) hPullObj.symm) ≫
        (MonoidalClosed.pre ePull.inv.hom).app (𝟙_ P.Modules) ≫
        eEval.inv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) := by
  rfl

/-- Canonical dual equation for any finite locally free model of `schemeTautologicalIncl`,
derived directly from `schemeTautologicalInclFLF_dual`. -/
theorem schemeTautologicalIncl_dual_eq_api (E : FiniteLocallyFreeSheaf T)
    (h₁ : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E)) =
        FiniteLocallyFreeSheaf.dual
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalO1 (dualQuasicoherent E))))
    (inclf : ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ⟶
        (FiniteLocallyFreeSheaf.pullback
          (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj E)
    (hincl : inclf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) E) =
      schemeTautologicalIncl E)
    (Q : (FiniteLocallyFreeSheaf.pullback
          (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj E.dual ⟶
      (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E)))
    (hQ : Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) E.dual) ≫ schemeDegreeOneQuotient E) :
    (FiniteLocallyFreeSheaf.pullbackDualIso
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map inclf.op =
      Q ≫ (FiniteLocallyFreeSheaf.evalIso ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E)))).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op (FiniteLocallyFreeSheaf.dual
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalO1 (dualQuasicoherent E)))))
          (Y := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E))))
          (eqToHom h₁).op := by
  let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)
  have hi : inclf = schemeTautologicalInclFLF E := by
    apply ObjectProperty.hom_ext
    rw [← cancel_mono (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E))]
    exact hincl.trans (schemeTautologicalInclFLF_hom E).symm
  have hQ' : Q = schemeTautologicalQuotientFLF E := by
    apply ObjectProperty.hom_ext
    exact hQ
  have hsrc : (schemeTautologicalSourceIsoFLF E).hom = eqToHom h₁ := by
    apply ObjectProperty.hom_ext
    rw [show (eqToHom h₁).hom = eqToHom (congrArg (fun F => F.obj) h₁) from
      eqToHom_map (ObjectProperty.ι _) h₁]
    rfl
  rw [hi, hQ', ← hsrc]
  have move_iso : ∀ {C : Type (u + 1)} [Category.{u} C] {A B D E' : C}
      (f : A ⟶ B) (g : B ⟶ D) (i : D ≅ E') (q : A ⟶ E'),
      f ≫ g ≫ i.hom = q → f ≫ g = q ≫ i.inv := by
    intro C _ A B D E' f g i q h
    rw [← Category.assoc] at h
    exact (Iso.eq_comp_inv i).mpr h
  refine (move_iso _ _ _ _ (schemeTautologicalInclFLF_dual E)).trans ?_
  simp only [schemeTautologicalCodIsoFLF, Iso.trans_inv, Iso.symm_inv,
    FiniteLocallyFreeSheaf.dualIsoOfIso_hom]
  apply ObjectProperty.hom_ext
  rfl

end HodgeAtoms.Stack
