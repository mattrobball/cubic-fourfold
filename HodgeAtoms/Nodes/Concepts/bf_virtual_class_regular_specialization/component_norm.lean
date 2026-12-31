module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_norm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tame_pullback

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- Norm on the reduced branch closures is residue field norm under the
canonical identifications at their generic points. -/
theorem regularSpecialization_componentNorm {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (p : X ⟶ Y) (x : X) (y : Y) (e : p x = y)
    (q : cycleComponent X x ⟶ cycleComponent Y y) [IsDominant q]
    (hq : q ≫ cycleComponentι Y y = cycleComponentι X x ≫ p)
    (t : (cycleComponent X x).functionFieldˣ) :
    letI := ((Y.residueFieldCongr e).inv ≫ p.residueFieldMap x).hom.toAlgebra
    letI := q.functionFieldMap.hom.toAlgebra
    Units.map (cycleComponentFunctionFieldEquiv y).toMonoidHom
      (Units.map (Algebra.norm (Y.residueField y) : X.residueField x →* Y.residueField y)
        (Units.map (cycleComponentFunctionFieldEquiv x).symm.toMonoidHom t)) =
      Units.map (Algebra.norm (cycleComponent Y y).functionField :
        (cycleComponent X x).functionField →* (cycleComponent Y y).functionField) t := by
  subst y
  let := (p.residueFieldMap x).hom.toAlgebra
  let := q.functionFieldMap.hom.toAlgebra
  let α := cycleComponentFunctionFieldEquiv (p x)
  let β := cycleComponentFunctionFieldEquiv x
  let := (q.functionFieldMap.hom.comp α.toRingHom).toAlgebra
  let E : X.residueField x ≃ₐ[Y.residueField (p x)] (cycleComponent X x).functionField :=
    { β with
      map_smul' := by
        intro a b
        rw [Algebra.smul_def, Algebra.smul_def]
        refine (map_mul β _ _).trans ?_
        apply congrArg (· * β b)
        obtain ⟨r, rfl⟩ := Y.residue_surjective (p x) a
        refine Eq.trans ?_ (regularSpecialization_branchFieldMap p x q hq r).symm
        exact congrArg (cycleComponentFunctionFieldEquiv x)
          (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap p x) r) }
  apply Units.ext
  change α (Algebra.norm (Y.residueField (p x)) (β.symm t.val)) =
    Algebra.norm (cycleComponent Y (p x)).functionField t.val
  rw [← Algebra.norm_eq_of_algEquiv E]
  have h : E (β.symm t.val) = t.val := β.apply_symm_apply _
  rw [h]
  exact Algebra.norm_eq_of_ringEquiv α rfl _

end HodgeAtoms.Stack
