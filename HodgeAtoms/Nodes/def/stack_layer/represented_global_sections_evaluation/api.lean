module

public import Mathlib.AlgebraicGeometry.Restrict
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import all HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms.Stack

/-- On a represented presheaf, the evaluation isomorphism takes the identity component. -/
theorem representedGlobalSectionsEvaluation_apply (U : Scheme.{u})
    (s : globalFunctions (yoneda.obj U)) :
    representedGlobalSectionsEvaluation U s =
      s.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U)) := by
  exact congrArg (fun e : globalFunctions (yoneda.obj U) ≃+* Γ(U, ⊤) => e s)
    (representedGlobalSectionsEvaluation.eq_def U)

end HodgeAtoms.Stack

open HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

variable (X : Scheme.{u})

/-- Evaluation on an arbitrary test scheme agrees with pullback along the composite into X. -/
theorem etaleZariskiDirectImage_function_apply (V : X.Opens) (r : X.presheaf.obj (op V))
    (j : (yoneda.obj V.toScheme).Elements) :
    let q : j.1.unop ⟶ V.toScheme := j.val
    ((representedGlobalSectionsEvaluation V.toScheme).symm
      (X.restrictFunctorΓ.inv.app (op V) r)).1 j =
      (q ≫ V.ι).appLE V ⊤
        (show ⊤ ≤ q ⁻¹ᵁ (V.ι ⁻¹ᵁ V) by rw [V.ι_preimage_self, Scheme.Hom.preimage_top]) r := by
  intro q
  have he : ⊤ ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have hi : X.restrictFunctorΓ.inv.app (op V) = V.ι.appLE V ⊤ he := by
    rw [Scheme.Opens.ι_appLE, Scheme.restrictFunctorΓ_inv_app]
    congr 1
  rw [hi]
  have hf : q.appLE ⊤ ⊤ (Scheme.Hom.preimage_top q).ge = q.app ⊤ :=
    (Scheme.Hom.app_eq_appLE (U := ⊤) q).symm
  have h := Scheme.Hom.appLE_comp_appLE q V.ι V ⊤ ⊤ he (Scheme.Hom.preimage_top q).ge
  rw [hf] at h
  exact ConcreteCategory.congr_hom h r

end HodgeAtoms.SchemeEtaleZariski
