module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_sections
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- A torsor section on a quotient test pulls back along the evaluation
comparison to the scheme quotient chart, and its evaluation there is the
comparison base followed by the last marking map of the pulled family.
This is `contactFrame_eval` transported along `contactFrame_present`
components and a `contact_aligned_section`, for evaluation along any
evaluation function agreeing with the scheme-chart evaluation. -/
theorem contactFrame_hm
    (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over] (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint X.over)) :
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let α := stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n)
    ∀ (rep : Z.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (v : StackActionQuotientTotal T X₀.action)
      (w : StackActionQuotientTotal T Z.action)
      (e : w ≅ (stackActionQuotientTotalMap T α).obj v)
      (i : w.base ⟶ v.base) (_ : i = e.hom.base)
      (r : v.base.base ⟶ ((torsorTotalSpace T).obj v.base).X), r ≫ v.base.fiber.π = 𝟙 _ →
    let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
      v.base.base r v.fiber
    ∃ (r' : w.base.base ⟶ ((torsorTotalSpace T).obj w.base).X)
      (hr' : r' ≫ w.base.fiber.π = 𝟙 _),
      r' ≫ ((torsorTotalSpace T).map i).hom = i.base ≫ r ∧
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) =>
          K.obj ⟨op w.base.base⟩) rep)).toFunctor.obj
        (coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj w.base)
          w.base.base r' w.fiber)).down.as =
        i.base ≫ markedMapMark (n+1) (Fin.last n) z.obj := by
  intro hT X₀ Z α rep v w e i hi r hr z
  subst i
  obtain ⟨r',hr',hrj⟩ := contact_aligned_section T e.hom.base r hr
  exact ⟨r',hr',hrj,contactFrame_eval X (β := β) (Fin.last n) rep v w e r' r hrj⟩

end HodgeAtoms
