module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_family.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.«def».iritani.fixed_transport

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The entire chosen component, as a family over itself, lifts through the
actual evaluation after the base change of torus in the partition. -/
theorem bigJFixed_constant_section (Y F : SmoothProjectiveComplexVariety)
    [a : ModObj (T₀).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over) (hi : IsTorusFixedComponent Y F i)
    (b : T ⟶ T) (hT : IsSplitTorusOver T) :
    letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
    letI : ModObj (T).X Y.over := Mod.scalarRestriction b.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT 3 0 (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
      ∃ z : R.stackOver.X.toSchPseudofunctor.obj ⟨op F.over.left⟩,
        HEq (((R.toOriginalOver.left.vcomp
          (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left).app ⟨op F.over.left⟩).toFunctor.obj z)
          (ULift.up (Discrete.mk i.left) : ULift.{1} (Discrete (F.over.left ⟶ Y.scheme))) := by
  let : ModObj (T₀).X F.over := ModObj.trivialAction (T₀).X F.over
  have h : IsModHom (T₀).X i := ((isTorusFixedComponent_iff Y F i).mp hi).2.1
  have h₀ : ((T₀).X ◁ i) ≫ a.smul = snd (T₀).X F.over ≫ i := h.smul_hom.symm
  let a' := liftedTorusModObj Y.over
  have h₁ : ((T).X ◁ i) ≫ a'.smul = snd (T).X F.over ≫ i := by
    unfold a'
    rw [liftedTorusModObj_def]
    exact fixed_of_scalarRestriction _ a i h₀
  let : ModObj (T).X Y.over := a'
  have h₂ := fixed_of_scalarRestriction b.hom.hom a' i h₁
  let : ModObj (T).X Y.over := Mod.scalarRestriction b.hom.hom Y.over
  refine bigJFixed_constant_family Y hT F.over i ?_
  intro L r g
  rw [CategoryTheory.Hom.smul_def, ← lift_whiskerLeft, Category.assoc, h₂,
    ← Category.assoc, lift_snd]

end HodgeAtoms
