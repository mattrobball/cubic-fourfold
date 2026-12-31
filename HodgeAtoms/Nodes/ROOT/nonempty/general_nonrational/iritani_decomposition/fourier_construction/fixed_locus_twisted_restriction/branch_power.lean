module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_symmetry
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.compare.api
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

open AlgebraicTopology.Singular
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem stableMapFixed_of_branch_power (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over S) [IsNoetherian U.left]
    (x : (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack.val.obj ⟨op U⟩)
    (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (ρ : T ⟶ T) (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (h : letI := CategoryTheory.Mod.scalarRestriction b.hom.hom Y.over
         BigJFixedPowerSymmetry (TargetPresheafAction.ofModObj T Y.over) x.obj) :
    letI := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∃ i : TorusReparametrizations T,
      (HomotopyFixedFiber.evaluateToFiber i.overTarget X.action U).essImage x := by
  obtain ⟨c,hc,z⟩ := bigJFixed_common_symmetry hT Y.over ρ hρ
    (fun _ : Fin 1 => b) (fun _ => hb)
  obtain ⟨d,hd,eq⟩ := z 0
  let m := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  intro X
  refine @stableMapFixed_of_power Y m hT n β U _ x c hc ⟨?_⟩
  intro W hw π g G
  obtain ⟨r,hr,σ,hs⟩ := h.lift W π (g ≫ d.hom.hom)
  refine ⟨r,hr,σ,?_⟩
  rw [← MonObj.pow_comp] at hs
  exact hs.trans (congrArg (fun a => G.of.obj.map ≫ a)
    ((TargetPresheafAction.ofModObj_act_scalarRestriction_hom T T c Y.over W (g ^ r)).trans
      (eq W (g ^ r))).symm)
end HodgeAtoms
