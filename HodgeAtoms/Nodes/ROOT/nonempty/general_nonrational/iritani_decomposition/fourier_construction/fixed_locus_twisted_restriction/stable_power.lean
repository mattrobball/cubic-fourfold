module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_uniform
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.isogeny_presheaf.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.compare.api
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

open AlgebraicTopology.Singular
theorem TorusReparametrizations.ofIsogeny_factor {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    (c : T ⟶ T) (hc : TauCeti.GroupScheme.IsIsogeny c) :
    let i := TorusReparametrizations.ofIsogeny c hT hc
    ∃ p : i.presheaf ⟶ yonedaGrp.obj T, i.overTarget = p ≫ yonedaGrp.map c := by
  intro i
  have eq := TorusReparametrizations.ofIsogeny_presheafIso_inv_overTarget c hT hc
  have aux : ∀ (H : Grp (Over S)) (e : H = T),
      ∃ q : yonedaGrp.obj H ⟶ yonedaGrp.obj T,
      cast (congrArg (fun K => yonedaGrp.obj K ⟶ yonedaGrp.obj T) e.symm)
        (yonedaGrp.map c) = q ≫ yonedaGrp.map c := by
    rintro _ rfl
    exact ⟨𝟙 _, (Category.id_comp _).symm⟩
  obtain ⟨q,hq⟩ := aux _ (TorusReparametrizations.source_ofIsogeny c hT hc)
  refine ⟨i.presheafIso.hom ≫ q, ?_⟩
  rw [Category.assoc, ← hq, ← eq]
  exact (Iso.hom_inv_id_assoc i.presheafIso _).symm

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem stableMapFixed_of_power (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (U : Over S) [IsNoetherian U.left] (x : X.stack.val.obj ⟨op U⟩)
      (b : T ⟶ T), TauCeti.GroupScheme.IsIsogeny b →
    (letI := CategoryTheory.Mod.scalarRestriction b.hom.hom Y.over
     BigJFixedPowerSymmetry (TargetPresheafAction.ofModObj T Y.over) x.obj) →
    ∃ i : TorusReparametrizations T,
      (HomotopyFixedFiber.evaluateToFiber i.overTarget X.action U).essImage x := by
  intro X U _ x b hb h
  have act := TargetPresheafAction.ofModObj_act_scalarRestriction_hom T T b Y.over
  let A := letI := CategoryTheory.Mod.scalarRestriction b.hom.hom Y.over
           TargetPresheafAction.ofModObj T Y.over
  have : LocallyOfFinitePresentation (T).X.hom := hT.locallyOfFinitePresentation
  have : IsCommMonObj (T).X := hT.isCommMonObj
  obtain ⟨r,hr,sym⟩ := bigJFixed_power_uniform A x.obj h
  let k : LocallyConstant (S) ℕ := LocallyConstant.const _ r
  let c := locallyConstantPow T k ≫ b
  have hc : TauCeti.GroupScheme.IsIsogeny c :=
    (hT.isIsogeny_locallyConstantPow k (fun _ => Nat.pos_of_ne_zero hr)).comp hb
  let i := TorusReparametrizations.ofIsogeny c hT hc
  obtain ⟨p,hp⟩ := TorusReparametrizations.ofIsogeny_factor hT c hc
  refine ⟨i,stableMapFixed_of_symmetry Y hT n β U x i ?_⟩
  intro W π g G
  let t : W ⟶ (T).X := (p.app (op W)).hom g
  obtain ⟨z,hz⟩ := sym W π t
  refine ⟨z,?_⟩
  rw [hp]
  change z.hom.hom ≫ G.of.obj.map = G.of.obj.map ≫
    ((TargetPresheafAction.ofModObj T Y.over).act W (t ≫ c.hom.hom)).hom
  dsimp only [c]
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_locallyConstantPow _ k W r (fun _ => rfl)]
  exact hz.trans (congrArg (fun a => G.of.obj.map ≫ a) (act W (t ^ r)))
end HodgeAtoms
