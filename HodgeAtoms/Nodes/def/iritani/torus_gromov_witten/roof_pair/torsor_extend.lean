module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- A map from a torsor to a second torsor, equivariant along a homomorphism of groups,
extends uniquely along any equivariant map to a torsor under the target group on the same base. -/
theorem torsor_extend_along_changeGroup {S : Scheme.{u}} {G H U W V B C : Over S}
    [GrpObj G] [GrpObj H] [ModObj H U] [ModObj G W] [ModObj G V]
    {πU : U ⟶ B} {πW : W ⟶ B} {πV : V ⟶ C}
    [hU : IsFppfGTorsor (G := H) πU] [hW : IsFppfGTorsor (G := G) πW]
    [hV : IsFppfGTorsor (G := G) πV]
    (p : H ⟶ G) (m : U ⟶ W) (k : U ⟶ V) (j : B ⟶ C)
    (hm : (p ⊗ₘ m) ≫ γ[G, W] = γ[H, U] ≫ m) (hk : (p ⊗ₘ k) ≫ γ[G, V] = γ[H, U] ≫ k)
    (hmB : m ≫ πW = πU) (hkB : k ≫ πV = πU ≫ j) :
    ∃! n : W ⟶ V, m ≫ n = k ∧ n ≫ πV = πW ≫ j ∧ γ[G, W] ≫ n = G ◁ n ≫ γ[G, V] := by
  have pm {Z : Over S} (h : Z ⟶ H) (e : Z ⟶ U) : (h • e) ≫ m = (h ≫ p) • (e ≫ m) := by
    rw [Hom.smul_def, Hom.smul_def, Category.assoc, ← hm, ← Category.assoc, lift_map]
  have pk {Z : Over S} (h : Z ⟶ H) (e : Z ⟶ U) : (h • e) ≫ k = (h ≫ p) • (e ≫ k) := by
    rw [Hom.smul_def, Hom.smul_def, Category.assoc, ← hk, ← Category.assoc, lift_map]
  have cs {Y Z Z' : Over S} [ModObj G Y] (t : Z' ⟶ Z) (g : Z ⟶ G) (y : Z ⟶ Y) :
      t ≫ (g • y) = (t ≫ g) • (t ≫ y) := by
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]
  have piW {Z : Over S} (g : Z ⟶ G) (y : Z ⟶ W) : (g • y) ≫ πW = y ≫ πW := by
    rw [Hom.smul_def, Category.assoc, hW.actOver, lift_snd_assoc]
  have piV {Z : Over S} (g : Z ⟶ G) (y : Z ⟶ V) : (g • y) ≫ πV = y ≫ πV := by
    rw [Hom.smul_def, Category.assoc, hV.actOver, lift_snd_assoc]
  have over (T' : Over S) (t : T' ⟶ B) :
      letI := pullbackModObj πU t hU.actOver
      IsFppfGTorsor (G := H) (pullback.snd πU t) :=
    (QuotientStack.pullback_isFppfGTorsor t
      { E := U, π := πU, act := inferInstance, isTorsor := hU, eps := 𝟙 U,
        isEquivariant := ⟨by simp⟩ : QuotientStackObj H U B}).1
  have cancel (T' : Over S) (t : T' ⟶ B) {Z : Over S} (f f' : T' ⟶ Z)
      (h : pullback.snd πU t ≫ f = pullback.snd πU t ≫ f') : f = f' := by
    let := pullbackModObj πU t hU.actOver
    have := over T' t
    refine (IsFppfGTorsor.existsUnique_descend (G := H) (pullback.snd πU t)
      (pullback.snd πU t ≫ f) ?_).unique rfl h.symm
    rw [← Category.assoc, ← Category.assoc, IsFppfGTorsor.actOver (G := H)]
  let a : pullback πU πW ⟶ U := pullback.fst πU πW
  let b : pullback πU πW ⟶ W := pullback.snd πU πW
  have hab : (a ≫ m) ≫ πW = b ≫ πW := by
    rw [Category.assoc, hmB]
    exact pullback.condition
  obtain ⟨δ, hδ, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) πW (a ≫ m) b hab
  let g : pullback πU πW ⟶ V := δ • (a ≫ k)
  let := pullbackModObj πU πW hU.actOver
  have htor := over W πW
  have sa : γ[H, pullback πU πW] ≫ a = fst H (pullback πU πW) • (snd H (pullback πU πW) ≫ a) := by
    rw [Hom.smul_def]
    refine (pullback.lift_fst _ _ _).trans ?_
    congr 1
  have sb : γ[H, pullback πU πW] ≫ b = snd H (pullback πU πW) ≫ b := htor.actOver
  have hinv : γ[H, pullback πU πW] ≫ g = snd H (pullback πU πW) ≫ g := by
    have hu : ((γ[H, pullback πU πW] ≫ δ) * (fst H (pullback πU πW) ≫ p)) = snd H (pullback πU πW) ≫ δ := by
      refine (IsFppfGTorsor.existsUnique_smul_eq (G := G) πW (snd H (pullback πU πW) ≫ a ≫ m)
        (snd H (pullback πU πW) ≫ b) ?_).unique ?_ ?_
      · rw [Category.assoc, hab, Category.assoc]
      · rw [mul_smul, ← Category.assoc (snd H (pullback πU πW)) a m, ← pm, ← sa, Category.assoc, ← cs, hδ, sb]
      · rw [← cs, hδ]
    unfold g
    rw [cs, cs, ← Category.assoc _ a k, sa, pk, ← mul_smul, hu, Category.assoc]
  obtain ⟨n, hn, -⟩ := IsFppfGTorsor.existsUnique_descend (G := H) b g hinv
  have value {Z : Over S} (e : Z ⟶ U) (y : Z ⟶ W) (h : e ≫ πU = y ≫ πW) (ε : Z ⟶ G)
      (hε : ε • (e ≫ m) = y) : y ≫ n = ε • (e ≫ k) := by
    let t : Z ⟶ pullback πU πW := pullback.lift e y h
    have ta : t ≫ a = e := pullback.lift_fst _ _ _
    have tb : t ≫ b = y := pullback.lift_snd _ _ _
    have he : t ≫ δ = ε := by
      refine (IsFppfGTorsor.existsUnique_smul_eq (G := G) πW (e ≫ m) y ?_).unique ?_ hε
      · rw [Category.assoc, hmB, h]
      · rw [← ta, Category.assoc, ← cs, hδ, tb]
    rw [← tb, Category.assoc, hn]
    unfold g
    rw [cs, he, ← Category.assoc, ta]
  refine ⟨n, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h := value (𝟙 U) m (by rw [Category.id_comp, hmB]) 1 (by rw [one_smul, Category.id_comp])
    rw [h, one_smul, Category.id_comp]
  · apply cancel W πW
    change b ≫ n ≫ πV = b ≫ πW ≫ j
    rw [← Category.assoc, hn]
    unfold g
    rw [piV, Category.assoc, hkB, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ j) pullback.condition
  · apply cancel (G ⊗ W) (snd G W ≫ πW)
    let e := pullback.fst πU (snd G W ≫ πW)
    let z := pullback.snd πU (snd G W ≫ πW)
    change z ≫ _ = z ≫ _
    have hz : e ≫ πU = (z ≫ snd G W) ≫ πW := pullback.condition.trans (Category.assoc _ _ _).symm
    obtain ⟨ε, hε, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) πW (e ≫ m) (z ≫ snd G W)
      (by rw [Category.assoc, hmB, hz])
    have hl : z ≫ γ[G, W] = (z ≫ fst G W) • (z ≫ snd G W) := by
      rw [Hom.smul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    have hr : z ≫ G ◁ n ≫ γ[G, V] = (z ≫ fst G W) • ((z ≫ snd G W) ≫ n) := by
      rw [Hom.smul_def, ← Category.assoc]
      congr 1
      ext <;> simp
    rw [hr, value e _ hz ε hε, ← Category.assoc, hl,
      value e _ (by rw [piW, hz]) ((z ≫ fst G W) * ε) (by rw [mul_smul, hε]), mul_smul]
  · rintro n' ⟨h₁, -, h₃⟩
    apply cancel W πW
    change b ≫ n' = b ≫ n
    have en {Z : Over S} (c : Z ⟶ G) (y : Z ⟶ W) : (c • y) ≫ n' = c • (y ≫ n') := by
      rw [Hom.smul_def, Hom.smul_def, Category.assoc, h₃, ← Category.assoc]
      congr 1
      ext <;> simp
    rw [hn, ← hδ, en, Category.assoc, h₁]

end HodgeAtoms.Stack
