module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.isogeny_factorization
import Mathlib.AlgebraicGeometry.ResidueField

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace HodgeAtoms.TorusReparametrizations

/-- For the Nth-power stage, a label killed by a refinement admits, above
each point, an Nth root of finite order killed by the evaluation isogeny. -/
theorem exists_stage_kernel_roots {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (N : ℕ) (hN : 0 < N) :
    ∃ i : TorusReparametrizations T, ∀ (j : TorusReparametrizations T) (a : i ⟶ j)
      (V : Over S) (k : j.presheaf.obj (op V)), ((refine a).app (op V)).hom k = 1 →
      ∀ v : V.left, ∃ (W : Over S) (p : W ⟶ V), v ∈ Set.range p.left ∧
        ∃ l : j.presheaf.obj (op W), l ^ N = (j.presheaf.map p.op).hom k ∧
          (j.overTarget.app (op W)).hom l = 1 ∧ ∃ m : ℕ, 0 < m ∧ l ^ m = 1 := by
  have := hT.isCommMonObj
  have := hT.locallyOfFinitePresentation
  let n : LocallyConstant S ℕ := LocallyConstant.const S N
  let i : TorusReparametrizations T :=
    op ⟨Over.mk (locallyConstantPow T n), hT, hT.isIsogeny_locallyConstantPow n (fun _ => hN)⟩
  refine ⟨i, ?_⟩
  intro j a V k hk v
  let G := j.unop.obj.left
  have hG : IsSplitTorusOver G := j.unop.property.1
  have := hG.isCommMonObj
  have := hG.locallyOfFinitePresentation
  let r := locallyConstantPow G n
  have : Surjective r.hom.hom.left :=
    (hG.isIsogeny_locallyConstantPow n (fun _ => hN)).surjective
  let s : V ⟶ G.X := k
  let Q := pullback s.left r.hom.hom.left
  let f : Q ⟶ V.left := pullback.fst s.left r.hom.hom.left
  have hf : Surjective f := inferInstance
  obtain ⟨q, hq⟩ := hf.surj v
  let d := Q.fromSpecResidueField q
  let W : Over S := Over.mk (d ≫ f ≫ V.hom)
  let p : W ⟶ V := Over.homMk (d ≫ f) (Category.assoc _ _ _)
  let l : W ⟶ G.X := Over.homMk (d ≫ pullback.snd s.left r.hom.hom.left) (by
    change (_ ≫ _) ≫ G.X.hom = d ≫ f ≫ V.hom
    rw [Category.assoc, ← Over.w r.hom.hom, ← Category.assoc (pullback.snd _ _),
      ← pullback.condition, Category.assoc, Over.w s])
  have hp (w : W.left) : p.left w = v := by
    change (d ≫ f) w = v
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hq]
  have hl : l ^ N = p ≫ s := by
    rw [← comp_locallyConstantPow G n W N (fun _ => rfl)]
    apply Over.OverMorphism.ext
    change (d ≫ pullback.snd s.left r.hom.hom.left) ≫ r.hom.hom.left = (d ≫ f) ≫ s.left
    rw [Category.assoc, ← pullback.condition, Category.assoc]
  let x : j.presheaf.obj (op W) := l
  have hx : x ^ N = (j.presheaf.map p.op).hom k := hl
  have h1 : (j.overTarget.app (op W)).hom x = 1 := by
    rw [← refine_overTarget a]
    let y := ((refine a).app (op W)).hom x
    have hy : (i.overTarget.app (op W)).hom y = y ^ N :=
      comp_locallyConstantPow T n W N (fun _ => rfl) y
    change (i.overTarget.app (op W)).hom y = 1
    rw [hy, show y ^ N = ((refine a).app (op W)).hom (x ^ N) from
      (map_pow _ x N).symm, hx]
    have e := ConcreteCategory.congr_hom ((refine a).naturality p.op) k
    rw [GrpCat.comp_apply, GrpCat.comp_apply, hk, map_one] at e
    exact e
  refine ⟨W, p, ⟨_, hp (IsLocalRing.closedPoint (Q.residueField q))⟩, x, hx, h1, ?_⟩
  obtain ⟨b, σ, hb, hσ, -⟩ := exists_comp_eq_locallyConstantPow j.unop.obj.hom j.unop.property.2
  have hw (w : W.left) : b (W.hom w) = b (V.hom v) := by
    rw [← Over.w p, Scheme.Hom.comp_apply, hp]
  refine ⟨b (V.hom v), hb _, ?_⟩
  have h2 : (yonedaGrp.map (j.unop.obj.hom ≫ σ)).app (op W) x = 1 := by
    rw [yonedaGrp.map_comp, NatTrans.comp_app]
    change (yonedaGrp.map σ).app (op W) ((j.overTarget.app (op W)).hom x) = 1
    rw [h1, map_one]
  rw [hσ] at h2
  exact (comp_locallyConstantPow G b W _ hw l).symm.trans h2

end HodgeAtoms.TorusReparametrizations
