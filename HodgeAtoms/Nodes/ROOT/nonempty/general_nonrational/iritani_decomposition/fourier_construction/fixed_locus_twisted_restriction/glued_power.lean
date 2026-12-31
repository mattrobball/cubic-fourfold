module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_period
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api
import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry Opposite
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

theorem bigJFixed_glued_power {Y : Scheme.{0}} {q : Y ⟶ S}
    {H : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (α : TargetPresheafAction q H)
    {B : Over S} {n : ℕ} (ξ : MarkedMapObject q B.hom n)
    [IsNoetherian ξ.of.obj.curve.total] {m : Fin 2 → ℕ}
    (P : ∀ w, MarkedMapObject q B.hom (m w + 1)) :
    let fam := fun {k} (M : MarkedMapObject q B.hom k) =>
      (⟨B,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor q k))
    let G := ξ.of.obj
    let A := fun w => (P w).of.obj
    ∀ {e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n}
    (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam ξ)),
    d.baseLeft = Iso.refl B → d.baseRight = Iso.refl B →
    ∀ (g : H.obj (op B)) (k : ℕ), k ≠ 0 → ∀ φ : G.curve ≅ G.curve,
    φ.hom.hom ≫ G.map = G.map ≫ (α.act B (g ^ k)).hom →
    ∀ w, ∃ r : ℕ, r ≠ 0 ∧ ∃ z : (A w).curve ≅ (A w).curve,
      z.hom.hom ≫ (A w).map = (A w).map ≫ (α.act B (g ^ r)).hom := by
  intro fam G A mks d bl br g k hk φ hφ w
  obtain ⟨N,hN,comp⟩ := bigJFixed_component_power (X := G.curve.total)
  let C := G.curve
  let e := Aut.of φ
  let P' : Aut C →* Aut C.total := {
    toFun := fun a => Aut.of (asIso a.asIso.hom.hom)
    map_one' := by apply Aut.ext; apply Iso.ext; rfl
    map_mul' := by intro a b; apply Aut.ext; apply Iso.ext; rfl }
  have c := comp (P' e) 1
  rw [Nat.mul_one,← map_pow] at c
  have power (i : ℕ) : (e ^ i).asIso.hom.hom ≫ G.map =
      G.map ≫ (α.act B ((g ^ k) ^ i)).hom := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero,α.act_one,Category.comp_id]
      exact Category.id_comp _
    | succ i ih =>
      rw [pow_succ' e,pow_succ' (g ^ k),α.act_mul]
      change ((e ^ i).asIso.hom.hom ≫ φ.hom.hom) ≫ _ = _
      rw [Category.assoc,hφ,← Category.assoc,ih,Category.assoc]
  obtain ⟨z,hz,-⟩ := bigJFixed_glued_restrict ξ P d bl br
    (End.of (α.act B ((g ^ k) ^ N)).hom) (e ^ N).asIso (power N)
    (bigJFixed_open_power (P' (e ^ N)).asIso c) w
  refine ⟨k*N,mul_ne_zero hk hN.ne',z,?_⟩
  rw [pow_mul]
  exact hz
end HodgeAtoms
