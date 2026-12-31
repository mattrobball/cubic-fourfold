module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_rigidity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_root
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.SplitTorus
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (groupScheme ℂ (ULift.{0} (Fin 1)))

set_option backward.isDefEq.respectTransparency false in
/-- Suppose the torsion lifts on a connected prestable family restrict on
one fibre to automorphisms of a stable map. Divisibility and rigidity make
the whole map land in the fixed functor, even over a nonreduced base. -/
theorem bigJFixed_central_family (U Y : Over S) [IsSeparated Y.hom] [ModObj T Y]
    (m : U ⟶ Y) {B : Scheme.{0}} [IsLocallyNoetherian B] [PreconnectedSpace B]
    (p : U.left ⟶ B) [PrestableFamily p] (s : B)
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) (hξ : ξ.of.obj.IsStableMap)
    (j : ξ.of.obj.curve.total ≅ p.fiber s)
    (lift : ∀ g : Over.mk (𝟙 S) ⟶ T, IsOfFinOrder g →
      ∃ (e : U ⟶ U) (φ : Aut ξ), e.left ≫ p = p ∧ IsOfFinOrder (End.of e.left) ∧
        e ≫ m = (toUnit U ≫ g) • m ∧
        (j.hom ≫ p.fiberι s) ≫ e.left =
          φ.asIso.hom.iso.hom.hom.curve.hom ≫ j.hom ≫ p.fiberι s) :
    m ∈ (fixedPointFunctor T Y).obj (op U) := by
  have : Finite (Aut ξ) := bigJFixed_finite_aut ξ hξ
  let N := Nat.card (Aut ξ)
  apply bigJFixed_torsion_family
  intro g hg
  obtain ⟨l,hl,hlg⟩ := bigJFixed_torus_root g hg N Nat.card_pos
  obtain ⟨e,φ,he,ht,hm,hj⟩ := lift l hl
  let v := End.of e.left
  let P : Aut ξ →* End ξ.of.obj.curve.total := {
    toFun := fun a => End.of a.asIso.hom.iso.hom.hom.curve.hom
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have pow (k : ℕ) : (v ^ k).asHom ≫ p = p ∧
      (j.hom ≫ p.fiberι s) ≫ (v ^ k).asHom =
        (P (φ ^ k)).asHom ≫ j.hom ≫ p.fiberι s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ v,pow_succ φ,map_mul,End.mul_asHom,End.mul_asHom]
      constructor
      · rw [Category.assoc,ih.1]; exact he
      · rw [← Category.assoc,hj,Category.assoc,ih.2,Category.assoc]; rfl
  have hf : p.fiberι s ≫ (v ^ N).asHom = p.fiberι s := by
    apply (cancel_epi j.hom).mp
    rw [← Category.assoc,(pow N).2,show φ ^ N = 1 from pow_card_eq_one',map_one,
      End.one_asHom,Category.id_comp]
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian p
  have : ∀ t, IsReduced (p.fiber t) :=
    fun t => Stack.isReduced_of_prestableFamily_field _ (p.fiberToSpecResidueField t)
  have idpow : (v ^ N).asHom = 𝟙 U.left := by
    apply bigJFixed_family_rigidity p _ (pow N).1 s hf (orderOf v)
    · change (v ^ N) ^ orderOf v = 1
      rw [← pow_mul,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
    · intro x
      let a := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ U.hom.appTop ≫
        U.left.presheaf.germ ⊤ x (by trivial)
      have hne : (orderOf v : ℂ) ≠ 0 := by exact_mod_cast ht.orderOf_pos.ne'
      simpa using (isUnit_iff_ne_zero.mpr hne).map a.hom
  have act (k : ℕ) : ((End.of e) ^ k).asHom.left = (v ^ k).asHom ∧
      ((End.of e) ^ k).asHom ≫ m = (toUnit U ≫ l) ^ k • m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' v,End.mul_asHom,End.mul_asHom,Over.comp_left,ih.1]
      refine ⟨rfl,?_⟩
      rw [Category.assoc,hm,ModObj.comp_smul,← Category.assoc,comp_toUnit,ih.2,
        pow_succ',mul_smul]
  have eid : ((End.of e) ^ N).asHom = 𝟙 U :=
    Over.OverMorphism.ext ((act N).1.trans idpow)
  rw [← hlg,MonObj.comp_pow,← (act N).2,eid,Category.id_comp]

end HodgeAtoms
