module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_near
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_rigidity
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.pointed_prestable_marking_is_effective_cartier
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Basic.Complex.Basic
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A periodic pointed symmetry trivial on the marked germ of one
complex fibre is trivial near every point of that marking. -/
theorem bigJFixed_mark_rigidity (B : Over S) [PreconnectedSpace B.left]
    [IsLocallyNoetherian B.left] {n : ℕ} (C : PointedPrestableFamily B.left n)
    (e : C ≅ C) (ht : IsOfFinOrder (End.of e.hom.hom)) (a : Fin n)
    (s : Over.mk (𝟙 S) ⟶ B) :
    let X := C.pullback s.left
    let p := pullback.fst C.toBase s.left
    let x := X.marking a (IsLocalRing.closedPoint ℂ)
    let l := X.total.fromSpecStalk x
    l ≫ p ≫ e.hom.hom = l ≫ p →
    ∀ y : B.left, ∃ U : C.total.Opens, C.marking a y ∈ U ∧ U.ι ≫ e.hom.hom = U.ι := by
  intro X p x l fix
  have : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
  have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : IsClosedImmersion s.left :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id B.hom s.left (Over.w s)
  have : IsClosedImmersion (C.marking a) :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (C.marking_comp_toBase a)
  let v := End.of e.hom.hom
  have unit (z : C.total) : IsUnit (orderOf v : C.total.presheaf.stalk z) := by
    let u := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (C.toBase ≫ B.hom).appTop ≫
      C.total.presheaf.germ ⊤ z (by trivial)
    have ne : (orderOf v : ℂ) ≠ 0 := by exact_mod_cast ht.orderOf_pos.ne'
    simpa using (isUnit_iff_ne_zero.mpr ne).map u.hom
  have near := bigJFixed_fibre_near C.toBase e.hom.hom e.hom.hom_comp_toBase
    s.left (orderOf v) (pow_orderOf_eq_one v) x (unit _) fix
  have eq : p x = C.marking a (s.left (IsLocalRing.closedPoint ℂ)) :=
    congrArg (fun t : S ⟶ C.total => t (IsLocalRing.closedPoint ℂ))
      (C.pullback_marking_fst s.left a)
  apply bigJFixed_section_rigidity C.toBase e.hom.hom e.hom.hom_comp_toBase
    (C.marking a) (Stack.pointedPrestableMarking_isEffectiveCartier C a)
    (e.hom.marking_comp_hom a) (orderOf v) (pow_orderOf_eq_one v) (fun y => unit _)
    (s.left (IsLocalRing.closedPoint ℂ))
  rw [← eq]
  exact near
end HodgeAtoms
