module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.general_comodule_action
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_presentation
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.spec_galois
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.torsor_orbit
import HodgeAtoms.Nodes.Concepts.affine_diagonalizable_torsor_retraction
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.AffineFppfFaithfullyFlat

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open scoped CategoryTheory.Obj MonObj

namespace HodgeAtoms.Stack

universe u

/-- On affine charts the identity weight projection for the actual torsor
action is induced by a base-linear retraction on global sections. -/
theorem affineSplitTorusTorsorGammaRetraction {R Λ : Type u} [CommRing R] [CommGroup Λ]
    {G U W : Over (Spec (CommRingCat.of R))} [GrpObj G]
    (e : G ≅ ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X) [IsMonHom e.hom]
    [IsAffine U.left] [IsAffine W.left] [ModObj G W]
    (π : W ⟶ U) [h : IsFppfGTorsor (G := G) π] :
    let A := Γ(W.left, ⊤)
    let alg : Algebra R A :=
      (W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    ∃ (i : W ≅ (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)))
      (inst : ComoduleAlgebra R (MonoidAlgebra R Λ) A)
      (ρ : A →+ Γ(U.left, ⊤)),
      i.hom.left = W.left.isoSpec.hom ∧
      @ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A _ _ _ _ _ inst =
        ModObj.ofIso e i ∧
      (∀ b a, ρ (π.left.appTop.hom b * a) = b * ρ a) ∧
      (∀ b, ρ (π.left.appTop.hom b) = b) ∧
      (letI := inst
       ∀ a, π.left.appTop.hom (ρ a) = Comodule.weightProj R Λ A 1 a) := by
  intro A alg
  let B := Γ(U.left, ⊤)
  letI : Algebra R B :=
    (U.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  letI : Algebra B A := π.left.appTop.hom.toAlgebra
  have hcomp : W.hom.appTop = U.hom.appTop ≫ π.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w π]
  haveI : IsScalarTower R B A := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact congrArg (fun f : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(W.left, ⊤) =>
      f.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) hcomp
  haveI := h.isFlat
  haveI := h.isSurjective
  haveI : Module.FaithfullyFlat B A :=
    Stacks.AlgebraicGeometry.faithfullyFlat_gamma_of_flat_of_surjective π.left rfl
  obtain ⟨i, hi⟩ := affine_over_presentation W
  obtain ⟨j, hj⟩ := affine_over_presentation U
  let m := ModObj.ofIso e i
  obtain ⟨inst, hm⟩ := HodgeAtoms.exists_comoduleAlgebra_specModObj_eq_gen
    (R := R) (Λ := Λ) (A := A) m
  letI := inst
  let p := (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A)).op
  have hp : i.hom ≫ p ≫ j.inv = π := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, Category.assoc, j.inv_hom_id, Category.comp_id]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, hi, hj]
    have hl : p.left = Spec.map π.left.appTop :=
      TauCeti.algSpec_map_left_ofAlgHom R (IsScalarTower.toAlgHom R B A)
    rw [hl]
    exact Scheme.isoSpec_hom_naturality π.left
  have ho := torsor_orbit_of_presentation π e i j p hp
  have hg := spec_action_coinvariants_galois (R := R) (H := MonoidAlgebra R Λ)
    (A := A) (B := B)
  dsimp only at hg
  rw [hm] at hg
  obtain ⟨hB, hinj⟩ := hg ho
  let ret := HodgeAtoms.affineDiagonalizableTorsorRetraction R Λ hB hinj
  refine ⟨i, inst, ret.val.toAddMonoidHom, hi, hm, ?_, ret.property.2, ret.property.1⟩
  intro b a
  change ret.val (algebraMap B A b * a) = b * ret.val a
  rw [← Algebra.smul_def]
  exact ret.val.map_smul b a

end HodgeAtoms.Stack
