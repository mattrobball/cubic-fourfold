module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_glued
import TauCeti.AlgebraicGeometry.Noetherian
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

theorem bigJFixed_power_pieces {Y : Scheme.{0}} {f : Y ⟶ S} {T : Grp (Over S)}
    (A : TargetPresheafAction f (yonedaGrp.obj T))
    {U : Over S} {n l k : ℕ} (F : MarkedMapObject f U.hom n)
    (P : MarkedMapObject f U.hom (l+1)) (Q : MarkedMapObject f U.hom (k+1)) :
    let fam := fun {m} (M : MarkedMapObject f U.hom m) =>
      (⟨U,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f m))
    ∀ {e : OneNodeMarks (Fin.last l) (Fin.last k) ≃ Fin n}
      (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam P) (fam Q) (fam F)),
    d.baseLeft = Iso.refl U → d.baseRight = Iso.refl U →
    BigJFixedPowerSymmetry A F → BigJFixedPowerSymmetry A P ∧ BigJFixedPowerSymmetry A Q := by
  intro fam e d bl br h
  let m := ![l,k]
  let R : ∀ j : Fin 2, MarkedMapObject f U.hom (m j + 1) :=
    Fin.cons P (Fin.cons Q (fun i => Fin.elim0 i))
  suffices hv : ∀ j, BigJFixedPowerSymmetry A (R j) from ⟨hv 0,hv 1⟩
  intro j
  constructor
  intro W _ π g
  let B := (markedMapPull f n π).obj F
  let C := fun i => (markedMapPull f (m i + 1) π).obj (R i)
  have : IsNoetherian B.of.obj.curve.total := isNoetherian_of_finiteType B.of.obj.curve.toBase
  obtain ⟨c,cl,cr,-⟩ := bigJFixed_pull_glued P Q F π d bl br
  obtain ⟨r,hr,z,hz⟩ := h.lift W π g
  exact bigJFixed_glued_power A B (m := m) C (e := e) c cl cr g r hr z hz j
end HodgeAtoms
