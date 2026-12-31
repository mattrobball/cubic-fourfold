module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fibre_square
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The leg of a pulled-back pointed prestable family into a pullback family,
induced by a morphism over an isomorphism of bases. -/
theorem qrrFibreLeg {S B T : Scheme.{0}} {n k : ℕ}
    (P : PointedPrestableFamily S n) (D : PointedPrestableFamily B k)
    (C : PointedPrestableFamily T k) (t : T ⟶ B)
    (b : S ≅ B) (i : P.total ⟶ D.total) (hi : i ≫ D.toBase = P.toBase ≫ b.hom)
    (π : C.total ⟶ D.total) (hc : IsPullback π C.toBase D.toBase t)
    (hm : ∀ j, C.marking j ≫ π = t ≫ D.marking j) :
    let u := t ≫ b.inv
    let p := pullback.fst P.toBase u
    ∃ l : (P.pullback u).total ⟶ C.total,
      l ≫ π = p ≫ i ∧ l ≫ C.toBase = (P.pullback u).toBase ∧
      Set.range l = π ⁻¹' Set.range i ∧
      ∀ a j, P.marking a ≫ i = b.hom ≫ D.marking j →
        (P.pullback u).marking a ≫ l = C.marking j := by
  have hw : (pullback.fst P.toBase (t ≫ b.inv) ≫ i) ≫ D.toBase
      = pullback.snd P.toBase (t ≫ b.inv) ≫ t := by
    rw [Category.assoc, hi, ← Category.assoc, pullback.condition, Category.assoc,
      Category.assoc t b.inv b.hom, Iso.inv_hom_id, Category.comp_id]
  set l : (P.pullback (t ≫ b.inv)).total ⟶ C.total :=
    hc.lift (pullback.fst P.toBase (t ≫ b.inv) ≫ i)
    (pullback.snd P.toBase (t ≫ b.inv)) hw with hl_def
  have hf : l ≫ π = pullback.fst P.toBase (t ≫ b.inv) ≫ i := hc.lift_fst _ _ _
  have hs : l ≫ C.toBase = pullback.snd P.toBase (t ≫ b.inv) := hc.lift_snd _ _ _
  refine ⟨l, hf, ?_, ?_, ?_⟩
  · exact hs.trans (P.pullback_toBase (t ≫ b.inv)).symm
  · have hsq : IsPullback (pullback.fst P.toBase (t ≫ b.inv)) (l ≫ C.toBase)
        (i ≫ D.toBase) t :=
      hs.symm ▸ qrrFibreSquare P.toBase D.toBase i b hi t
    have hpb : IsPullback l (pullback.fst P.toBase (t ≫ b.inv)) π i :=
      (IsPullback.of_bot hsq hf.symm hc).flip
    exact Stacks.Chow.range_eq_preimage_range_of_isPullback hpb
  · intro a j hij
    apply hc.hom_ext
    · calc ((P.pullback (t ≫ b.inv)).marking a ≫ l) ≫ π
          = (P.pullback (t ≫ b.inv)).marking a
              ≫ (pullback.fst P.toBase (t ≫ b.inv) ≫ i) :=
            (Category.assoc _ _ _).trans
              (congrArg ((P.pullback (t ≫ b.inv)).marking a ≫ ·) hf)
        _ = ((t ≫ b.inv) ≫ P.marking a) ≫ i :=
            (Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ i) (P.pullback_marking_fst _ _))
        _ = (t ≫ b.inv) ≫ (P.marking a ≫ i) := Category.assoc _ _ _
        _ = (t ≫ b.inv) ≫ (b.hom ≫ D.marking j) := by rw [hij]
        _ = t ≫ D.marking j := by
            rw [← Category.assoc, Category.assoc t b.inv b.hom, Iso.inv_hom_id,
              Category.comp_id]
        _ = C.marking j ≫ π := (hm j).symm
    · rw [Category.assoc, hs, P.pullback_marking_snd, C.marking_comp_toBase]

end HodgeAtoms
