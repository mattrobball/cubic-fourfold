module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Away from the glued marking, a point of the left piece is smooth over the field
if and only if its image in the glued curve is smooth over the field. -/
theorem qrrSmoothOffNode
    {K : Type} [Field K] [IsAlgClosed K] {n m k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    {D : PointedPrestableFamily (Spec (.of K)) k}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r) (x : P.total) (hx : x ∉ Set.range (P.marking a)) :
    x ∈ P.toBase.smoothLocus ↔ l x ∈ D.toBase.smoothLocus := by
  classical
  obtain ⟨hlc, hrc, hpb, -⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K))
    (Z := Spec (.of K)) (X := P.total) (Y := Q.total) (P := D.total)
    (i := P.marking a) (j := Q.marking b) (a := l) (b := r) c.po
  haveI : IsClosedImmersion l := hlc
  haveI : IsClosedImmersion r := hrc
  constructor
  · intro hxP
    have hx' : x ∈ (l ≫ D.toBase).smoothLocus := by
      rw [Hironaka.Resolution.smoothLocus_congr c.left]
      exact hxP
    exact Stack.A7 (S := Spec (.of K)) (Z := Spec (.of K)) (X := P.total)
      (Y := Q.total) (P := D.total) (i := P.marking a) (j := Q.marking b)
      (a := l) (b := r) c.po D.toBase x hx' hx
  · intro hxD
    let U : D.total.Opens := ⟨(Set.range ⇑r)ᶜ,
      isOpen_compl_iff.mpr (inferInstance : IsClosedImmersion r).isClosedEmbedding.2⟩
    have hrU : r ⁻¹ᵁ U = ⊥ := by
      ext y
      simp [U]
    have hlxU : l x ∈ U := by
      show l x ∉ Set.range ⇑r
      rintro ⟨y, hxy⟩
      obtain ⟨z, hz1, hz2⟩ :=
        AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := l) (g := r)
          x y hxy.symm
      have hweq : P.marking a (hpb.isoPullback.inv z) = x := by
        rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz1]
      exact hx ⟨hpb.isoPullback.inv z, hweq⟩
    haveI : IsIso (l ∣_ U) :=
      Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot
        c.po U hrU
    let V : P.total.Opens := l ⁻¹ᵁ U
    let xV : V.toScheme := ⟨x, hlxU⟩
    have hVx : V.ι xV = x := by
      rw [Scheme.Opens.ι_apply]
    have hmap1 : V.ι ≫ (l ≫ D.toBase) = (l ∣_ U) ≫ (U.ι ≫ D.toBase) := by
      rw [← Category.assoc V.ι l D.toBase, ← Category.assoc (l ∣_ U) U.ι D.toBase,
        morphismRestrict_ι l U]
    have hpt : U.ι ((l ∣_ U) xV) = l x := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι l U, Scheme.Hom.comp_apply, hVx]
    have hyU : ((l ∣_ U) xV) ∈ (U.ι ≫ D.toBase).smoothLocus := by
      rw [← Scheme.Hom.preimage_smoothLocus_eq U.ι D.toBase]
      show U.ι ((l ∣_ U) xV) ∈ D.toBase.smoothLocus
      rw [hpt]
      exact hxD
    have hx2 : xV ∈ ((l ∣_ U) ≫ (U.ι ≫ D.toBase)).smoothLocus := by
      rw [← Scheme.Hom.preimage_smoothLocus_eq (l ∣_ U) (U.ι ≫ D.toBase)]
      exact hyU
    have hxV : xV ∈ (V.ι ≫ (l ≫ D.toBase)).smoothLocus := by
      rw [Hironaka.Resolution.smoothLocus_congr hmap1]
      exact hx2
    rw [← Scheme.Hom.preimage_smoothLocus_eq V.ι (l ≫ D.toBase)] at hxV
    have hxV' : V.ι xV ∈ (l ≫ D.toBase).smoothLocus := hxV
    rw [hVx, Hironaka.Resolution.smoothLocus_congr c.left] at hxV'
    exact hxV'

end HodgeAtoms
