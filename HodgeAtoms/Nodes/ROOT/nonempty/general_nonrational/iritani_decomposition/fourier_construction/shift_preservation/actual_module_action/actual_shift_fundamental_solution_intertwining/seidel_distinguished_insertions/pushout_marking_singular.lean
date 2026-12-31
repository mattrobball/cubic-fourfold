module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.curve_gluing.section_gluing_node_singular
public import HodgeAtoms.Nodes.def.curve_gluing.section_gluing_pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.singular_locus_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.notMem_smoothLocus_of_iso_of_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.isPushout_iso_of_span_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

set_option linter.style.haveILetI false

namespace HodgeAtoms

universe u

/-- Let `P` be an `(m+1)`-pointed and `Q` an `(n+1)`-pointed prestable family over `Spec R`.
Suppose `X` is a scheme over `Spec R`, locally of finite presentation over it, and `i : P.total ⟶ X`,
`j : Q.total ⟶ X` form a pushout of the two last markings, compatible with the structure maps.
Then the image in `X` of the last marking of `P` is not in the smooth locus of `X` over
`Spec R`. The proof identifies the gluing with `sectionGluingFamily P Q`, applies
`sectionGluing_node_singular` to get the singular-locus factorization of the junction point, uses
`notMem_smoothLocus_of_factor_singularLocus`, and transports this across the pushout isomorphism
with `notMem_smoothLocus_of_iso_of_over`. -/
theorem notMem_smoothLocus_of_isPushout_marking
    {R : Type u} [CommRing R] {m n : ℕ}
    (P : PointedPrestableFamily (Spec (.of R)) (m + 1))
    (Q : PointedPrestableFamily (Spec (.of R)) (n + 1))
    {X : Scheme.{u}} {fX : X ⟶ Spec (.of R)}
    [LocallyOfFinitePresentation fX]
    {i : P.total ⟶ X} {j : Q.total ⟶ X}
    (h : IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) i j)
    (hi : i ≫ fX = P.toBase) (hj : j ≫ fX = Q.toBase)
    (pt : Spec (.of R)) :
    i (P.marking (Fin.last m) pt) ∉ fX.smoothLocus := by
  let C := sectionGluingFamily P Q
  haveI : HasPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) :=
    hasPushout_of_isClosedImmersion _ _
  haveI : SyntomicOfRelativeDimension 1 (C.total ↘ Spec (.of R)) := by
    change SyntomicOfRelativeDimension 1 C.toBase
    exact TauCeti.AlgebraicGeometry.PrestableFamily.syntomic C.toBase
  haveI : SyntomicOfRelativeDimension 1 C.toBase :=
    TauCeti.AlgebraicGeometry.PrestableFamily.syntomic C.toBase
  haveI : LocallyOfFinitePresentation C.toBase :=
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 C.toBase
  let hC : IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n))
      (pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)))
      (pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n))) :=
    (sectionGluing_pushout P Q).1
  -- The singular point of `sectionGluingFamily P Q` is the image of the last marking of `P`.
  obtain ⟨y, hy⟩ := sectionGluing_node_singular P Q
  have hx0 := notMem_smoothLocus_of_factor_singularLocus C.total
    (P.marking (Fin.last m) ≫
      pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))) y hy pt
  have hx0' : (P.marking (Fin.last m) ≫
      pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))) pt ∉
      C.toBase.smoothLocus := hx0
  have hx : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
      (P.marking (Fin.last m) pt) ∉ C.toBase.smoothLocus := by
    have hptcomp : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
        (P.marking (Fin.last m) pt) =
        (P.marking (Fin.last m) ≫
          pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))) pt := by
      rw [Scheme.Hom.comp_apply]
    rw [hptcomp]
    exact hx0'
  -- Compare the given pushout with the canonical gluing pushout.
  obtain ⟨eP, he_inl, he_inr, he_inl_inv, he_inr_inv⟩ :=
    isPushout_iso_of_span_iso hC h (Iso.refl P.total) (by simp) rfl
  have he_inl' : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
      eP.hom = i := by simpa using he_inl
  -- `eP` is an isomorphism over `Spec R`.
  have hbase_inl : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
      C.toBase = P.toBase := by
    dsimp [C, sectionGluingFamily, sectionGluingOver]
    exact pushout.inl_desc _ _ _
  have hbase_inr : pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
      C.toBase = Q.toBase := by
    dsimp [C, sectionGluingFamily, sectionGluingOver]
    exact pushout.inr_desc _ _ _
  have he : eP.hom ≫ fX = C.toBase := by
    apply hC.hom_ext
    · rw [← Category.assoc, he_inl']
      exact hi.trans hbase_inl.symm
    · rw [← Category.assoc, he_inr]
      exact hj.trans hbase_inr.symm
  have hres := notMem_smoothLocus_of_iso_of_over C.toBase fX eP he hx
  have hpt : eP.hom (pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
      (P.marking (Fin.last m) pt)) = i (P.marking (Fin.last m) pt) := by
    change (pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫ eP.hom)
      (P.marking (Fin.last m) pt) = i (P.marking (Fin.last m) pt)
    rw [he_inl']
  exact hpt ▸ hres

end HodgeAtoms
