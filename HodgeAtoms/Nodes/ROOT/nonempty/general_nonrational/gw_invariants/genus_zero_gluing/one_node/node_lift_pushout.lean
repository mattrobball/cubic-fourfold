module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.curve_gluing.section_gluing_node_singular
public import HodgeAtoms.Nodes.def.curve_gluing.section_gluing_pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.singular_locus_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.notMem_smoothLocus_of_iso_of_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.isPushout_iso_of_span_iso

public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_node_not_smooth
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

set_option linter.style.haveILetI false

namespace HodgeAtoms.Stack

universe u

theorem nodalPushoutLast
    {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1))
    (Q : PointedPrestableFamily S (n + 1))
    {X : Scheme.{u}} {fX : X ⟶ S}
    [LocallyOfFinitePresentation fX]
    {i : P.total ⟶ X} {j : Q.total ⟶ X}
    (h : IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) i j)
    (hi : i ≫ fX = P.toBase) (hj : j ≫ fX = Q.toBase)
    (pt : S) :
    i (P.marking (Fin.last m) pt) ∉ fX.smoothLocus := by
  let C := sectionGluingFamily P Q
  haveI : HasPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) :=
    hasPushout_of_isClosedImmersion _ _
  haveI : SyntomicOfRelativeDimension 1 (C.total ↘ S) := by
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
  have hx := sectionGluing_node_notMem_smoothLocus P Q pt
  -- Compare the given pushout with the canonical gluing pushout.
  obtain ⟨eP, he_inl, he_inr, he_inl_inv, he_inr_inv⟩ :=
    isPushout_iso_of_span_iso hC h (Iso.refl P.total) (by simp) rfl
  have he_inl' : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
      eP.hom = i := by simpa using he_inl
  -- `eP` is an isomorphism over `the base`.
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

theorem nodalPushoutSingular {S : Scheme.{0}} {n m k : ℕ}
    {P : PointedPrestableFamily S n} {Q : PointedPrestableFamily S m}
    {D : PointedPrestableFamily S k} {a : Fin n} {b : Fin m}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (po : IsPushout (P.marking a) (Q.marking b) l r)
    (hl : l ≫ D.toBase = P.toBase) (hr : r ≫ D.toBase = Q.toBase) (s : S) :
    l (P.marking a s) ∉ D.toBase.smoothLocus := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have h := a.isLt; omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have h := b.isLt; omega⟩
  haveI : PrestableFamily D.toBase := D.prestableFamily
  haveI : SyntomicOfRelativeDimension 1 D.toBase := PrestableFamily.syntomic D.toBase
  haveI : LocallyOfFinitePresentation D.toBase :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 D.toBase
  have hP : (P.reindex (Equiv.swap (Fin.last n') a).toEmbedding).marking (Fin.last n') =
      P.marking a := by
    rw [PointedPrestableFamily.reindex_marking, Equiv.toEmbedding_apply,
      Equiv.swap_apply_left]
  have hQ : (Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding).marking (Fin.last m') =
      Q.marking b := by
    rw [PointedPrestableFamily.reindex_marking, Equiv.toEmbedding_apply,
      Equiv.swap_apply_left]
  have hpo : IsPushout
      ((P.reindex (Equiv.swap (Fin.last n') a).toEmbedding).marking (Fin.last n'))
      ((Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding).marking (Fin.last m'))
      l r := by
    rw [hP, hQ]
    exact po
  have hi : l ≫ D.toBase =
      (P.reindex (Equiv.swap (Fin.last n') a).toEmbedding).toBase := hl
  have hj : r ≫ D.toBase =
      (Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding).toBase := hr
  rw [← hP]
  exact nodalPushoutLast
    (P.reindex (Equiv.swap (Fin.last n') a).toEmbedding)
    (Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding)
    (X := D.total) (fX := D.toBase) (i := l) (j := r) hpo hi hj s

end HodgeAtoms.Stack
