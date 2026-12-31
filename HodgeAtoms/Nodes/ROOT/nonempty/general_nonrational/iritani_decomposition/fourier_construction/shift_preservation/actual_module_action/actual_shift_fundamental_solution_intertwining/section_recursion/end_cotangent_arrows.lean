module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_conormal_eigen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
open Scheme.Modules
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Composing the eigenvector lifts with an intertwining map preserves
their characters and the prescribed values under the quotient. -/
theorem seidelEndEigenTransport {X : Scheme.{0}} {P M Q N : X.Modules}
    (α : P ⟶ M) (β : M ⟶ Q) (g : M ⟶ N)
    (A : M ⟶ M) (B : Q ⟶ Q) (d : N ⟶ N) (y : Γ(X, ⊤))
    (hg : g ≫ d = A ≫ g)
    (h : (α ≫ A = globalSectionsSmul _ y ≫ α) ∧
      ∀ (K : X.Modules) (r : Γ(X, ⊤)), IsUnit (r - y) →
        ∀ l : K ⟶ Q, l ≫ B = globalSectionsSmul K r ≫ l →
        ∃ m : K ⟶ M, m ≫ β = l ∧ m ≫ A = globalSectionsSmul K r ≫ m) :
    (α ≫ g ≫ d = globalSectionsSmul _ y ≫ α ≫ g) ∧
    ∀ (K : X.Modules) (r : Γ(X, ⊤)), IsUnit (r - y) →
      ∀ l : K ⟶ Q, l ≫ B = globalSectionsSmul K r ≫ l →
      ∃ m : K ⟶ M, m ≫ β = l ∧ m ≫ g ≫ d = globalSectionsSmul K r ≫ m ≫ g := by
  refine ⟨by rw [hg, ← Category.assoc, h.1, Category.assoc], ?_⟩
  intro K r hr l hl
  obtain ⟨m, hm, hm'⟩ := h.2 K r hr l hl
  exact ⟨m, hm, by rw [hg, ← Category.assoc, hm', Category.assoc]⟩

/-- Equivariance of the quotient to the fibre conormal after identifying
both pullbacks by the identity. -/
theorem seidelEndConormalQuotient (F W E : SmoothProjectiveComplexVariety)
    (s : F.over ⟶ W.over) (j : W.over ⟶ E.over)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion (s ≫ j).left]
    (u : E.over ⟶ E.over) (v : W.over ⟶ W.over)
    (caE : (s ≫ j).left ≫ u.left = 𝟙 _ ≫ (s ≫ j).left)
    (caW : s.left ≫ v.left = 𝟙 _ ≫ s.left)
    (caJ : j.left ≫ u.left = v.left ≫ j.left) :
    let i := s ≫ j
    let A : i.left.conormal.obj ⟶ i.left.conormal.obj :=
      (pullbackId F.scheme).inv.app i.left.conormal.obj ≫ conormalSquareMap caE
    let B : s.left.conormal.obj ⟶ s.left.conormal.obj :=
      (pullbackId F.scheme).inv.app s.left.conormal.obj ≫ conormalSquareMap caW
    let β := (pullbackId F.scheme).inv.app (s.left ≫ j.left).conormal.obj ≫
        conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.scheme) (q := j.left)
          (Category.id_comp (s.left ≫ j.left)).symm
    A ≫ β = β ≫ B := by
  intro i A B β
  have e : conormalSquareMap caE ≫ β = (pullback (𝟙 F.scheme)).map β ≫ conormalSquareMap caW :=
    (seidelEndConormalEquivariance s j u.left v.left caE caW caJ).2
  have hn : β ≫ (pullbackId F.scheme).inv.app s.left.conormal.obj =
      (pullbackId F.scheme).inv.app i.left.conormal.obj ≫ (pullback (𝟙 F.scheme)).map β :=
    (pullbackId F.scheme).inv.naturality β
  unfold A B
  rw [Category.assoc, e, ← Category.assoc]
  exact (congrArg (fun k => k ≫ conormalSquareMap caW) hn.symm).trans (Category.assoc _ _ _)

/-- The ordinary cotangent at a marked endpoint has a fixed section
of the quotient, the base conormal character, and lifts of all fibre
characters separated from the base. -/
theorem seidelEndCotangentArrows (F W E : SmoothProjectiveComplexVariety)
    (s : F.over ⟶ W.over) (j : W.over ⟶ E.over)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion (s ≫ j).left]
    (hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s.left)
    {P : Scheme.{0}} (π : E.scheme ⟶ P) (z : S ⟶ P) [IsClosedImmersion z]
    (sq : IsPullback j.left W.structureMap π z)
    (u : E.over ⟶ E.over) (v : W.over ⟶ W.over) (a : P ⟶ P)
    (ha : u.left ≫ π = π ≫ a)
    (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z)
    (x : Γ(S, ⊤)) (he : conormalSquareMap ca = conormalSquareMap cb ≫
      globalSectionsSmul z.conormal.obj x)
    (caE : (s ≫ j).left ≫ u.left = 𝟙 _ ≫ (s ≫ j).left)
    (caW : s.left ≫ v.left = 𝟙 _ ≫ s.left)
    (caJ : j.left ≫ u.left = v.left ≫ j.left) :
    let y := F.structureMap.appTop x
    let B : s.left.conormal.obj ⟶ s.left.conormal.obj :=
      (pullbackId F.scheme).inv.app s.left.conormal.obj ≫ conormalSquareMap caW
    IsUnit (y - 1) → IsIso (B - 𝟙 _) →
    let i := s ≫ j
    letI : F.scheme.Over S := ⟨F.structureMap⟩
    letI : E.scheme.Over S := ⟨E.structureMap⟩
    letI : i.left.IsOver S := ⟨i.w⟩
    letI : u.left.IsOver S := ⟨u.w⟩
    let Ω := E.scheme.relativeDifferentials ℂ
    let d := (pullbackCongr (caE.trans (Category.id_comp _)).symm).hom.app Ω ≫
        (pullbackComp i.left u.left).inv.app Ω ≫ (pullback i.left).map (cotangentMap ℂ u.left)
    let g := conormalToPullbackDifferentialsMap F.scheme E.scheme E.structureMap i.left
    let q := cotangentMap ℂ i.left
    let α := conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.scheme)
        (Category.comp_id (s.left ≫ j.left))
    let β := (pullbackId F.scheme).inv.app (s.left ≫ j.left).conormal.obj ≫
        conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.scheme) (q := j.left)
          (Category.id_comp (s.left ≫ j.left)).symm
    (∃ l : F.scheme.relativeDifferentials ℂ ⟶ (pullback i.left).obj Ω,
      l ≫ q = 𝟙 _ ∧ l ≫ d = l) ∧
    (α ≫ g ≫ d = globalSectionsSmul _ y ≫ α ≫ g) ∧
    ∀ (K : F.scheme.Modules) (r : Γ(F.scheme, ⊤)), IsUnit (r - y) →
      ∀ l : K ⟶ s.left.conormal.obj, l ≫ B = globalSectionsSmul K r ≫ l →
      ∃ m : K ⟶ i.left.conormal.obj, m ≫ β = l ∧ m ≫ g ≫ d = globalSectionsSmul K r ≫ m ≫ g := by
  intro y B hy hB i
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : E.scheme.Over S := ⟨E.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  let : u.left.IsOver S := ⟨u.w⟩
  intro Ω d g q α β
  have : Smooth E.structureMap := E.smooth
  have : Smooth F.structureMap := F.smooth
  have : IsProjective E.structureMap := E.projective
  have : IsProjective F.structureMap := F.projective
  let A : i.left.conormal.obj ⟶ i.left.conormal.obj :=
    (pullbackId F.scheme).inv.app i.left.conormal.obj ≫ conormalSquareMap caE
  have hpair := seidelEndConormalEigen s j hs π z sq u.left v.left a v.w ha ca cb x he caE caW caJ
  have hα := hpair.1
  have hg : g ≫ d = A ≫ g := by
    unfold A
    rw [Category.assoc]
    exact bigJFixed_conormal_naturality E F i u caE
  refine ⟨?_, seidelEndEigenTransport α β g A B d y hg hpair⟩
  · refine (conormalSequence_shortExact_locallySplit s.left j.left hs).elim ?_
    intro w hws
    refine (conormalSequence_fixedQuotient F.scheme E.scheme E.structureMap
      F.structureMap i.left i.w).elim ?_
    intro w' hsq
    have hb : A ≫ β = β ≫ B := seidelEndConormalQuotient F W E s j u v caE caW caJ
    exact seidelEndInvariantSection α β w hws.1 g q w' hsq.1 y hy A B d hα hb hB hg
      (hsq.2 u.left u.w (caE.trans (Category.id_comp _)))

end HodgeAtoms
