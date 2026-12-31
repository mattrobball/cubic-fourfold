module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.affine_joining_point
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- On the complement of the diagonal in the square of projective five-space, the joining-line
map to the Grassmannian is a morphism that classifies the span of the two points. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification.joining_map"]
theorem line_space_incidence_joining_map
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen.toScheme
    let openImm : Inc ⟶ Prod := Uopen.ι
    ∃ j : Inc ⟶ G,
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j := by
  classical
  dsimp only
  let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
  let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
  let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
    ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
  let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
  let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
  let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
    isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
  let Inc : Scheme.{0} := Uopen.toScheme
  let openImm : Inc ⟶ Prod := Uopen.ι
  let baseHom {A : CommRingCat.{0}} (a : Spec A ⟶ Inc) : CommRingCat.of ℂ ⟶ A :=
    (Spec.map_surjective (a ≫ openImm ≫ CategoryTheory.Limits.pullback.fst _ _ ≫ toBaseP5)).choose
  have hbaseHom {A : CommRingCat.{0}} (a : Spec A ⟶ Inc) :
      Spec.map (baseHom a) = a ≫ openImm ≫ CategoryTheory.Limits.pullback.fst _ _ ≫ toBaseP5 :=
    (Spec.map_surjective _).choose_spec
  let algOf {A : CommRingCat.{0}} (a : Spec A ⟶ Inc) : Algebra ℂ A :=
    (baseHom a).hom.toAlgebra
  let Nof {A : CommRingCat.{0}} (a : Spec A ⟶ Inc) :
      letI : Algebra ℂ A := algOf a
      Module.Grassmannian A (A ⊗[ℂ] V) (Module.finrank ℂ V - 2) :=
    letI : Algebra ℂ A := algOf a
    (joining_affine_point hV b A a (hbaseHom a).symm).exists.choose
  have hNof {A : CommRingCat.{0}} (a : Spec A ⟶ Inc) :=
    letI : Algebra ℂ A := algOf a
    (joining_affine_point hV b A a (hbaseHom a).symm).exists.choose_spec
  let F : ∀ {A : CommRingCat.{0}}, (Spec A ⟶ Inc) → (Spec A ⟶ G) := fun {A} a =>
    letI : Algebra ℂ A := algOf a
    Module.Grassmannian.toSchemeHom (Nof a)
  have hF : ∀ {A B : CommRingCat.{0}} (φ : Spec B ⟶ Spec A) (a : Spec A ⟶ Inc),
      F (φ ≫ a) = φ ≫ F a := by
    intro A B φ a
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective φ
    let _ : Algebra ℂ A := algOf a
    let _ : Algebra ℂ B := algOf (Spec.map ψ ≫ a)
    have hcomm : ∀ c : ℂ, ψ.hom ((baseHom a).hom c) = (baseHom (Spec.map ψ ≫ a)).hom c := by
      have hspec : Spec.map (baseHom a ≫ ψ) = Spec.map (baseHom (Spec.map ψ ≫ a)) := by
        rw [Spec.map_comp, hbaseHom a, hbaseHom (Spec.map ψ ≫ a), Category.assoc]
      have hring := Spec.map_injective hspec
      intro c
      exact ConcreteCategory.congr_hom hring c
    let ψAlg : A →ₐ[ℂ] B := { toRingHom := ψ.hom, commutes' := hcomm }
    have huniq : Nof (Spec.map ψ ≫ a) = Module.Grassmannian.map ψAlg (Nof a) := by
      refine (joining_affine_point hV b B (Spec.map ψ ≫ a)
          (hbaseHom (Spec.map ψ ≫ a)).symm).unique (hNof (Spec.map ψ ≫ a)) ?_
      intro C _ _ f x y hx hy hfst hsnd
      rw [← Module.Grassmannian.map_comp]
      apply hNof a C (f.comp ψAlg) x y hx hy
      · have hcomp : CommRingCat.ofHom (f.comp ψAlg).toRingHom =
            ψ ≫ CommRingCat.ofHom f.toRingHom := rfl
        rw [hcomp, Spec.map_comp, Category.assoc]
        simpa [Category.assoc] using hfst
      · have hcomp : CommRingCat.ofHom (f.comp ψAlg).toRingHom =
            ψ ≫ CommRingCat.ofHom f.toRingHom := rfl
        rw [hcomp, Spec.map_comp, Category.assoc]
        simpa [Category.assoc] using hsnd
    change Module.Grassmannian.toSchemeHom (Nof (Spec.map ψ ≫ a)) =
      Spec.map ψ ≫ Module.Grassmannian.toSchemeHom (Nof a)
    rw [huniq, Module.Grassmannian.toSchemeHom_map]
    rfl
  refine ⟨Scheme.homOfAffinePoints F hF, ?_⟩
  intro A _ instAlg x y hx hy g hfst hsnd
  have hg_base : g ≫ openImm ≫ CategoryTheory.Limits.pullback.fst _ _ ≫ toBaseP5 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    calc
      g ≫ openImm ≫ CategoryTheory.Limits.pullback.fst _ _ ≫ toBaseP5
        = (g ≫ openImm ≫ CategoryTheory.Limits.pullback.fst _ _) ≫ toBaseP5 := by
          simp only [Category.assoc]
      _ = projectiveCoordinatePoint (R := ℂ) x hx ≫ toBaseP5 := by rw [hfst]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
          dsimp only [projectiveCoordinatePoint, toBaseP5, ProjectiveSpace.toBase, ProjectiveSpace]
          exact CategoryTheory.Limits.pullback.lift_fst _ _ _
  have halg_eq : algOf g = instAlg := by
    apply Algebra.algebra_ext
    intro c
    have hspec : Spec.map (baseHom g) = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
      (hbaseHom g).trans hg_base
    have hring := Spec.map_injective hspec
    exact ConcreteCategory.congr_hom hring c
  have hres : ∀ (inst : Algebra ℂ A) (_ : algOf g = inst),
      letI : Algebra ℂ A := inst
      g ≫ openImm ≫ CategoryTheory.Limits.pullback.fst _ _ =
        projectiveCoordinatePoint (R := ℂ) x hx →
      g ≫ openImm ≫ CategoryTheory.Limits.pullback.snd _ _ =
        projectiveCoordinatePoint (R := ℂ) y hy →
      ∃ N : Module.Grassmannian A (A ⊗[ℂ] V) (Module.finrank ℂ V - 2),
        N.toSubmodule = Submodule.span A
          ({∑ k, x k ⊗ₜ[ℂ] b k, ∑ k, y k ⊗ₜ[ℂ] b k} : Set (A ⊗[ℂ] V)) ∧
        g ≫ Scheme.homOfAffinePoints F hF = Module.Grassmannian.toSchemeHom N := by
    intro inst hEq
    subst hEq
    clear instAlg halg_eq hg_base hfst hsnd
    let _ : Algebra ℂ A := algOf g
    intro hfst' hsnd'
    refine ⟨Nof g, ?_, ?_⟩
    · have hself := hNof g A (AlgHom.id ℂ A) x y hx hy
        (by simpa [Category.assoc] using hfst')
        (by simpa [Category.assoc] using hsnd')
      rw [Module.Grassmannian.map_toSubmodule_eq_span] at hself
      simpa [Nof] using hself
    · exact Scheme.comp_homOfAffinePoints F hF g
  exact hres instAlg halg_eq hfst hsnd

end HodgeAtoms
