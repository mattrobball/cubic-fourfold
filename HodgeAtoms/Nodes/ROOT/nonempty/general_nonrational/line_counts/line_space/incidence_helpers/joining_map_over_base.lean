module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import Hironaka.Scheme.BlowUp.Transition

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A joining-line map is a morphism over the base field. -/
@[blueprint "line_space_joining_map_over_base"]
theorem line_space_joining_map_over_base
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let structureMap := Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen.toScheme
    let openImm : Inc ⟶ Prod := Uopen.ι
    let structureInc : Inc ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
    ∀ (j : Inc ⟶ G),
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j →
      j ≫ structureMap = structureInc := by
  intro G structureMap P5 toBaseP5 Prod diag Uopen Inc openImm structureInc j hj
  have hbase : j ≫ structureMap = structureInc := by
    apply AlgebraicGeometry.Scheme.hom_ext_of_forall_spec
    intro A a
    classical
    obtain ⟨φ, hφ⟩ := Spec.map_surjective
      (a ≫ openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
    letI : Algebra ℂ A := φ.hom.toAlgebra
    let p₁ : Spec A ⟶ P5 := a ≫ openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5
    let p₂ : Spec A ⟶ P5 := a ≫ openImm ≫ CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5
    have hp₁ : p₁ ≫ toBaseP5 = Spec.map φ := by
      simpa [p₁, Category.assoc] using hφ.symm
    have hp₂ : p₂ ≫ toBaseP5 = Spec.map φ := by
      have h₁₂ : p₁ ≫ toBaseP5 = p₂ ≫ toBaseP5 := by
        have hcond :
            CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
              CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5 ≫ toBaseP5 :=
          CategoryTheory.Limits.pullback.condition
        simpa [p₁, p₂, Category.assoc] using
          congrArg (fun f => (a ≫ openImm) ≫ f) hcond
      exact h₁₂.symm.trans hp₁
    obtain ⟨s₁, hs₁, hcoord₁⟩ := projective_local_coordinates p₁ hp₁
    obtain ⟨s₂, hs₂, hcoord₂⟩ := projective_local_coordinates p₂ hp₂
    let s : Set (↑A) := Set.image2 (· * ·) s₁ s₂
    have hs : Ideal.span s = ⊤ := by
      dsimp [s]
      rw [← Ideal.span_mul_span, hs₁, hs₂]
      simp
    let W : s → (Spec A).Opens := fun q => PrimeSpectrum.basicOpen q.val
    have hW : TopologicalSpace.IsOpenCover W := by
      apply TopologicalSpace.IsOpenCover.mk
      change (⨆ q : s, PrimeSpectrum.basicOpen q.val) = ⊤
      rw [iSup_subtype'']
      exact PrimeSpectrum.iSup_basicOpen_eq_top_iff'.2 hs
    let 𝒰 := Scheme.openCoverOfIsOpenCover (Spec A) W hW
    have hcover : a ≫ j ≫ structureMap = a ≫ structureInc := by
      apply Scheme.Cover.hom_ext 𝒰
      intro q
      have hqmem : q.val ∈ Set.image2 (· * ·) s₁ s₂ := by
        simpa only [s] using q.property
      obtain ⟨r, hr, t, ht, hq⟩ := Set.mem_image2.mp hqmem
      let B := Localization.Away q.val
      let locB : Spec (CommRingCat.of B) ⟶ Spec A :=
        Spec.map (CommRingCat.ofHom (algebraMap A B))
      let f₁ : Localization.Away r →ₐ[ℂ] B :=
        (AlgebraicGeometry.awayToAwayₐ r q.val ⟨t, hq.symm⟩).restrictScalars ℂ
      let f₂ : Localization.Away t →ₐ[ℂ] B :=
        (AlgebraicGeometry.awayToAwayₐ t q.val ⟨r, by
          calc
            q.val = r * t := hq.symm
            _ = t * r := mul_comm _ _⟩).restrictScalars ℂ
      obtain ⟨x₁, hx₁, hcoord₁⟩ := hcoord₁ ⟨r, hr⟩
      obtain ⟨x₂, hx₂, hcoord₂⟩ := hcoord₂ ⟨t, ht⟩
      let y₁ : Fin 6 → B := fun i => f₁ (x₁ i)
      let y₂ : Fin 6 → B := fun i => f₂ (x₂ i)
      have hrange₁ : Set.range y₁ = f₁.toRingHom '' Set.range x₁ := by
        ext z
        simp [y₁]
      have hrange₂ : Set.range y₂ = f₂.toRingHom '' Set.range x₂ := by
        ext z
        simp [y₂]
      have hy₁ : Ideal.span (Set.range y₁) = ⊤ := by
        rw [hrange₁, ← Ideal.map_span, hx₁, Ideal.map_top]
      have hy₂ : Ideal.span (Set.range y₂) = ⊤ := by
        rw [hrange₂, ← Ideal.map_span, hx₂, Ideal.map_top]
      have hfactor₁ : locB =
          Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))) := by
        dsimp [locB]
        simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 1
        apply CommRingCat.hom_ext
        ext z
        simp [f₁]
      have hfactor₂ : locB =
          Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))) := by
        dsimp [locB]
        simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 1
        apply CommRingCat.hom_ext
        ext z
        simp [f₂]
      have hcoord₁B : locB ≫ p₁ = projectiveCoordinatePoint y₁ hy₁ := by
        calc
          locB ≫ p₁ =
              Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))) ≫ p₁ := by
            rw [hfactor₁]
            simp [Category.assoc]
          _ = Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫
                projectiveCoordinatePoint x₁ hx₁ := by
            simpa [Category.assoc] using congrArg
              (fun f => Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫ f) hcoord₁
          _ = projectiveCoordinatePoint y₁ hy₁ :=
            projectiveCoordinatePoint_map f₁ x₁ hx₁ hy₁
      have hcoord₂B : locB ≫ p₂ = projectiveCoordinatePoint y₂ hy₂ := by
        calc
          locB ≫ p₂ =
              Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))) ≫ p₂ := by
            rw [hfactor₂]
            simp [Category.assoc]
          _ = Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫
                projectiveCoordinatePoint x₂ hx₂ := by
            simpa [Category.assoc] using congrArg
              (fun f => Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫ f) hcoord₂
          _ = projectiveCoordinatePoint y₂ hy₂ :=
            projectiveCoordinatePoint_map f₂ x₂ hx₂ hy₂
      let g : Spec (CommRingCat.of B) ⟶ Inc := locB ≫ a
      have hg₁ : g ≫ openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 =
          projectiveCoordinatePoint y₁ hy₁ := by
        simpa [g, locB, p₁, Category.assoc] using hcoord₁B
      have hg₂ : g ≫ openImm ≫ CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5 =
          projectiveCoordinatePoint y₂ hy₂ := by
        simpa [g, locB, p₂, Category.assoc] using hcoord₂B
      obtain ⟨N, hN, hNj⟩ := hj B y₁ y₂ hy₁ hy₂ g hg₁ hg₂
      have hlocal : locB ≫ a ≫ j ≫ structureMap = locB ≫ a ≫ structureInc := by
        calc
          locB ≫ a ≫ j ≫ structureMap = (g ≫ j) ≫ structureMap := by
            simp [g, Category.assoc]
          _ = Module.Grassmannian.toSchemeHom N ≫ structureMap := by rw [hNj]
          _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
            simp [structureMap]
          _ = locB ≫ a ≫ structureInc := by
            calc
              Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
                  projectiveCoordinatePoint y₁ hy₁ ≫ toBaseP5 := by
                exact (projectiveCoordinatePoint_toBase y₁ hy₁).symm
              _ = locB ≫ p₁ ≫ toBaseP5 := by
                rw [← hcoord₁B]
                simp [Category.assoc]
              _ = locB ≫ a ≫ structureInc := by
                simp [p₁, structureInc, Category.assoc]
      calc
        (W q).ι ≫ a ≫ j ≫ structureMap =
            ((AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of A) q.val).hom ≫ locB) ≫
              a ≫ j ≫ structureMap := by
          rw [AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap]
        _ = ((AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of A) q.val).hom ≫ locB) ≫
              a ≫ structureInc := by
          exact congrArg (fun f =>
            (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of A) q.val).hom ≫ f) hlocal
        _ = (W q).ι ≫ a ≫ structureInc := by
          rw [AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap]
    exact hcover
  exact hbase

end HodgeAtoms
