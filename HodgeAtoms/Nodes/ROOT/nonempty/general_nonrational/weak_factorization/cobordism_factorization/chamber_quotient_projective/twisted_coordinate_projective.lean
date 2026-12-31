module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.finite_type_projective
import Mathlib.RingTheory.Finiteness.Subalgebra

public section

open AlgebraicGeometry CategoryTheory DirectSum
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- A coordinate algebra embedded in the coordinate quotient as its weight part is projective over
the base, once the subalgebra spanned by the weight sections is finitely generated over every
affine open of the noetherian base and the ambient homogeneous sections are finite. -/
@[blueprint "twisted_coordinate_algebra_projective"]
theorem IsTwistedCoordinateInclusion.isGrothendieckProjective
    {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    {chamber : RelativeGitChamber x y p}
    {A : CommMon (GradedObject ℕ Y.Modules)} [∀ d, (A.X d).IsQuasicoherent]
    {i : X ⟶ A.relativeProj} {hi : i ≫ A.relativeProjToBase = p.left}
    {Q : RelativeProjCoordinateQuotient A i p.left hi}
    {weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W)}
    {twistingIso : ∀ d : ℕ, (Scheme.Modules.pullback i).obj
      (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d}
    {r : ℤ} {hr : r ∈ chamber.twists} {D : QuasiCoherentGradedAlgebra Y}
    {φ : D.obj ⟶ (chamber.invariantGradedAlgebra r hr).obj}
    (h : IsTwistedCoordinateInclusion chamber A i hi Q weight twistingIso r hr φ)
    [CompactSpace Y] [IsLocallyNoetherian Y]
    (hfg : ∀ W : Y.affineOpens, (Algebra.adjoin Γ(Y, W.1)
      {z : ⨁ n, Γ(A.X n, W.1) | ∃ d : ℕ, ∃ s ∈ weight W.1 d ((d : ℤ) * r),
        z = DirectSum.of (fun n => Γ(A.X n, W.1)) d s}).FG)
    (hfin : ∀ (W : Y.affineOpens) (n : ℕ), Module.Finite Γ(Y, W.1) Γ(A.X n, W.1)) :
    IsGrothendieckProjective D.obj.relativeProjToBase := by
  refine isGrothendieckProjective_relativeProjToBase_of_finiteType D.obj (fun W => ?_)
    (fun W n => ?_)
  all_goals
    obtain ⟨j, hj, himage⟩ := h.exists_injective_range_eq W
    let mk : (⨁ n, Γ(A.X n, W.1)) →ₐ[Γ(Y, W.1)]
        (⨁ n, Γ(A.X n, W.1)) ⧸ (Q.ideal W).toIdeal := Ideal.Quotient.mkₐ _ _
    let j' : (⨁ n, Γ(D.obj.X n, W.1)) →ₐ[Γ(Y, W.1)]
        (⨁ n, Γ(A.X n, W.1)) ⧸ (Q.ideal W).toIdeal := j.toAlgHom
    have hj' : Function.Injective j' := hj
    have himage' : ∀ d : ℕ,
        (fun z => j' z) '' (D.obj.gradedSectionsGrading W.1 d : Set (⨁ n, Γ(D.obj.X n, W.1))) =
          (fun s : Γ(A.X d, W.1) => mk (DirectSum.of (fun n => Γ(A.X n, W.1)) d s)) ''
            weight W.1 d ((d : ℤ) * r) := himage
  · have hrange : j'.range = (Algebra.adjoin Γ(Y, W.1)
        {z : ⨁ n, Γ(A.X n, W.1) | ∃ d : ℕ, ∃ s ∈ weight W.1 d ((d : ℤ) * r),
          z = DirectSum.of (fun n => Γ(A.X n, W.1)) d s}).map mk := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        change j' z ∈ _
        induction z using DirectSum.induction_on with
        | zero => rw [map_zero]; exact zero_mem _
        | of d t =>
          have : j' (DirectSum.of _ d t) ∈ (fun z => j' z) ''
              (D.obj.gradedSectionsGrading W.1 d : Set (⨁ n, Γ(D.obj.X n, W.1))) :=
            ⟨_, D.obj.of_mem_gradedSectionsGrading d t, rfl⟩
          rw [himage' d] at this
          obtain ⟨s, hs, e⟩ := this
          rw [← e]
          exact ⟨_, Algebra.subset_adjoin ⟨d, s, hs, rfl⟩, rfl⟩
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
      · rw [Subalgebra.map_le, Algebra.adjoin_le_iff]
        rintro _ ⟨d, s, hs, rfl⟩
        have : mk (DirectSum.of _ d s) ∈
            (fun s : Γ(A.X d, W.1) => mk (DirectSum.of (fun n => Γ(A.X n, W.1)) d s)) ''
              weight W.1 d ((d : ℤ) * r) := ⟨s, hs, rfl⟩
        rw [← himage' d] at this
        obtain ⟨z, -, e⟩ := this
        exact ⟨z, e⟩
    have hfgr : j'.range.FG := hrange ▸ (hfg W).map mk
    haveI : Algebra.FiniteType Γ(Y, W.1) j'.range := j'.range.fg_iff_finiteType.mp hfgr
    exact Algebra.FiniteType.equiv this (AlgEquiv.ofInjective j' hj').symm
  · haveI : IsNoetherianRing Γ(Y, W.1) := IsLocallyNoetherian.component_noetherian W
    haveI := hfin W n
    let f : Γ(D.obj.X n, W.1) →ₗ[Γ(Y, W.1)] (⨁ n, Γ(A.X n, W.1)) ⧸ (Q.ideal W).toIdeal :=
      j'.toLinearMap ∘ₗ DirectSum.lof Γ(Y, W.1) ℕ (fun n => Γ(D.obj.X n, W.1)) n
    let g : Γ(A.X n, W.1) →ₗ[Γ(Y, W.1)] (⨁ n, Γ(A.X n, W.1)) ⧸ (Q.ideal W).toIdeal :=
      mk.toLinearMap ∘ₗ DirectSum.lof Γ(Y, W.1) ℕ (fun n => Γ(A.X n, W.1)) n
    have hf : Function.Injective f := hj'.comp (DirectSum.of_injective n)
    have hle : LinearMap.range f ≤ LinearMap.range g := by
      rintro _ ⟨t, rfl⟩
      have : f t ∈ (fun z => j' z) ''
          (D.obj.gradedSectionsGrading W.1 n : Set (⨁ n, Γ(D.obj.X n, W.1))) :=
        ⟨_, D.obj.of_mem_gradedSectionsGrading n t, rfl⟩
      rw [himage' n] at this
      obtain ⟨s, -, e⟩ := this
      exact ⟨s, e⟩
    haveI : IsNoetherian Γ(Y, W.1) (LinearMap.range g) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    haveI : Module.Finite Γ(Y, W.1) (LinearMap.range f) :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm

end HodgeAtoms
