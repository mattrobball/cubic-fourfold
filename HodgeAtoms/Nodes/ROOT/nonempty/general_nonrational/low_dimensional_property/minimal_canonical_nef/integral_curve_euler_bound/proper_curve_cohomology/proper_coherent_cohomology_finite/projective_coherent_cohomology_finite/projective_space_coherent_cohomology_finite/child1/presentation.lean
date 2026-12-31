module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_kernel_type.projective_space_locally_noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import Oka.AlgebraicGeometry.Modules.Coherent
import TauCeti.AlgebraicGeometry.Modules.Biprod
import Mathlib.RingTheory.MvPolynomial.Ideal

public section

-- Finding the sheafification instances behind `IsCoherent` over `Proj` takes longer than the
-- default limit.
set_option synthInstance.maxHeartbeats 200000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a locally Noetherian scheme, a finite coproduct of coherent modules is coherent. -/
theorem isCoherent_sigma_fin {X : Scheme.{u}} [IsLocallyNoetherian X] :
    ∀ (r : ℕ) (f : Fin r → X.Modules), (∀ a, (SheafOfModules.IsCoherent (f a))) → SheafOfModules.IsCoherent (∐ f) := by
  intro r
  induction r with
  | zero =>
    intro f _
    have hfree : SheafOfModules.IsCoherent (SheafOfModules.free PEmpty.{u + 1} : X.Modules) :=
      Scheme.isCoherent_free (X := X) PEmpty.{u + 1}
    let e0 : (SheafOfModules.free PEmpty.{u + 1} : X.Modules) ≅ ∐ f :=
      { hom := Sigma.desc fun a => a.elim
        inv := Sigma.desc fun a => a.elim0
        hom_inv_id := Sigma.hom_ext _ _ fun a => a.elim
        inv_hom_id := Sigma.hom_ext _ _ fun a => a.elim0 }
    exact (SheafOfModules.isCoherent.{u, u, u} X.ringCatSheaf).prop_of_iso e0 hfree
  | succ r ih =>
    intro f hf
    have h0 := hf 0
    have h1 : SheafOfModules.IsCoherent (∐ fun a : Fin r => f a.succ) :=
      ih (fun a => f a.succ) (fun a => hf a.succ)
    have hbi : ∀ B C : X.Modules, (SheafOfModules.IsCoherent B) → SheafOfModules.IsCoherent C → SheafOfModules.IsCoherent (B ⊞ C : X.Modules) := by
      intro B C hB hC
      have hBft : B.IsFiniteType := hB.isFiniteType
      have hCft : C.IsFiniteType := hC.isFiniteType
      have hbft : (B ⊞ C).IsFiniteType := Scheme.Modules.isFiniteType_biprod B C
      exact SheafOfModules.IsCoherent.mk.{u, u, u} hbft
        fun W => SheafOfModules.hasFiniteTypeRelations_biprod (A := B) (B := C) W
    have hb : SheafOfModules.IsCoherent (f 0 ⊞ ∐ fun a : Fin r => f a.succ : X.Modules) := hbi _ _ h0 h1
    let t := extendCofanIsColimit f
      (colimit.isColimit (Discrete.functor fun a : Fin r => f a.succ))
      (coprodIsCoprod (f 0) _)
    exact (SheafOfModules.isCoherent.{u, u, u} X.ringCatSheaf).prop_of_iso
      (biprod.isoCoprod (f 0) (∐ fun a : Fin r => f a.succ) ≪≫
        t.coconePointUniqueUpToIso (colimit.isColimit _)) hb

/-- Serre's finite twisting-sheaf presentation theorem on projective space, including
coherence of the kernel. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.presentation"]
theorem projective_space_coherent_twist_presentation
    (k : Type u) [Field k] (n : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    let X := Proj A
    ∀ (G : X.Modules), (SheafOfModules.IsCoherent G) →
      ∃ (r : ℕ) (m : Fin r → ℤ)
        (q : (∐ fun a : Fin r => Proj.twistingSheaf A (m a)) ⟶ G),
        Epi q ∧ (SheafOfModules.IsCoherent (kernel q)) := by
  intro A X G hG
  have hf : ∀ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ∈ A 1 :=
    fun i => MvPolynomial.isHomogeneous_X k i
  have hcover : ⨆ i : Fin (n + 1), Proj.basicOpen A (MvPolynomial.X i) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    intro p hp
    have h0 : GradedRing.proj A 0 p = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
    have hc : p.coeff 0 = 0 := by
      have := congrArg (fun q : MvPolynomial _ _ => q.coeff 0) h0
      rw [GradedRing.proj_apply] at this
      erw [MvPolynomial.decomposition.decompose'_apply,
        MvPolynomial.coeff_homogeneousComponent] at this
      simpa using this
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    exact ⟨i, Set.mem_univ _, hi⟩
  have hcompact : CompactSpace (Proj A) := ⟨by
    have huniv : (Set.univ : Set (Proj A)) =
        ⋃ i : Fin (n + 1), (Proj.basicOpen A (MvPolynomial.X i) : Set (Proj A)) := by
      rw [← TopologicalSpace.Opens.coe_iSup, hcover]
      rfl
    rw [huniv]
    exact isCompact_iUnion fun i => (Proj.isAffineOpen_basicOpen A _ (hf i) one_pos).isCompact⟩
  have hnoeth : IsLocallyNoetherian (Proj A) := projective_space_locally_noetherian k n
  have := hG
  have hqc := SheafOfModules.IsCoherent.isQuasicoherent G
  have hft := hG.isFiniteType
  obtain ⟨N, I, hI, π, hπ⟩ :=
    (Proj.eventually_exists_epi_free_tensor_twistingSheaf _ hf hcover G).exists
  let L := Proj.twistingSheaf A (-(N : ℤ))
  let r := Nat.card I
  let e : (∐ fun _ : Fin r => L) ≅ (SheafOfModules.free I : (Proj A).Modules) ⊗ L :=
    Sigma.whiskerEquiv (Finite.equivFin I).symm (fun _ => Iso.refl L) ≪≫
      Sigma.mapIso (fun _ : I => (λ_ L).symm) ≪≫
      (PreservesCoproduct.iso (tensorRight L)
        (fun _ : I => (𝟙_ (Proj A).Modules))).symm
  have hL : SheafOfModules.IsCoherent L := by
    have hunit : SheafOfModules.IsCoherent.{u, u, u} (SheafOfModules.unit (Proj A).ringCatSheaf) :=
      Scheme.isCoherent_unit (Proj A)
    have hover (i : ULift.{u} (Fin (n + 1))) :
        SheafOfModules.IsCoherent.{u, u, u} (L.over (Proj.basicOpen A (MvPolynomial.X i.down))) := by
      have hu := SheafOfModules.IsCoherent.over
        (SheafOfModules.unit (Proj A).ringCatSheaf) (Proj.basicOpen A (MvPolynomial.X i.down))
      exact (SheafOfModules.isCoherent.{u, u, u}
        ((Proj A).ringCatSheaf.over (Proj.basicOpen A (MvPolynomial.X i.down)))).prop_of_iso
        (Proj.twistingSheaf.chartIso (-(N : ℤ)) (MvPolynomial.X i.down) (hf i.down) _ le_rfl) hu
    refine SheafOfModules.IsCoherent.of_coversTop L
      (fun i : ULift.{u} (Fin (n + 1)) => Proj.basicOpen A (MvPolynomial.X i.down))
      ((Opens.coversTop_iff _ _).2 ?_)
    rw [TopologicalSpace.IsOpenCover, ← hcover]
    exact le_antisymm
      (iSup_le fun i => le_iSup (fun j : Fin (n + 1) => Proj.basicOpen A (MvPolynomial.X j)) i.down)
      (iSup_le fun i => le_iSup
        (fun j : ULift.{u} (Fin (n + 1)) => Proj.basicOpen A (MvPolynomial.X j.down)) ⟨i⟩)
  have hsrc : SheafOfModules.IsCoherent (∐ fun _ : Fin r => L) :=
    isCoherent_sigma_fin r _ fun _ => hL
  refine ⟨r, fun _ => -(N : ℤ), e.hom ≫ π, epi_comp' (IsIso.epi_of_iso e.hom) hπ, ?_⟩
  exact @SheafOfModules.IsCoherent.kernel _ _ _ _ _ _ _ (e.hom ≫ π) hsrc inferInstance

end HodgeAtoms
