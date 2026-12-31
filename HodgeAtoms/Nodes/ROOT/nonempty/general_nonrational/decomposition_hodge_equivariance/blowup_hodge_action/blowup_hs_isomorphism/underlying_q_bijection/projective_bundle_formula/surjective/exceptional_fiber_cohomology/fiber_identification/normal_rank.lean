module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.Topology.PureDimension

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For every smooth connected projective complex variety `X` and smooth connected
closed subvariety `Z` of complex codimension `r ≥ 2`, the conormal sheaf
`I_Z/I_Z^2` is locally free of rank `r`. Its `O_Z`-dual, the normal bundle
`Hom_{O_Z}(I_Z/I_Z^2, O_Z)`, is also locally free of rank `r`, and at every
complex point `z : Spec ℂ ⟶ Z` both fibers are complex vector spaces of
dimension `r`. Here the conormal sheaf is the native `Scheme.Hom.conormal` of the
closed immersion, its dual is the native internal-hom dual, and codimension
`r` is expressed by pure dimensions `n + r` for `X` and `n` for `Z`. The
integral hypotheses express connectedness; the final universal quantifier
ranges over all `ℂ`-valued points. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank"]
theorem normal_rank
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ))
    (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth fX] [IsProjective fX] [Smooth fZ] [QuasiCompact fZ]
    [IsClosedImmersion i]
    (hr : 2 ≤ r)
    (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z) :
    ∃ hC : Scheme.Modules.isFiniteLocallyFree Z i.conormal.obj,
      ∃ qC : SheafOfModules.LocalGeneratorsData.{0} i.conormal.obj,
        qC.IsLocallyFreeData ∧
        (∀ j, Nonempty ((qC.generators j).I ≃ Fin r)) ∧
      ∃ hD : Scheme.Modules.isFiniteLocallyFree Z
          (SheafOfModules.dual i.conormal.obj),
        ∃ qD : SheafOfModules.LocalGeneratorsData.{0}
            (SheafOfModules.dual i.conormal.obj),
          qD.IsLocallyFreeData ∧
          (∀ j, Nonempty ((qD.generators j).I ≃ Fin r)) ∧
      ∀ (z : Spec (CommRingCat.of ℂ) ⟶ Z),
        z ≫ fZ = 𝟙 _ →
        Nonempty
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback z).obj
              ⟨i.conormal.obj, hC⟩ ≅
            TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
              (Spec (CommRingCat.of ℂ)) (Fin r)) ∧
        Nonempty
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback z).obj
              ⟨SheafOfModules.dual i.conormal.obj, hD⟩ ≅
            TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
              (Spec (CommRingCat.of ℂ)) (Fin r)) := by
  have hseq := HodgeAtoms.conormal_sequence Z X fX fZ i hcomp n r hXdim hZdim
  rcases hseq with ⟨_, ⟨_, ⟨hC, qC, hqC, hqCrank⟩⟩⟩
  have hD : Scheme.Modules.isFiniteLocallyFree Z
      (SheafOfModules.dual i.conormal.obj) := by
    have : SheafOfModules.IsLocallyFree i.conormal.obj := hC.1
    have hpres : SheafOfModules.IsFinitePresentation i.conormal.obj := hC.2
    have : SheafOfModules.IsFiniteType i.conormal.obj :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ _ hpres
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := Z.sheaf) _
  -- A cover by frames indexed by a type equivalent to `Fin r` forces rank `r`.
  have rank_of_frames {F : Z.Modules} (hF : Scheme.Modules.isFiniteLocallyFree Z F)
      (q : SheafOfModules.LocalGeneratorsData.{0} F) (hq : q.IsLocallyFreeData)
      (hidx : ∀ j, Nonempty ((q.generators j).I ≃ Fin r)) (x : Z) :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨F, hF⟩ x = r := by
    obtain ⟨j, hj⟩ := ((Opens.coversTop_iff _ _).1 q.coversTop).exists_mem x
    have hπ : IsIso (q.generators j).π := hq.isIso j
    obtain ⟨e⟩ := hidx j
    have hcard : Nat.card (q.generators j).I = r := by
      rw [Nat.card_congr e, Nat.card_fin]
    refine Eq.trans ?_ hcard
    have : IsIso (q.generators j).π := hπ
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard
      (E := ⟨F, hF⟩) (hx := hj) (σ := q.generators j)
  have hCrank : ∀ x : Z,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank
        ⟨i.conormal.obj, hC⟩ x = r :=
    fun x => rank_of_frames hC qC hqC hqCrank x
  -- On each frame of the conormal sheaf, the dual is free on the same index.
  let M : Z.Modules := i.conormal.obj
  let D : Z.Modules := SheafOfModules.dual M
  let hIso : ∀ j : qC.I, D.over (qC.X j) ≅
      SheafOfModules.free (R := Z.ringCatSheaf.over (qC.X j)) (qC.generators j).I := fun j =>
    let U : Z.Opens := qC.X j
    haveI : Finite (qC.generators j).I :=
      (hqCrank j).elim fun e => Finite.of_equiv (Fin r) e.symm
    have hπ : IsIso (qC.generators j).π := hqC.isIso j
    haveI : IsIso (qC.generators j).π := hπ
    let eFrame : SheafOfModules.free (R := Z.ringCatSheaf.over U) (qC.generators j).I ≅
        M.over U := {
      hom := (qC.generators j).π
      inv := CategoryTheory.inv (qC.generators j).π
      hom_inv_id := CategoryTheory.IsIso.hom_inv_id _
      inv_hom_id := CategoryTheory.IsIso.inv_hom_id _ }
    letI : MonoidalCategory (SheafOfModules (Z.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (Z.sheaf.over U)
    letI : MonoidalClosed (SheafOfModules (Z.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalClosed (Z.sheaf.over U)
    SheafOfModules.overDualIso Z.sheaf U M ≪≫
      (MonoidalClosed.internalHom.mapIso eFrame.op).app
        (SheafOfModules.unit (Z.ringCatSheaf.over U)) ≪≫
      TauCeti.SheafOfModules.dualFreeIso (R := Z.sheaf.over U) (qC.generators j).I
  let σ : ∀ j : qC.I, (D.over (qC.X j)).GeneratingSections := fun j =>
    SheafOfModules.GeneratingSections.equivOfIso (hIso j).symm
      (SheafOfModules.free.generatingSections
        (R := Z.ringCatSheaf.over (qC.X j)) (qC.generators j).I)
  let qD : SheafOfModules.LocalGeneratorsData.{0} D := {
    I := qC.I
    X := qC.X
    coversTop := qC.coversTop
    generators := σ }
  have hqDfree : qD.IsLocallyFreeData := by
    refine ⟨fun j => ?_⟩
    have hfree : IsIso (SheafOfModules.free.generatingSections
        (R := Z.ringCatSheaf.over (qC.X j)) (qC.generators j).I).π := by
      rw [SheafOfModules.free.generatingSections_π]
      exact IsIso.id _
    exact SheafOfModules.GeneratingSections.isIso_equivOfIso_π (hIso j).symm _
  have hqDidx : ∀ j, Nonempty ((qD.generators j).I ≃ Fin r) := fun j => hqCrank j
  have hDrank : ∀ x : Z,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨D, hD⟩ x = r :=
    fun x => rank_of_frames hD qD hqDfree hqDidx x
  refine ⟨hC, qC, hqC, hqCrank, hD, qD, hqDfree, hqDidx, ?_⟩
  intro z _
  -- `Spec ℂ` is the spectrum of a field, so a constant-rank bundle on it is free.
  have : Finite (MaximalSpectrum (CommRingCat.of ℂ)) := by
    refine Finite.of_equiv Unit
      { toFun := fun _ => ⟨⊥, Ideal.bot_isMaximal⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun P => MaximalSpectrum.ext ?_ }
    exact (Ideal.eq_bot_of_prime (I := P.asIdeal) (h := P.isMaximal.isPrime)).symm
  have fiber_free (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)
      (hE : ∀ x : Z, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x = r) :
      Nonempty
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback z).obj E ≅
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
            (Spec (CommRingCat.of ℂ)) (Fin r)) := by
    let R : CommRingCat := CommRingCat.of ℂ
    let Ep := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback z).obj E
    have hEp : ∀ x : Spec R,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank Ep x = r := by
      intro x
      rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply]
      exact hE (z x)
    obtain ⟨_, _⟩ :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ Ep
    obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq R
        (AlgebraicGeometry.moduleSpecΓFunctor.obj Ep.obj) r fun P => by
      let _ := Ideal.Quotient.field P.1
      have h := Module.rankAtStalk_baseChange (R := R) (S := R ⧸ P.1)
        (M := AlgebraicGeometry.moduleSpecΓFunctor.obj Ep.obj) ⟨⊥, Ideal.isPrime_bot⟩
      have hP : PrimeSpectrum.comap (algebraMap R (R ⧸ P.1)) ⟨⊥, Ideal.isPrime_bot⟩ =
          ⟨P.1, P.2.isPrime⟩ :=
        PrimeSpectrum.ext (by
          simp [Ideal.Quotient.algebraMap_eq, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker])
      rw [Module.rankAtStalk_eq_finrank_of_free, hP] at h
      exact h.trans
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk Ep
          ⟨P.1, P.2.isPrime⟩).symm.trans (hEp _))
    exact ⟨TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isoFreeOfBasis Ep b⟩
  exact ⟨fiber_free ⟨i.conormal.obj, hC⟩ hCrank,
    fiber_free ⟨D, hD⟩ hDrank⟩

end HodgeAtoms
