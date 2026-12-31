module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.GeometricFibres
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- Let `Spec B' -> Spec B` be induced by a small extension of local Artinian rings, and let
`f' : X' -> Spec B'` be flat and locally of finite presentation with proper base change
`f : X -> Spec B` along a pullback square. If `f` is prestable of genus zero, then so is `f'`. -/
theorem prestableFamily_and_genusZero_of_flat_lift_small_extension
    {B' B : Type u} [CommRing B'] [CommRing B] (φ : B' →+* B)
    (hφ : Stacks.InfinitesimalLifting.IsSmallExtension (CommRingCat.ofHom φ))
    {X X' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of B)}
    {f' : X' ⟶ Spec (CommRingCat.of B')} (p : X ⟶ X')
    [Flat f'] [LocallyOfFinitePresentation f'] [PrestableFamily f] [IsProper f']
    (hsq : IsPullback p f f' (Spec.map (CommRingCat.ofHom φ)))
    (hgen : GenusZero f) :
    PrestableFamily f' ∧ GenusZero f' := by
  classical
  haveI : IsLocalRing B' := hφ.1
  haveI : IsLocalRing B := hφ.2.1
  -- Every field-valued point of `Spec B'` factors through `Spec B`.
  have factor : ∀ {L : Type u} [Field L]
      (t' : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of B')),
      ∃ t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of B),
        t ≫ Spec.map (CommRingCat.ofHom φ) = t' := by
    intro L _ t'
    let ψ' : B' →+* L := (Spec.preimage t').hom
    have hsurj : Function.Surjective φ := by
      simpa only [CommRingCat.hom_ofHom] using
        (hφ.2.2.2.2.1 : Function.Surjective (CommRingCat.ofHom φ).hom)
    have hI2 : RingHom.ker φ ^ 2 = ⊥ := by
      have hsqzero := Stacks.InfinitesimalLifting.IsSmallExtension.isSquareZeroSurjection
        (CommRingCat.ofHom φ) hφ
      simpa using hsqzero.2.2.2
    have hker_le : RingHom.ker φ ≤ RingHom.ker ψ' := by
      intro a ha
      have ha' : a ∈ RingHom.ker φ := ha
      have hmem : a * a ∈ RingHom.ker φ ^ 2 := by
        rw [show RingHom.ker φ ^ 2 = RingHom.ker φ * RingHom.ker φ from by rw [pow_two]]
        exact Ideal.mul_mem_mul ha' ha'
      have ha2 : a * a = 0 := by
        rw [hI2] at hmem
        simpa using hmem
      have hψ2 : ψ' a * ψ' a = 0 := by
        rw [← map_mul, ha2, map_zero]
      exact mul_self_eq_zero.mp hψ2
    let ψ : B →+* L := (φ.liftOfSurjective hsurj) ⟨ψ', hker_le⟩
    have hψcomp : ψ.comp φ = ψ' := φ.liftOfSurjective_comp hsurj ⟨ψ', hker_le⟩
    refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
    calc
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ)
          = Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom ψ) :=
              (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
      _ = Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
              rw [CommRingCat.ofHom_comp]
      _ = Spec.map (CommRingCat.ofHom ψ') := by rw [hψcomp]
      _ = t' := by
              have hpre : CommRingCat.ofHom ψ' = Spec.preimage t' := by
                simpa [ψ'] using (CommRingCat.ofHom_hom (Spec.preimage t'))
              rw [hpre, Spec.map_preimage]
  -- Pullbacks of the two families over a common field-valued point are isomorphic.
  have pullIso : ∀ {L : Type u} [Field L]
      (t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of B))
      (t' : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of B'))
      (ht : t ≫ Spec.map (CommRingCat.ofHom φ) = t'),
      ∃ e : pullback f t ≅ pullback f' t',
        e.hom ≫ pullback.snd f' t' = pullback.snd f t ∧
        e.hom ≫ pullback.fst f' t' = pullback.fst f t ≫ p := by
    intro L _ t t' ht
    have hbase : IsPullback (pullback.fst f t ≫ p) (pullback.snd f t) f'
        (t ≫ Spec.map (CommRingCat.ofHom φ)) :=
      (IsPullback.of_hasPullback f t).paste_horiz hsq
    have hpasted : IsPullback (pullback.fst f t ≫ p) (pullback.snd f t) f' t' := by
      rwa [ht] at hbase
    refine ⟨hpasted.isoPullback, ?_, ?_⟩
    · exact hpasted.isoPullback_hom_snd
    · exact hpasted.isoPullback_hom_fst
  -- Geometric fibres transfer, so the lift is nodal and geometrically connected.
  have hatNodal : AtWorstNodalOfRelativeDimensionOne f' := by
    rw [atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField]
    refine ⟨inferInstance, inferInstance, fun y => ?_⟩
    let Y' : Scheme.{u} := Spec (CommRingCat.of B')
    let L : Type u := ↥(Y'.residueField y)
    letI : Field L := inferInstance
    let t' : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of B') :=
      Y'.fromSpecResidueField y
    obtain ⟨t, ht⟩ := factor t'
    obtain ⟨e, he_snd, -⟩ := pullIso t t' ht
    have hfiber_nodal : AtWorstNodalOfRelativeDimensionOne (pullback.snd f t) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @AtWorstNodalOfRelativeDimensionOne)
        (IsPullback.of_hasPullback f t)
        (inferInstance : PrestableFamily f).atWorstNodalOfRelativeDimensionOne
    have hcomm : e.symm.hom ≫ pullback.snd f t = pullback.snd f' t' := by
      calc
        e.symm.hom ≫ pullback.snd f t
            = e.symm.hom ≫ (e.hom ≫ pullback.snd f' t') := by rw [he_snd]
        _ = (e.symm.hom ≫ e.hom) ≫ pullback.snd f' t' := (Category.assoc _ _ _).symm
        _ = pullback.snd f' t' := by
              rw [Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
    have hsqe : IsPullback e.symm.hom (pullback.snd f' t') (pullback.snd f t)
        (𝟙 (Spec (CommRingCat.of L))) := by
      refine IsPullback.of_horiz_isIso (CommSq.mk ?_)
      rw [hcomm, Category.comp_id]
    have hfiber_nodal' : AtWorstNodalOfRelativeDimensionOne (pullback.snd f' t') :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @AtWorstNodalOfRelativeDimensionOne) hsqe hfiber_nodal
    change AtWorstNodalOfRelativeDimensionOne (pullback.snd f' t')
    exact hfiber_nodal'
  have hgeo : GeometricallyConnected f' := by
    rw [Stacks.AlgebraicGeometry.geometricallyConnected_iff_forall_isAlgClosed]
    intro K _ _ s'
    obtain ⟨s, hs⟩ := factor s'
    obtain ⟨e, -, -⟩ := pullIso s s' hs
    haveI : GeometricallyConnected f :=
      (inferInstance : PrestableFamily f).toGeometricallyConnected
    have hcs : ConnectedSpace ↥(pullback f s) :=
      (Stacks.AlgebraicGeometry.geometricallyConnected_iff_forall_isAlgClosed f).mp
        (inferInstance : GeometricallyConnected f) K s
    exact ((Scheme.homeoOfIso e).connectedSpace_iff).mp hcs
  -- Genus zero transfers along the isomorphism of geometric fibres.
  have hgen' : GenusZero f' := by
    intro K _ _ s'
    obtain ⟨s, hs⟩ := factor s'
    obtain ⟨e, -, -⟩ := pullIso s s' hs
    have key : ∀ {Y Y' : Scheme.{u}} (e : Y ≅ Y'),
        Subsingleton (Cohomology (SheafOfModules.unit Y'.ringCatSheaf) 1) →
          Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
      intro Y Y' e hY'
      have htop : e.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e.hom
      have h1 : Subsingleton (cohomologyOn (SheafOfModules.unit Y'.ringCatSheaf) 1
          e.hom.opensRange) := by
        rw [htop]
        let i := cohomologyOnTopIso (SheafOfModules.unit Y'.ringCatSheaf) 1
        exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
      let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e.hom
        (SheafOfModules.unit Y'.ringCatSheaf) 1
      have h2 : Subsingleton (Cohomology
          (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e.hom) 1) :=
        i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
      let i3 := (cohomologyFunctor Y 1).mapIso (Scheme.Modules.restrictUnitIso e.hom)
      exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
    exact key e.symm (hgen K s)
  exact ⟨{ toIsProper := inferInstance
           toGeometricallyConnected := hgeo
           atWorstNodalOfRelativeDimensionOne := hatNodal }, hgen'⟩

end HodgeAtoms.Stack
