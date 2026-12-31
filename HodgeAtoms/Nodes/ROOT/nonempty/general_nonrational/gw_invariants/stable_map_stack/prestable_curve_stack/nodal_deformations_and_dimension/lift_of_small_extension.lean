module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.AffineLineExample
public import StacksFrontier.Deformation.Basic
public import StacksFrontier.Deformation.Smooth.Basic
public import StacksFrontier.Deformation.Smooth.Unobstructed
public import StacksFrontier.Deformation.Examples.Geometric.BaseSpectrum
public import StacksFrontier.Deformation.Examples.Geometric.Schemes
public import StacksFrontier.Deformation.Examples.Geometric.SchemesUnobstructedUnconditional
public import StacksFrontier.Deformation.Examples.Geometric.SchemeDeformationSolution
public import StacksFrontier.RingTheory.LocalRing.CotangentQuotient

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.Deformation

namespace HodgeAtoms.Stack

universe u

/-- Given a proper flat family over the spectrum of a local Artinian ring whose closed fibre is
locally of finite type of dimension at most one, local complete intersection and smooth outside
finitely many points, the family lifts to a flat family over any small extension. -/
theorem exists_flat_lift_of_small_extension
    {B' B : Type u} [CommRing B'] [CommRing B] (φ : B' →+* B)
    [IsLocalRing B]
    (hφ : Stacks.InfinitesimalLifting.IsSmallExtension (CommRingCat.ofHom φ))
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B)) [Flat f] [IsProper f]
    (hdim : topologicalKrullDim
      ↥(pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))) : Scheme.{u}) ≤ 1)
    (hlci : Stacks.AlgebraicGeometry.IsLocalCompleteIntersectionOverField
      (pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))))
    (hfinite : ({x : ↥(pullback f
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))) : Scheme.{u}) |
      ¬ ((pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))).stalkMap
        x).hom.FormallySmooth} : Set _).Finite) :
    ∃ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of B')) (p : X ⟶ X'),
      Flat f' ∧ IsPullback p f f' (Spec.map (CommRingCat.ofHom φ)) := by
  classical
  let k := IsLocalRing.ResidueField B
  let pt : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))
  let X0 : Over (Spec (CommRingCat.of k)) := Over.mk (pullback.snd f pt)
  haveI hProperX0 : IsProper X0.hom := by
    change IsProper (pullback.snd f pt)
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback f pt) (inferInstance : IsProper f)
  haveI hSepX0 : IsSeparated X0.hom := hProperX0.toIsSeparated
  haveI hLocX0 : LocallyOfFiniteType X0.hom := hProperX0.toLocallyOfFiniteType
  haveI hUCX0 : UniversallyClosed X0.hom := hProperX0.toUniversallyClosed
  haveI hQCX0 : QuasiCompact X0.hom := inferInstance
  haveI hNoethSpec : IsLocallyNoetherian (Spec (CommRingCat.of k)) :=
    Stacks.AlgebraicGeometry.isLocallyNoetherian_Spec_of_field k
  haveI hLFPX0 : LocallyOfFinitePresentation X0.hom :=
    AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType
      X0.hom
  -- The base ring `B'` acts on `B` through `φ`, and on its residue field `k`.
  haveI : IsLocalRing B' := hφ.1
  letI : Algebra B' B := φ.toAlgebra
  have halg : algebraMap B' B = φ := by
    exact RingHom.algebraMap_toAlgebra φ
  have hsurj : Function.Surjective φ := by
    simpa only [CommRingCat.hom_ofHom] using
      (hφ.2.2.2.2.1 : Function.Surjective (CommRingCat.ofHom φ).hom)
  have hsurjAlg : Function.Surjective (algebraMap B' B) := by
    rw [halg]
    exact hsurj
  haveI hloc : IsLocalHom φ := IsLocalHom.of_surjective φ hsurj
  haveI hlocAlgMap : IsLocalHom (algebraMap B' B) := by
    rw [halg]
    exact hloc
  have hofid_unit : ∀ a : B',
      IsUnit ((Algebra.ofId B' B : B' →ₐ[B'] B) a) → IsUnit (φ a) := by
    intro a ha
    simpa only [Algebra.ofId_apply, halg] using ha
  haveI hlocOfIdRing : IsLocalHom (Algebra.ofId B' B : B' →ₐ[B'] B).toRingHom :=
    ⟨fun a ha => hloc.map_nonunit a (hofid_unit a ha)⟩
  haveI hlocOfId : IsLocalHom (Algebra.ofId B' B : B' →ₐ[B'] B) :=
    ⟨fun a ha => hloc.map_nonunit a (hofid_unit a ha)⟩
  let eRes : IsLocalRing.ResidueField B' →ₐ[B'] k :=
    IsLocalRing.ResidueField.mapAlgHom (Algebra.ofId B' B : B' →ₐ[B'] B)
  have hbij : Function.Bijective eRes := by
    change Function.Bijective (IsLocalRing.ResidueField.map (algebraMap B' B))
    exact Stacks.IsLocalRing.bijective_residueFieldMap_of_surjective (A := B') (B := B) hsurjAlg
  let B'_obj : ArtinianLocalAlgCat.{u, u, u} B' k :=
    { carrier := B'
      algebra := inferInstance
      isArtinianRing := hφ.2.2.1
      isLocalRing := hφ.1
      residueEquiv := AlgEquiv.ofBijective eRes hbij }
  let B_obj : ArtinianLocalAlgCat.{u, u, u} B' k :=
    { carrier := B
      algebra := inferInstance
      isArtinianRing := hφ.2.2.2.1
      isLocalRing := hφ.2.1
      residueEquiv := AlgEquiv.refl }
  let f_obj : B'_obj ⟶ B_obj :=
    { hom := Algebra.ofId B' B
      isLocal := hlocOfIdRing
      residue_comm := by
        intro a
        exact (IsLocalRing.ResidueField.mapAlgHom_residue
          (Algebra.ofId B' B : B' →ₐ[B'] B) a).symm }
  let P : Stacks.Deformation.Examples.SchemeDeformationCategory (Λ := B') (k := k) X0 :=
    { base := B_obj
      scheme := X
      toBase := f
      flat := inferInstance
      specialMap := pullback.fst f pt
      specialCartesian := by
        dsimp only [X0, pt]
        exact IsPullback.of_hasPullback f pt }
  have hsm : Stacks.Deformation.IsSmooth
      (Stacks.Deformation.baseProjection
        (Stacks.Deformation.Examples.schemeDeformationCategoryProjection
          (Λ := B') (k := k) X0)) := by
    refine Stacks.Deformation.Examples.isSmooth_baseProjection_schemeDeformationCategoryProjection_of_lci
      (Λ := B') (k := k) X0 hdim hlci ?_
    have hset : ((X0.hom.smoothLocus : Set X0.left)ᶜ) =
        {x : X0.left | ¬ (X0.hom.stalkMap x).hom.FormallySmooth} := by
      ext x
      simp [Scheme.Hom.mem_smoothLocus]
    rw [hset]
    exact hfinite
  have hsurj_fobj : Function.Surjective f_obj.hom := by
    intro b
    obtain ⟨a, ha⟩ := hsurj b
    exact ⟨a, by
      change (Algebra.ofId B' B : B' →ₐ[B'] B) a = b
      simpa only [Algebra.ofId_apply, halg] using ha⟩
  have hlift : (𝟭 (ArtinianLocalAlgCat.{u, u, u} B' k)).IsHomLift f_obj f_obj :=
    CategoryTheory.Functor.IsHomLift.map (p := 𝟭 _) f_obj
  obtain ⟨P', h, aBase, hh, ha, hfac⟩ :=
    hsm f_obj hsurj_fobj B'_obj P f_obj hlift
  let p0 := Stacks.Deformation.Examples.schemeDeformationCategoryProjection
    (Λ := B') (k := k) X0
  haveI hhInst : p0.IsHomLift f_obj h := hh
  have hbaseobj : P'.base = B'_obj :=
    CategoryTheory.IsHomLift.domain_eq p0 f_obj h
  have hbase : h.base = eqToHom hbaseobj ≫ f_obj := by
    have hfac0 := CategoryTheory.IsHomLift.fac p0 f_obj h
    have hmap : p0.map h = h.base := rfl
    have hfac' : f_obj = eqToHom hbaseobj.symm ≫ h.base := by
      simpa [hmap] using hfac0
    rw [hfac']
    simp
  let e : Stacks.Deformation.Examples.baseSpec P'.base ⟶
      Stacks.Deformation.Examples.baseSpec B'_obj :=
    eqToHom (congrArg Stacks.Deformation.Examples.baseSpec hbaseobj)
  let f' : P'.scheme ⟶ Spec (CommRingCat.of B') := P'.toBase ≫ e
  have hcancel : eqToHom (congrArg Stacks.Deformation.Examples.baseSpec hbaseobj.symm) ≫ e =
      𝟙 (Stacks.Deformation.Examples.baseSpec B'_obj) := by
    dsimp only [e]
    simp [eqToHom_trans]
  have hbaseSpec_e : Stacks.Deformation.Examples.baseSpecMap h.base ≫ e =
      Spec.map (CommRingCat.ofHom φ) := by
    rw [hbase, Stacks.Deformation.Examples.baseSpecMap_comp,
      Stacks.Deformation.Examples.baseSpecMap_eqToHom]
    rw [Category.assoc, hcancel, Category.comp_id]
    have hring : f_obj.hom.toRingHom = φ := by
      ext x
      change (Algebra.ofId B' B : B' →ₐ[B'] B) x = φ x
      simp [Algebra.ofId_apply, halg]
    dsimp only [Stacks.Deformation.Examples.baseSpecMap]
    rw [hring]
  have hsq2 : IsPullback (𝟙 P'.scheme) P'.toBase (P'.toBase ≫ e) e :=
    IsPullback.of_horiz_isIso (CommSq.mk (by simp))
  have hpaste := CategoryTheory.IsPullback.paste_horiz h.cartesian hsq2
  have hp' : IsPullback h.map P.toBase (P'.toBase ≫ e)
      (Spec.map (CommRingCat.ofHom φ)) := by
    simpa only [Category.comp_id, hbaseSpec_e, P] using hpaste
  refine ⟨P'.scheme, f', h.map, ?_, ?_⟩
  · haveI : IsIso e := by
      change IsIso (eqToIso (congrArg Stacks.Deformation.Examples.baseSpec hbaseobj)).hom
      infer_instance
    haveI : Flat P'.toBase := P'.flat
    exact inferInstance
  · exact hp'

end HodgeAtoms.Stack
