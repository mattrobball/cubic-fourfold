module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianTorsion.Cube.Thickening.OpenTransport
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import StacksFrontier.AlgebraicGeometry.InvertibleLocal.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.Models.SpecialFiberPrincipal
public import StacksFrontier.AlgebraicGeometry.PicardFibreTrivial.ThickeningLift
public import StacksFrontier.AlgebraicGeometry.PicardFibreTrivial.FibreNeighbourhood
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.Modules.FreeSectionsBaseChange
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.UnitStalk
public import StacksFrontier.AlgebraicGeometry.FiniteTrivialize.TargetCover
public import StacksFrontier.AlgebraicGeometry.Descent.PreimageOpenOfIsPullback
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.fibreAcyclic
public import StacksFrontier.AlgebraicGeometry.DeRham.PoincareDuality.TopDifferentialAbelian
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Scheme
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
public import StacksFrontier.AlgebraicGeometry.Picard.TorsionRankBaseChange
public import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TensorProduct
open scoped TensorProduct
open scoped AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- Every element of a tensor product over a base change along a ring map `R →+* S`
in which every element of `S` is a unit times the image of an element of `R` can be
pinned down by one unit denominator: for some `t : R` with `algebraMap R S t` a unit
and some `m : M`, multiplying the element by `algebraMap R S t` gives the pure tensor
`1 ⊗ₜ m`. This is the algebraic heart of spreading a section out of a localization. -/
theorem tensor_common_denominator {R S M : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommMonoid M] [Module R M]
    (h : ∀ s : S, ∃ t : R, IsUnit (algebraMap R S t) ∧ ∃ a : R, s * algebraMap R S t = algebraMap R S a)
    (T : S ⊗[R] M) :
    ∃ t : R, IsUnit (algebraMap R S t) ∧ ∃ m : M,
      (algebraMap R S t) • T = (1 : S) ⊗ₜ[R] m := by
  let P : S ⊗[R] M → Prop := fun s =>
    ∃ t : R, IsUnit (algebraMap R S t) ∧ ∃ m : M,
      (algebraMap R S t) • s = (1 : S) ⊗ₜ[R] m
  have hpure : ∀ (b : S) (n : M), P (b ⊗ₜ n) := by
    intro b n
    obtain ⟨t, ht, a, ha⟩ := h b
    refine ⟨t, ht, a • n, ?_⟩
    show algebraMap R S t • (b ⊗ₜ[R] n) = 1 ⊗ₜ[R] (a • n)
    rw [show algebraMap R S t • (b ⊗ₜ[R] n) = (algebraMap R S t * b) ⊗ₜ[R] n from rfl]
    rw [mul_comm, ha]
    have ham : algebraMap R S a = a • (1 : S) := by rw [Algebra.smul_def a (1 : S), mul_one]
    rw [ham]
    exact smul_tmul (R := R) a (1 : S) n
  have hadd : ∀ x y : S ⊗[R] M, P x → P y → P (x + y) := by
    rintro x y ⟨t₁, ht₁, m₁, h₁⟩ ⟨t₂, ht₂, m₂, h₂⟩
    refine ⟨t₁ * t₂, by rw [map_mul]; exact ht₁.mul ht₂, t₂ • m₁ + t₁ • m₂, ?_⟩
    show algebraMap R S (t₁ * t₂) • (x + y) = 1 ⊗ₜ[R] (t₂ • m₁ + t₁ • m₂)
    have ham₁ : algebraMap R S t₂ = t₂ • (1 : S) := by rw [Algebra.smul_def t₂ (1 : S), mul_one]
    have ham₂ : algebraMap R S t₁ = t₁ • (1 : S) := by rw [Algebra.smul_def t₁ (1 : S), mul_one]
    have e₁ : (1 : S) ⊗ₜ[R] (t₂ • m₁) = algebraMap R S t₂ ⊗ₜ[R] m₁ := by
      rw [ham₁]; exact (smul_tmul (R := R) t₂ (1 : S) m₁).symm
    have e₂ : (1 : S) ⊗ₜ[R] (t₁ • m₂) = algebraMap R S t₁ ⊗ₜ[R] m₂ := by
      rw [ham₂]; exact (smul_tmul (R := R) t₁ (1 : S) m₂).symm
    rw [tmul_add, e₁, e₂, map_mul, smul_add]
    have hx : (algebraMap R S t₁ * algebraMap R S t₂) • x = algebraMap R S t₂ • (1 ⊗ₜ[R] m₁) := by
      rw [mul_comm, mul_smul, h₁]
    have hy : (algebraMap R S t₁ * algebraMap R S t₂) • y = algebraMap R S t₁ • (1 ⊗ₜ[R] m₂) := by
      rw [mul_smul, h₂]
    rw [hx, hy]
    show algebraMap R S t₂ • (1 ⊗ₜ[R] m₁) + algebraMap R S t₁ • (1 ⊗ₜ[R] m₂)
      = algebraMap R S t₂ ⊗ₜ[R] m₁ + algebraMap R S t₁ ⊗ₜ[R] m₂
    have k₁ : algebraMap R S t₂ • (1 ⊗ₜ[R] m₁) = algebraMap R S t₂ ⊗ₜ[R] m₁ := by
      show (algebraMap R S t₂ • (1 : S)) ⊗ₜ[R] m₁ = algebraMap R S t₂ ⊗ₜ[R] m₁
      rw [smul_eq_mul, mul_one]
    have k₂ : algebraMap R S t₁ • (1 ⊗ₜ[R] m₂) = algebraMap R S t₁ ⊗ₜ[R] m₂ := by
      show (algebraMap R S t₁ • (1 : S)) ⊗ₜ[R] m₂ = algebraMap R S t₁ ⊗ₜ[R] m₂
      rw [smul_eq_mul, mul_one]
    rw [k₁, k₂]
  exact TensorProduct.inductionOn T hpure hadd

/-- A TauCeti-invertible sheaf has Stacks-invertible underlying module sheaf. Locality of
invertibility plus the local trivializations of the bundle. -/
theorem stacks_isInvertible_of_invertible {X : Scheme.{u}} (L : InvertibleSheaf X) :
    Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L.obj := by
  classical
  obtain ⟨ι, W, hW, hWi⟩ :=
    (SheafOfModules.isInvertible_iff_exists_isOpenCover (X := X) (M := L.obj)).mp L.property
  refine (Stacks.Modules.isInvertible_iff_forall_isInvertible_restrict L.obj W hW).mpr
    fun i ↦ ?_
  obtain ⟨e⟩ := hWi i
  haveI hUnit : Stacks.SheafOfModules.IsInvertible (W i).toScheme.presheaf
      (W i).toScheme.ringCatSheaf.property
        (SheafOfModules.unit (W i).toScheme.ringCatSheaf) :=
    Stacks.SheafOfModules.isInvertible_unit _ _
  exact Stacks.SheafOfModules.isInvertible_of_iso _ _ e

/-- The first cohomology of the structure sheaf of the fibre of a genus-zero prestable family
over the residue field of a base point vanishes, by faithfully flat descent from the
algebraic closure of the residue field. -/
theorem unit_cohomology_vanishing_residueField
    {X S : Scheme.{u}} (π : X ⟶ S) [PrestableFamily π] (hgenus : Stack.GenusZero π) (s : S) :
    Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (π.fiber s).ringCatSheaf) 1) := by
  classical
  letI : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) :=
    ⟨π.fiberToSpecResidueField s⟩
  haveI : CompactSpace (π.fiber s) :=
    QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
  haveI : QuasiSeparatedSpace (π.fiber s) :=
    quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
  let K : Type u := AlgebraicClosure ↥(S.residueField s)
  let tK : Spec (.of K) ⟶ Spec (.of ↥(S.residueField s)) :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField s) K))
  let sK : Spec (.of K) ⟶ S := tK ≫ S.fromSpecResidueField s
  letI : (pullback π sK).Over (Spec (.of K)) := ⟨pullback.snd π sK⟩
  -- The projection from the geometric fibre to the residue-field fibre, as a pullback square.
  let g : pullback π sK ⟶ π.fiber s :=
    pullback.lift (pullback.fst π sK) (pullback.snd π sK ≫ tK) (by
      rw [pullback.condition, Category.assoc])
  have hg1 : g ≫ pullback.fst π (S.fromSpecResidueField s) = pullback.fst π sK :=
    pullback.lift_fst _ _ _
  have hg2 : g ≫ pullback.snd π (S.fromSpecResidueField s) = pullback.snd π sK ≫ tK :=
    pullback.lift_snd _ _ _
  have h₂ : IsPullback (pullback.fst π (S.fromSpecResidueField s))
      (pullback.snd π (S.fromSpecResidueField s)) π (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback π _
  have houter : IsPullback (g ≫ pullback.fst π (S.fromSpecResidueField s))
      (pullback.snd π sK) π (tK ≫ S.fromSpecResidueField s) := by
    rw [hg1]
    exact IsPullback.of_hasPullback π sK
  have H : IsPullback g (pullback.snd π sK) (π.fiberToSpecResidueField s) tK :=
    (IsPullback.paste_horiz_iff h₂ hg2).mp houter
  have h1 : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (pullback π sK).ringCatSheaf) 1) := hgenus K sK
  exact (TauCeti.AlgebraicGeometry.subsingleton_cohomology_unit_iff_of_isPullback
    (R := ↥(S.residueField s)) (R' := K) H 1).mp h1

/-- The TauCeti vanishing of the first cohomology of the structure sheaf gives the vanishing of
the first derived global sections computed in the Stacks module-cohomology formalism, which is
what the deformation-theory engine in `StacksFrontier` consumes. -/
theorem stacks_isZero_coh_unit_of_subsingleton {Y : Scheme.{u}}
    (h : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit Y.ringCatSheaf) 1)) :
    IsZero ((Stacks.PicardFibreTrivial.coh Y 1).obj
      (SheafOfModules.unit Y.ringCatSheaf)) := by
  classical
  set M := SheafOfModules.unit Y.ringCatSheaf with hM
  set FobjM := (_root_.SheafOfModules.toSheaf Y.ringCatSheaf).obj M with hF
  -- Transport the vanishing across the two comparison isomorphisms.
  have sA : Subsingleton ↥((CategoryTheory.Sheaf.functorH
      (Opens.grothendieckTopology ↥Y.toTopCat) 1).obj FobjM) := h
  have β := (Stacks.Cohomology.TopDegree.functorHIsoSectionsRightDerived Y.toTopCat 1).app
    FobjM
  have sB : Subsingleton ↥(((Stacks.Cohomology.Leray.sectionsFunctor Y.toTopCat ⊤).rightDerived
      1).obj FobjM) := β.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp sA
  have α := (Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso
    Y.ringCatSheaf ⊤ 1).app M
  have sC : Subsingleton ↥((CategoryTheory.forget₂
      (ModuleCat.{u} ↑(Y.ringCatSheaf.obj.obj (op ⊤))) AddCommGrpCat.{u}).obj
        ((Stacks.PicardFibreTrivial.coh Y 1).obj M)) :=
    α.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr sB
  have sD : Subsingleton ↥((Stacks.PicardFibreTrivial.coh Y 1).obj M) := sC
  exact ModuleCat.isZero_iff_subsingleton.mpr sD

/-- Pulling an invertible sheaf back along a morphism of schemes preserves Stacks-invertibility. -/
theorem stacks_isInvertible_pullback {Y Y' : Scheme.{u}} (u : Y' ⟶ Y)
    (M : InvertibleSheaf Y) :
    Stacks.SheafOfModules.IsInvertible Y'.presheaf Y'.ringCatSheaf.property
      ((Scheme.Modules.pullback u).obj M.obj) := by
  haveI := stacks_isInvertible_of_invertible M
  exact Stacks.Modules.isInvertible_pullback u M.obj

/-- **Triviality descends along a field extension.** If the pullback of `L` to the base change
of a prestable family along `Spec K' ⟶ S` (a point of `S` with values in a field `K'` extending
the residue field) is trivial, then the pullback of `L` to the fibre over `s` is trivial, by
injectivity of the pullback on torsion-rank of Picard classes along proper maps of schemes
over fields. -/
theorem fibre_trivial_of_fieldExtension {X S : Scheme.{u}} (π : X ⟶ S)
    [PrestableFamily π] (L : InvertibleSheaf X) (s : S) {K' : Type u} [Field K']
    (φ : ↥(S.residueField s) →+* K') :
    Nonempty ((InvertibleSheaf.pullback (pullback.fst π
        (Spec.map (CommRingCat.ofHom φ) ≫ S.fromSpecResidueField s))).obj L ≅
      InvertibleSheaf.trivial (pullback π
        (Spec.map (CommRingCat.ofHom φ) ≫ S.fromSpecResidueField s))) →
    Nonempty ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj ≅
      SheafOfModules.unit (π.fiber s).ringCatSheaf) := by
  classical
  intro ht
  let K : Type u := K'
  let μ : Spec (.of K) ⟶ Spec (.of ↥(S.residueField s)) := Spec.map (CommRingCat.ofHom φ)
  let r : Spec (.of ↥(S.residueField s)) ⟶ S := S.fromSpecResidueField s
  let t : Spec (.of K) ⟶ S := μ ≫ r
  -- The underlying module isomorphism, in the `unit` spelling.
  obtain ⟨e⟩ := ht
  have heq : (SheafOfModules.isInvertible _).ι.obj (InvertibleSheaf.trivial (pullback π t)) =
      SheafOfModules.free (R := (pullback π t).ringCatSheaf) PUnit.{u + 1} :=
    (CategoryTheory.ObjectProperty.ι_obj _).trans (InvertibleSheaf.trivial_obj _)
  have e_mod : (Scheme.Modules.pullback (pullback.fst π t)).obj L.obj ≅
      SheafOfModules.unit (pullback π t).ringCatSheaf := by
    have e1 := (SheafOfModules.isInvertible _).ι.mapIso e ≪≫
      eqToIso heq ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit _
    rwa [CategoryTheory.ObjectProperty.ι_obj (SheafOfModules.isInvertible _),
      InvertibleSheaf.pullback_obj_obj] at e1
  -- The base change of the fibre along `μ` is identified with `X_t`.
  let P : Scheme.{u} := pullback π t
  let Q : Scheme.{u} := pullback (π.fiberToSpecResidueField s) μ
  let g : P ⟶ π.fiber s :=
    pullback.lift (pullback.fst π t) (pullback.snd π t ≫ μ) (by
      rw [pullback.condition, Category.assoc])
  have hg1 : g ≫ π.fiberι s = pullback.fst π t := pullback.lift_fst _ _ _
  have hg2 : g ≫ π.fiberToSpecResidueField s = pullback.snd π t ≫ μ :=
    pullback.lift_snd _ _ _
  have h₂ : IsPullback (π.fiberι s) (π.fiberToSpecResidueField s) π r :=
    IsPullback.of_hasPullback π r
  have houter : IsPullback (g ≫ π.fiberι s) (pullback.snd π t) π (μ ≫ r) := by
    rw [hg1]; exact IsPullback.of_hasPullback π t
  have H : IsPullback g (pullback.snd π t) (π.fiberToSpecResidueField s) μ :=
    (IsPullback.paste_horiz_iff h₂ hg2).mp houter
  have hfst : pullback.fst (π.fiberToSpecResidueField s) μ = H.isoPullback.inv ≫ g :=
    H.isoPullback_inv_fst.symm
  haveI : PrestableFamily (π.fiberToSpecResidueField s) := PrestableFamily.pullback_snd π _
  haveI : IsProper (π.fiberToSpecResidueField s) := inferInstance
  -- The class of `L` on the fibre and of its pullback to the base change.
  let M : (π.fiber s).Modules := (Scheme.Modules.pullback (π.fiberι s)).obj L.obj
  have hM : Stacks.SheafOfModules.IsInvertible (π.fiber s).presheaf
      (π.fiber s).ringCatSheaf.property M :=
    stacks_isInvertible_pullback (π.fiberι s) L
  have hMs : Stacks.SheafOfModules.IsInvertible (π.fiber s).presheaf
      (Stacks.RingedSpace.structureIsSheaf (π.fiber s).toRingedSpace) M := hM
  -- `N` is the pullback of the module whose pullback is `X_t`, via the comparison isomorphism.
  have hMN : (Scheme.Modules.pullback (pullback.fst (π.fiberToSpecResidueField s) μ)).obj M ≅
      (Scheme.Modules.pullback H.isoPullback.inv).obj
        ((Scheme.Modules.pullback (pullback.fst π t)).obj L.obj) := by
    have h1 := (Scheme.Modules.pullbackComp (pullback.fst (π.fiberToSpecResidueField s) μ)
      (π.fiberι s)).app L.obj
    rw [hfst, Category.assoc, hg1] at h1
    -- h1 : (pullback (H.isoPullback.inv ≫ g)).obj M ≅
    --        (pullback (H.isoPullback.inv ≫ pullback.fst π t)).obj L.obj
    have h2 := (Scheme.Modules.pullbackComp H.isoPullback.inv (pullback.fst π t)).app L.obj
    rw [hfst]
    exact h1 ≪≫ h2.symm
  -- The Picard class of `N` vanishes, so by injectivity along `μ` that of `M` vanishes.
  have hNs : Stacks.SheafOfModules.IsTrivial Q.presheaf
      (Stacks.RingedSpace.structureIsSheaf Q.toRingedSpace)
      ((Scheme.Modules.pullback (pullback.fst (π.fiberToSpecResidueField s) μ)).obj M) :=
    ⟨hMN ≪≫ (Scheme.Modules.pullback H.isoPullback.inv).mapIso e_mod ≪≫
      Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso H.isoPullback.inv⟩
  have hMf := Stacks.RingedSpace.modulePullback_isInvertible_of
    (pullback.fst (π.fiberToSpecResidueField s) μ).toLRSHom.toShHom M hMs
  have key1 := Stacks.Picard.pullbackClass_classOf
    (pullback.fst (π.fiberToSpecResidueField s) μ).toLRSHom.toShHom M hMs
  have key2 := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ hMf).mpr hNs
  have hzero : Stacks.Picard.schemePullbackClass
      (pullback.fst (π.fiberToSpecResidueField s) μ)
      (0 : Stacks.AlgebraicGeometry.Scheme.picardGroup (π.fiber s)) = 0 :=
    map_zero (Stacks.Picard.schemePullbackClassHom _)
  have hec : Stacks.Picard.schemePullbackClass (pullback.fst (π.fiberToSpecResidueField s) μ)
      (Stacks.SheafOfModules.picardClass (π.fiber s).presheaf
        (Stacks.RingedSpace.structureIsSheaf (π.fiber s).toRingedSpace) M hMs) = 0 :=
    key1.trans key2
  have hM_zero : Stacks.SheafOfModules.picardClass (π.fiber s).presheaf
      (Stacks.RingedSpace.structureIsSheaf (π.fiber s).toRingedSpace) M hMs = 0 :=
    (Stacks.AlgebraicGeometry.injective_schemePullbackClass_of_isProper φ
      (π.fiberToSpecResidueField s)) (hec.trans hzero.symm)
  exact (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ hMs).mp hM_zero

/-- A single trivial geometric fibre over a point `z` of the base forces the fibre of `π`
over `z` to be trivial. -/
theorem fibre_trivial_of_geometric_fiber {S X : Scheme.{u}} (π : X ⟶ S)
    [PrestableFamily π] (L : InvertibleSheaf X) (z : S)
    (htriv : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (t : Spec (.of K) ⟶ S),
      t default = z ∧
        Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj L ≅
          InvertibleSheaf.trivial (pullback π t))) :
    Nonempty ((Scheme.Modules.pullback (π.fiberι z)).obj L.obj ≅
      SheafOfModules.unit (π.fiber z).ringCatSheaf) := by
  classical
  obtain ⟨K, _, _, t, htz, htri⟩ := htriv
  set x₀ : Spec (.of K) := IsLocalRing.closedPoint K with hx₀
  have hx₀z : t x₀ = z := by
    rw [hx₀, show t (IsLocalRing.closedPoint K) = t default from congrArg t
      (Subsingleton.elim _ _)]
    exact htz
  have ht_eq : t = Spec.map (CommRingCat.ofHom
      (S.descResidueField (Scheme.stalkClosedPointTo t)).hom) ≫
      S.fromSpecResidueField (t x₀) :=
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S t).symm
  subst hx₀z
  rw [ht_eq] at htri
  exact fibre_trivial_of_fieldExtension π L (t x₀)
    (S.descResidueField (Scheme.stalkClosedPointTo t)).hom htri


/-- On the affine model `Spec Γ(S, U₀)` at the prime `pR`, pulling back along the local
lens `T = Spec (O_{S,z})` makes `L` trivial if the fibre over `z` is trivial. -/
theorem local_trivialization_from_fiber_trivial {X S : Scheme.{u}} (π : X ⟶ S)
    [PrestableFamily π] (hgenus : Stack.GenusZero π) [IsLocallyNoetherian S]
    (L : InvertibleSheaf X) (U₀ : S.Opens) (hU₀ : IsAffineOpen U₀) (z : S) (hzU₀ : z ∈ U₀)
    (e_z : (Scheme.Modules.pullback (π.fiberι z)).obj L.obj ≅
      SheafOfModules.unit (π.fiber z).ringCatSheaf) :
    let A := Γ(S, U₀)
    let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
    let R₀ := Localization.AtPrime pR.asIdeal
    let T := Spec (.of R₀)
    let q : T ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap A R₀)) ≫ hU₀.isoSpec.inv ≫ U₀.ι
    Nonempty ((Scheme.Modules.pullback (pullback.fst π q)).obj L.obj ≅
      SheafOfModules.unit (pullback π q).ringCatSheaf) := by
  classical
  let A : Type u := Γ(S, U₀)
  let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
  let R₀ : Type u := Localization.AtPrime pR.asIdeal
  have hnoethA : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  haveI : IsNoetherianRing R₀ := inferInstance
  let T : Scheme.{u} := Spec (.of R₀)
  let y : T := IsLocalRing.closedPoint R₀
  haveI : IsLocallyNoetherian T := isLocallyNoetherian_Spec.mpr inferInstance
  have hy : IsClosed ({y} : Set T) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr
      (IsLocalRing.maximalIdeal.isMaximal R₀)
  let q : T ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A R₀)) ≫
    hU₀.isoSpec.inv ≫ U₀.ι
  have hqy : q y = z := by
    show (Spec.map (CommRingCat.ofHom (algebraMap A R₀)) ≫ hU₀.isoSpec.inv ≫ U₀.ι) y = z
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap A R₀)) y = pR := by
      show PrimeSpectrum.comap (algebraMap A R₀) y = pR
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.comap_asIdeal]
      show (IsLocalRing.maximalIdeal R₀).comap (algebraMap A R₀) = pR.asIdeal
      ext a
      rw [Ideal.mem_comap]
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff (R := A) (S := R₀)
        (I := pR.asIdeal) a
    have key := Scheme.Hom.comp_apply hU₀.isoSpec.hom hU₀.isoSpec.inv ⟨z, hzU₀⟩
    have h3 : hU₀.isoSpec.hom ⟨z, hzU₀⟩ = pR := rfl
    rw [Iso.hom_inv_id, h3] at key
    rw [h1, ← key]
    rfl
  let P : Scheme.{u} := pullback π q
  let f : P ⟶ T := pullback.snd π q
  haveI : PrestableFamily f := PrestableFamily.pullback_snd π q
  have hgenusf : Stack.GenusZero f :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π q) hgenus
  have hdim : topologicalKrullDim (f.fiber y) ≤ 1 :=
    topologicalKrullDim_fiber_le_one f
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f)) y
  have hH1 : IsZero ((Stacks.PicardFibreTrivial.coh (f.fiber y) 1).obj
      (SheafOfModules.unit (f.fiber y).ringCatSheaf)) :=
    stacks_isZero_coh_unit_of_subsingleton
      (unit_cohomology_vanishing_residueField f hgenusf y)
  -- ## Step C: triviality of `L` on the fibre of `f` at `y`.
  set L' : P.Modules := (Scheme.Modules.pullback (pullback.fst π q)).obj L.obj
  have hL'inv : Stacks.SheafOfModules.IsInvertible P.presheaf
      (Stacks.structureSheafRing P.toRingedSpace).property L' :=
    stacks_isInvertible_pullback (pullback.fst π q) L
  rw [← hqy] at e_z
  set a : f.fiber y ⟶ P := f.fiberι y
  let m' : Spec (.of (T.residueField y)) ⟶ Spec (.of (S.residueField (q y))) :=
    Spec.map (CommRingCat.ofHom (q.residueFieldMap y).hom)
  let r : Spec (.of (S.residueField (q y))) ⟶ S := S.fromSpecResidueField (q y)
  have hbase' : T.fromSpecResidueField y ≫ q = m' ≫ r :=
    (q.SpecMap_residueFieldMap_fromSpecResidueField y).symm
  -- The canonical map of fibres `f.fiber y → π.fiber (q y)`.
  let g : f.fiber y ⟶ π.fiber (q y) :=
    pullback.lift (a ≫ pullback.fst π q) (f.fiberToSpecResidueField y ≫ m') (by
      have h1 : a ≫ f = f.fiberToSpecResidueField y ≫ T.fromSpecResidueField y :=
        pullback.condition
      calc (a ≫ pullback.fst π q) ≫ π
          = a ≫ (pullback.fst π q ≫ π) := Category.assoc _ _ _
        _ = a ≫ (pullback.snd π q ≫ q) := by rw [pullback.condition]
        _ = (a ≫ f) ≫ q := (Category.assoc _ _ _).symm
        _ = (f.fiberToSpecResidueField y ≫ T.fromSpecResidueField y) ≫ q := by rw [h1]
        _ = f.fiberToSpecResidueField y ≫ (T.fromSpecResidueField y ≫ q) :=
            Category.assoc _ _ _
        _ = f.fiberToSpecResidueField y ≫ (m' ≫ r) := by rw [hbase']
        _ = (f.fiberToSpecResidueField y ≫ m') ≫ r := (Category.assoc _ _ _).symm)
  have hgf : g ≫ π.fiberι (q y) = a ≫ pullback.fst π q := pullback.lift_fst _ _ _
  have e_mod : (Scheme.Modules.pullback a).obj L' ≅
      SheafOfModules.unit (f.fiber y).ringCatSheaf := by
    have h1 := (Scheme.Modules.pullbackComp g (π.fiberι (q y))).app L.obj
    rw [hgf] at h1
    have h2 := (Scheme.Modules.pullbackComp a (pullback.fst π q)).app L.obj
    exact h2 ≪≫ h1.symm ≪≫ (Scheme.Modules.pullback g).mapIso e_z ≪≫
      Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso g
  -- ## Step D: trivialization on the henselization near `y`.
  haveI : IsProper f := inferInstance
  obtain ⟨V_T, hyV, ⟨e_V⟩⟩ := Stacks.PicardFibreTrivial.exists_restrict_iso_unit_of_fiber
    f y hy hdim hH1 L' e_mod
  have hVT : V_T = ⊤ := IsLocalRing.closedPoint_mem_iff V_T |>.mp hyV
  rw [hVT] at e_V
  -- Transport the trivialization across `(f ⁻¹ᵁ ⊤).toScheme ≅ P` to a global one.
  have hrange : Set.range (f ⁻¹ᵁ ⊤).ι = Set.univ := by
    rw [Scheme.Opens.range_ι]
    simp
  let ε₁ : (f ⁻¹ᵁ ⊤).toScheme ≅ P :=
    IsOpenImmersion.isoOfRangeEq (f ⁻¹ᵁ ⊤).ι (𝟙 P) (by rw [hrange]; simp [Set.range_eq_univ])
  have hε₁ : ε₁.hom ≫ 𝟙 P = (f ⁻¹ᵁ ⊤).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (f ⁻¹ᵁ ⊤).ι (𝟙 P) _
  have e_P : L'.restrict (𝟙 P) ≅ SheafOfModules.unit P.ringCatSheaf :=
    Stacks.SheafOfModules.restrictIsoUnitOfIsoOver L' ε₁ hε₁ e_V
  have e_glob : L' ≅ SheafOfModules.unit P.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorId).app L').symm ≪≫ e_P
  exact ⟨e_glob⟩


/-- A stalk basis cannot lie in `𝔪 · M`. -/
theorem not_mem_maximalIdeal_smul_of_bijective
    {R : Type u} [CommRing R] [IsLocalRing R]
    {M : Type u} [AddCommMonoid M] [Module R M]
    {s : M} (hbasis : Function.Bijective (fun r : R => r • s)) :
    s ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  intro hmem
  let e : R ≃ₗ[R] M :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M s) hbasis
  have he1 : e 1 = s := by
    show ((1 : R) • s) = s
    exact one_smul _ _
  have hmap : Submodule.map e.toLinearMap (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
    have h : Submodule.map e.toLinearMap
        (IsLocalRing.maximalIdeal R • (⊤ : Submodule R R)) =
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'', Submodule.map_top,
        LinearMap.range_eq_top.mpr e.surjective]
    rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h
  rw [← hmap] at hmem
  obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hmem
  have h1 : e r = e 1 := hr'.trans he1.symm
  have hr1 : r = 1 := e.injective h1
  rw [hr1, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
  exact hr isUnit_one


/-- Pulling a germ in `𝔪 · ⊤` along a morphism of schemes keeps it in `𝔪 · ⊤`. -/
theorem pullbackStalk_mem_maximalIdeal_smul
    {Y X : Scheme.{u}} (p : Y ⟶ X) (L : X.Modules) (y : Y) (m : Γ(L, ⊤))
    (hmem : L.presheaf.germ ⊤ (p y) (TopologicalSpace.Opens.mem_top (p y)) m ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk (p y)) •
        (⊤ : Submodule (X.presheaf.stalk (p y)) (L.presheaf.stalk (p y)))) :
    Stacks.Divisors.pullbackStalk p L y
        (L.presheaf.germ ⊤ (p y) (TopologicalSpace.Opens.mem_top (p y)) m) ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) •
        (⊤ : Submodule (Y.presheaf.stalk y)
          (((Scheme.Modules.pullback p).obj L).presheaf.stalk y)) := by
  letI : Algebra (X.presheaf.stalk (p y)) (Y.presheaf.stalk y) :=
    (p.stalkMap y).hom.toAlgebra
  have hθmax : ∀ r : X.presheaf.stalk (p y),
      r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (p y)) →
        (p.stalkMap y).hom r ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
    intro r hr
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr ⊢
    exact fun hu => hr (isUnit_map_iff (p.stalkMap y).hom r |>.mp hu)
  refine Submodule.smul_induction_on (p := fun x =>
    Stacks.Divisors.pullbackStalk p L y x ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) •
        (⊤ : Submodule (Y.presheaf.stalk y)
          (((Scheme.Modules.pullback p).obj L).presheaf.stalk y))) hmem ?_ ?_
  · intro r hr n _
    rw [Stacks.Divisors.pullbackStalk_smul]
    exact Submodule.smul_mem_smul (I := IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
      (N := (⊤ : Submodule (Y.presheaf.stalk y)
        (((Scheme.Modules.pullback p).obj L).presheaf.stalk y)))
      (hθmax r hr) Submodule.mem_top
  · intro x y' hx hy
    have hadd : Stacks.Divisors.pullbackStalk p L y (x + y') =
        Stacks.Divisors.pullbackStalk p L y x + Stacks.Divisors.pullbackStalk p L y y' := by
      unfold Stacks.Divisors.pullbackStalk
      rw [TensorProduct.tmul_add, map_add]
    rw [hadd]
    exact Submodule.add_mem _ hx hy


/-- The denominator argument on the affine model produces a section `m` of `L₀` that does not
vanish at the points of the fibre over `pR`. -/
theorem exists_section_nonvanishing {X S : Scheme.{u}} (π : X ⟶ S)
    [PrestableFamily π] [IsLocallyNoetherian S] (L : InvertibleSheaf X)
    (U₀ : S.Opens) (hU₀ : IsAffineOpen U₀) (z : S) (hzU₀ : z ∈ U₀)
    (e_glob :
      let A := Γ(S, U₀)
      let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
      let R₀ := Localization.AtPrime pR.asIdeal
      let q : Spec (.of R₀) ⟶ S :=
        Spec.map (CommRingCat.ofHom (algebraMap A R₀)) ≫ hU₀.isoSpec.inv ≫ U₀.ι
      (Scheme.Modules.pullback (pullback.fst π q)).obj L.obj ≅
        SheafOfModules.unit (pullback π q).ringCatSheaf) :
    let A := Γ(S, U₀)
    let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
    let R₀ := Localization.AtPrime pR.asIdeal
    let T := Spec (.of R₀)
    let S₀ := Spec (.of A)
    let φ₀ : S₀ ⟶ S := hU₀.isoSpec.inv ≫ U₀.ι
    let X₀ := pullback π φ₀
    let j₀ : X₀ ⟶ X := pullback.fst π φ₀
    let i₀ : X₀ ⟶ S₀ := pullback.snd π φ₀
    let L₀ : X₀.Modules := (Scheme.Modules.pullback j₀).obj L.obj
    letI : ∀ x : X₀.toRingedSpace.carrier,
        IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X₀.toRingedSpace x) :=
      fun x => X₀.toLocallyRingedSpace.isLocalRing x
    letI : Stacks.SheafOfModules.IsInvertible X₀.toRingedSpace.presheaf
        (Stacks.structureSheafRing X₀.toRingedSpace).property L₀ :=
      stacks_isInvertible_pullback j₀ L
    ∃ m : Γ(L₀, ⊤),
      ∀ w : X₀, i₀ w = pR →
        w ∈ Stacks.SheafOfModules.nonvanishingOpen
          (X := X₀.toRingedSpace) L₀ (Stacks.SheafOfModules.sectionsOfTop L₀ m) := by
  classical
  let A : Type u := Γ(S, U₀)
  let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
  let R₀ : Type u := Localization.AtPrime pR.asIdeal
  let T : Scheme.{u} := Spec (.of R₀)
  let y : T := IsLocalRing.closedPoint R₀
  let S₀ : Scheme.{u} := Spec (.of A)
  let φ₀ : S₀ ⟶ S := hU₀.isoSpec.inv ≫ U₀.ι
  haveI : IsOpenImmersion φ₀ := inferInstance
  let X₀ : Scheme.{u} := pullback π φ₀
  let j₀ : X₀ ⟶ X := pullback.fst π φ₀
  let i₀ : X₀ ⟶ S₀ := pullback.snd π φ₀
  haveI : PrestableFamily i₀ := PrestableFamily.pullback_snd π φ₀
  haveI : IsProper i₀ := inferInstance
  haveI : QuasiCompact i₀ := inferInstance
  haveI : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace i₀
  haveI : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_quasiSeparated i₀
  let L₀ : X₀.Modules := (Scheme.Modules.pullback j₀).obj L.obj
  have hL₀inv : Stacks.SheafOfModules.IsInvertible X₀.sheaf.obj
      X₀.ringCatSheaf.property L₀ :=
    stacks_isInvertible_pullback j₀ L
  haveI : L₀.IsQuasicoherent := Stacks.Divisors.isQuasicoherent_of_isInvertible L₀
  let tHat : T ⟶ S₀ := Spec.map (CommRingCat.ofHom (algebraMap A R₀))
  haveI : Flat tHat :=
    Flat.SpecMap_iff.mpr
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat R₀ pR.asIdeal.primeCompl))
  haveI : IsAffine S₀ := inferInstance
  haveI : IsAffine T := inferInstance
  let q : T ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A R₀)) ≫
    hU₀.isoSpec.inv ≫ U₀.ι
  let P : Scheme.{u} := pullback π q
  let L' : P.Modules := (Scheme.Modules.pullback (pullback.fst π q)).obj L.obj
  let P' : Scheme.{u} := pullback i₀ tHat
  let p : P' ⟶ X₀ := pullback.fst i₀ tHat
  let k : P' ⟶ T := pullback.snd i₀ tHat
  have Houter : IsPullback (p ≫ j₀) k π (tHat ≫ φ₀) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback i₀ tHat)
      (IsPullback.of_hasPullback π φ₀)
  have hqφ : q = tHat ≫ φ₀ := (Category.assoc _ _ _).symm
  have Houter' : IsPullback (p ≫ j₀) k π q := hqφ.symm ▸ Houter
  let Cc : P' ≅ P := Houter'.isoPullback
  have hCc1 : Cc.hom ≫ pullback.fst π q = p ≫ j₀ := Houter'.isoPullback_hom_fst
  have hCc2 : Cc.hom ≫ pullback.snd π q = k := Houter'.isoPullback_hom_snd
  -- The base change of `L₀` to `P'` is trivial: it matches `Cc^* L'`.
  let τ_p : (Scheme.Modules.pullback p).obj L₀ ≅
      SheafOfModules.unit P'.ringCatSheaf := by
    have h1 := (Scheme.Modules.pullbackComp p j₀).app L.obj
    have h2 : (Scheme.Modules.pullback (p ≫ j₀)).obj L.obj ≅
        (Scheme.Modules.pullback Cc.hom).obj L' := by
      rw [← hCc1]
      exact (Scheme.Modules.pullbackComp Cc.hom (pullback.fst π q)).app L.obj |>.symm
    exact h1 ≪≫ h2 ≪≫ (Scheme.Modules.pullback Cc.hom).mapIso e_glob ≪≫
      Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso Cc.hom
  -- The unit section of `P'`, transported through `τ_p⁻¹` to the pullback.
  let σ' : Γ((Scheme.Modules.pullback p).obj L₀, ⊤) :=
    (τ_p.symm.hom).app ⊤ (Stacks.SheafOfModules.unitSection P'.toRingedSpace ⊤)
  letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra tHat
  letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule i₀ L₀ ⊤
  letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule k
    ((Scheme.Modules.pullback p).obj L₀) ⊤
  obtain ⟨e, he⟩ :=
    Stacks.AlgebraicGeometry.SectionsBaseChange.exists_linearEquiv_sections_baseChange
      (H := IsPullback.of_hasPullback i₀ tHat) (F := L₀)
  -- The henselization `T` is a localization of the affine model at `pR`; clear denominators.
  have hproof : ∀ s : Γ(T, ⊤), ∃ t : Γ(S₀, ⊤),
      IsUnit (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t) ∧
        ∃ a : Γ(S₀, ⊤), s * algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t = algebraMap Γ(S₀, ⊤) Γ(T, ⊤) a := by
    intro s
    let iA : Γ(S₀, ⊤) ≃+* A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
    let iB : Γ(T, ⊤) ≃+* R₀ := (Scheme.ΓSpecIso (.of R₀)).commRingCatIsoToRingEquiv
    have hnat : ∀ t : Γ(S₀, ⊤),
        iB (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t) = algebraMap A R₀ (iA t) := by
      intro t
      have nat := Scheme.ΓSpecIso_naturality (R := .of A) (S := .of R₀)
        (CommRingCat.ofHom (algebraMap A R₀))
      have h1 := congrArg CommRingCat.Hom.hom nat
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h1
      have h2 := congrArg (fun f : Γ(S₀, ⊤) →+* R₀ => f t) h1
      have happ : (tHat.appLE ⊤ ⊤
          (show (⊤ : TopologicalSpace.Opens T) ≤ tHat ⁻¹ᵁ (⊤ : TopologicalSpace.Opens S₀)
            from by rw [Scheme.Hom.preimage_top])) = tHat.appTop :=
        (Scheme.Hom.app_eq_appLE tHat).symm
      show ((Scheme.ΓSpecIso (.of R₀)).hom.hom) (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t) =
        algebraMap A R₀ (iA t)
      rw [show (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t) = (tHat.appLE ⊤ ⊤ _).hom t from rfl,
        happ]
      exact h2
    obtain ⟨x, hx⟩ := IsLocalization.surj pR.asIdeal.primeCompl (iB s)
    have ht_unit : IsUnit (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) (iA.symm x.2.1)) := by
      have hu : IsUnit (algebraMap A R₀ x.2.1) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (R := A) (S := R₀)
          (I := pR.asIdeal) x.2.1).mpr x.2.2
      have h5 : iB (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) (iA.symm x.2.1)) = algebraMap A R₀ x.2.1 := by
        rw [hnat (iA.symm x.2.1)]
        congr 1
        exact RingEquiv.apply_symm_apply iA x.2.1
      have h4 : algebraMap Γ(S₀, ⊤) Γ(T, ⊤) (iA.symm x.2.1) =
          iB.symm (algebraMap A R₀ x.2.1) := by
        rw [← h5]
        exact (RingEquiv.symm_apply_apply iB _).symm
      rw [h4]
      exact RingHom.isUnit_map iB.symm.toRingHom hu
    refine ⟨iA.symm x.2.1, ht_unit, iA.symm x.1, ?_⟩
    have hmul : iB (s * algebraMap Γ(S₀, ⊤) Γ(T, ⊤) (iA.symm x.2.1)) =
        iB (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) (iA.symm x.1)) := by
      rw [map_mul, hnat, hnat, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hx]
    exact iB.injective hmul
  obtain ⟨t₀, ht₀unit, m, hm⟩ := tensor_common_denominator hproof (e.symm σ')
  have hσ : (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀) • σ' =
      Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections p L₀ ⊤ m := by
    have hA : e ((algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀) • e.symm σ') =
        (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀) • σ' := by
      rw [map_smul, LinearEquiv.apply_symm_apply]
    rw [hm, he (1 : Γ(T, ⊤)) m, one_smul,
      Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom_top] at hA
    exact hA.symm
  -- ## Step E, stage 4: the section `m` does not vanish on the special fibre.
  haveI : Stacks.SheafOfModules.IsInvertible X₀.toRingedSpace.presheaf
      (Stacks.structureSheafRing X₀.toRingedSpace).property L₀ := hL₀inv
  haveI : ∀ x : X₀.toRingedSpace.carrier,
      IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X₀.toRingedSpace x) :=
    fun z => X₀.toLocallyRingedSpace.isLocalRing z
  have htHat_y : tHat y = pR := by
    show PrimeSpectrum.comap (algebraMap A R₀) y = pR
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    show (IsLocalRing.maximalIdeal R₀).comap (algebraMap A R₀) = pR.asIdeal
    ext a
    rw [Ideal.mem_comap]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff (R := A) (S := R₀)
      (I := pR.asIdeal) a
  have hU_s : ∀ w : X₀, i₀ w = pR →
      w ∈ Stacks.SheafOfModules.nonvanishingOpen (X := X₀.toRingedSpace) L₀
        (Stacks.SheafOfModules.sectionsOfTop L₀ m) := by
    intro w hw
    refine (Stacks.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_iff
      (X := X₀.toRingedSpace) (L := L₀) (m := m) (x := w)).mpr ?_
    intro hĝmem
    have hĝmem' : L₀.presheaf.germ ⊤ w (TopologicalSpace.Opens.mem_top w) m ∈
        IsLocalRing.maximalIdeal (X₀.presheaf.stalk w) •
          (⊤ : Submodule (X₀.presheaf.stalk w) (L₀.presheaf.stalk w)) := hĝmem
    -- The point factors through the henselization.
    have hi : i₀ w = tHat y := by rw [hw, ← htHat_y]
    obtain ⟨ŵ, hŵp, hŵk⟩ :=
      Stacks.AlgebraicGeometry.IsPullback.exists_preimage
        (IsPullback.of_hasPullback i₀ tHat) w y hi
    haveI : ∀ z : X₀, IsLocalRing (X₀.presheaf.stalk z) :=
      fun z => X₀.toLocallyRingedSpace.isLocalRing z
    haveI : ∀ z : P', IsLocalRing (P'.presheaf.stalk z) :=
      fun z => P'.toLocallyRingedSpace.isLocalRing z
    subst hŵp
    have hΦ_mem : Stacks.Divisors.pullbackStalk p L₀ ŵ
        (L₀.presheaf.germ ⊤ (p ŵ) (TopologicalSpace.Opens.mem_top (p ŵ)) m) ∈
          IsLocalRing.maximalIdeal (P'.presheaf.stalk ŵ) •
            (⊤ : Submodule (P'.presheaf.stalk ŵ)
              (((Scheme.Modules.pullback p).obj L₀).presheaf.stalk ŵ)) :=
      pullbackStalk_mem_maximalIdeal_smul p L₀ ŵ m hĝmem'
    have hgerm1 : Stacks.Divisors.pullbackStalk p L₀ ŵ
        (L₀.presheaf.germ ⊤ (p ŵ) (TopologicalSpace.Opens.mem_top (p ŵ)) m) =
      ((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
        (TopologicalSpace.Opens.mem_top ŵ)
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections p L₀ ⊤ m) :=
      Stacks.Divisors.pullbackStalk_germ p L₀ ŵ ⊤
        (TopologicalSpace.Opens.mem_top (p ŵ)) m
    rw [hgerm1, ← hσ] at hΦ_mem
    have hkT : (⊤ : TopologicalSpace.Opens P') ≤ k ⁻¹ᵁ (⊤ : TopologicalSpace.Opens T) := by
      rw [Scheme.Hom.preimage_top]
    have h3 : ((algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀) • σ' :
          Γ((Scheme.Modules.pullback p).obj L₀, ⊤)) =
        (k.appLE ⊤ ⊤ hkT).hom (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀) • σ' := rfl
    rw [h3] at hΦ_mem
    rw [show (((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
          (TopologicalSpace.Opens.mem_top ŵ)
          ((k.appLE ⊤ ⊤ hkT).hom (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀) • σ')) =
        Stacks.SheafOfModules.TensorStalkRingedSpace.ringGerm P'.toRingedSpace ŵ ⊤ (TopologicalSpace.Opens.mem_top ŵ)
          ((k.appLE ⊤ ⊤ hkT).hom (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀)) •
        (((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
          (TopologicalSpace.Opens.mem_top ŵ) σ') from
      Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul P'.toRingedSpace
        (((Scheme.Modules.pullback p).obj L₀).val) ŵ ⊤
        (TopologicalSpace.Opens.mem_top ŵ)
        ((k.appLE ⊤ ⊤ hkT).hom (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀)) σ'] at hΦ_mem
    have hring : IsUnit (Stacks.SheafOfModules.TensorStalkRingedSpace.ringGerm P'.toRingedSpace ŵ ⊤
        (TopologicalSpace.Opens.mem_top ŵ)
        ((k.appLE ⊤ ⊤ hkT).hom (algebraMap Γ(S₀, ⊤) Γ(T, ⊤) t₀))) :=
      RingHom.isUnit_map (Stacks.SheafOfModules.TensorStalkRingedSpace.ringGerm P'.toRingedSpace ŵ ⊤
        (TopologicalSpace.Opens.mem_top ŵ))
        (RingHom.isUnit_map ((k.appLE ⊤ ⊤ hkT).hom) ht₀unit)
    -- cancel the unit factor
    have h4 : (((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
          (TopologicalSpace.Opens.mem_top ŵ) σ') ∈
        IsLocalRing.maximalIdeal (P'.presheaf.stalk ŵ) •
          (⊤ : Submodule (P'.presheaf.stalk ŵ)
            (((Scheme.Modules.pullback p).obj L₀).presheaf.stalk ŵ)) := by
      have hsub := Submodule.smul_mem _ (↑hring.unit⁻¹) hΦ_mem
      rwa [smul_smul, hring.val_inv_mul, one_smul] at hsub
    -- the germ of `σ'` is a stalk basis, so it cannot lie in `𝔪 · ⊤`
    have hbasis : Stacks.Divisors.IsStalkBasis ((Scheme.Modules.pullback p).obj L₀) ŵ
        (((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
          (TopologicalSpace.Opens.mem_top ŵ) σ') := by
      have h1 : Stacks.UnitStalk.one P' ŵ =
          (Stacks.UnitStalk.unitModule P').presheaf.germ ⊤ ŵ (TopologicalSpace.Opens.mem_top ŵ)
            (Stacks.SheafOfModules.unitSection P'.toRingedSpace ⊤) := rfl
      have hmap := Stacks.ModuleStalk.mapFun_germ τ_p.symm.hom ŵ ⊤
        (TopologicalSpace.Opens.mem_top ŵ) (Stacks.SheafOfModules.unitSection P'.toRingedSpace ⊤)
      have hge : (((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
            (TopologicalSpace.Opens.mem_top ŵ) σ') =
          Stacks.ModuleStalk.mapFun τ_p.symm.hom ŵ (Stacks.UnitStalk.one P' ŵ) := by
        rw [h1]
        exact hmap.symm
      unfold Stacks.Divisors.IsStalkBasis
      rw [hge]
      have h2 : (fun r : P'.presheaf.stalk ŵ =>
            r • Stacks.ModuleStalk.mapFun τ_p.symm.hom ŵ (Stacks.UnitStalk.one P' ŵ)) =
          Stacks.ModuleStalk.mapFun τ_p.symm.hom ŵ ∘
            (fun r : P'.presheaf.stalk ŵ => r • Stacks.UnitStalk.one P' ŵ) := by
        funext r
        exact (Stacks.ModuleStalk.mapFun_smul τ_p.symm.hom ŵ r _).symm
      rw [h2]
      exact (Stacks.ModuleStalk.equivOfIso τ_p.symm ŵ).bijective.comp
        (Stacks.UnitStalk.unitStalkLinearEquiv P' ŵ).bijective
    have hnotMem : (((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
          (TopologicalSpace.Opens.mem_top ŵ) σ') ∉
        IsLocalRing.maximalIdeal (P'.presheaf.stalk ŵ) •
          (⊤ : Submodule (P'.presheaf.stalk ŵ)
            (((Scheme.Modules.pullback p).obj L₀).presheaf.stalk ŵ)) :=
      not_mem_maximalIdeal_smul_of_bijective (R := P'.presheaf.stalk ŵ)
        (M := (((Scheme.Modules.pullback p).obj L₀).presheaf.stalk ŵ))
        (s := (((Scheme.Modules.pullback p).obj L₀).presheaf.germ ⊤ ŵ
          (TopologicalSpace.Opens.mem_top ŵ) σ')) hbasis
    exact hnotMem h4
  exact ⟨m, hU_s⟩


/-- A section of `L₀` that does not vanish on the fibre over `pR` trivializes `L` over the
image in `S` of an open neighbourhood of `pR`. -/
theorem exists_open_trivial_of_nonvanishing_section
    {X S : Scheme.{u}} (π : X ⟶ S) [PrestableFamily π]
    (L : InvertibleSheaf X)
    (U₀ : S.Opens) (hU₀ : IsAffineOpen U₀) (z : S) (hzU₀ : z ∈ U₀)
    (m :
      let A := Γ(S, U₀)
      let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
      let R₀ := Localization.AtPrime pR.asIdeal
      let S₀ := Spec (.of A)
      let φ₀ : S₀ ⟶ S := hU₀.isoSpec.inv ≫ U₀.ι
      let X₀ := pullback π φ₀
      let j₀ : X₀ ⟶ X := pullback.fst π φ₀
      Γ((Scheme.Modules.pullback j₀).obj L.obj, ⊤))
    (hm :
      let A := Γ(S, U₀)
      let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
      let R₀ := Localization.AtPrime pR.asIdeal
      let S₀ := Spec (.of A)
      let φ₀ : S₀ ⟶ S := hU₀.isoSpec.inv ≫ U₀.ι
      let X₀ := pullback π φ₀
      let j₀ : X₀ ⟶ X := pullback.fst π φ₀
      let i₀ : X₀ ⟶ S₀ := pullback.snd π φ₀
      let L₀ : X₀.Modules := (Scheme.Modules.pullback j₀).obj L.obj
      letI : ∀ x : X₀.toRingedSpace.carrier,
          IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X₀.toRingedSpace x) :=
        fun x => X₀.toLocallyRingedSpace.isLocalRing x
      letI : Stacks.SheafOfModules.IsInvertible X₀.toRingedSpace.presheaf
          (Stacks.structureSheafRing X₀.toRingedSpace).property L₀ :=
        stacks_isInvertible_pullback j₀ L
      ∀ w : X₀, i₀ w = pR →
        w ∈ Stacks.SheafOfModules.nonvanishingOpen
          (X := X₀.toRingedSpace) L₀ (Stacks.SheafOfModules.sectionsOfTop L₀ m)) :
    ∃ V' : S.Opens, z ∈ V' ∧
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π V'.ι)).obj L ≅
        InvertibleSheaf.trivial (pullback π V'.ι)) := by
  classical
  let A : Type u := Γ(S, U₀)
  let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
  let R₀ : Type u := Localization.AtPrime pR.asIdeal
  let S₀ : Scheme.{u} := Spec (.of A)
  let φ₀ : S₀ ⟶ S := hU₀.isoSpec.inv ≫ U₀.ι
  haveI : IsOpenImmersion φ₀ := inferInstance
  let X₀ : Scheme.{u} := pullback π φ₀
  let j₀ : X₀ ⟶ X := pullback.fst π φ₀
  let i₀ : X₀ ⟶ S₀ := pullback.snd π φ₀
  haveI : PrestableFamily i₀ := PrestableFamily.pullback_snd π φ₀
  haveI : IsProper i₀ := inferInstance
  haveI : QuasiCompact i₀ := inferInstance
  haveI : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace i₀
  haveI : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_quasiSeparated i₀
  let L₀ : X₀.Modules := (Scheme.Modules.pullback j₀).obj L.obj
  have hL₀inv : Stacks.SheafOfModules.IsInvertible X₀.sheaf.obj
      X₀.ringCatSheaf.property L₀ :=
    stacks_isInvertible_pullback j₀ L
  haveI : L₀.IsQuasicoherent := Stacks.Divisors.isQuasicoherent_of_isInvertible L₀
  haveI : ∀ x : X₀.toRingedSpace.carrier,
      IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X₀.toRingedSpace x) :=
    fun x => X₀.toLocallyRingedSpace.isLocalRing x
  haveI : Stacks.SheafOfModules.IsInvertible X₀.toRingedSpace.presheaf
      (Stacks.structureSheafRing X₀.toRingedSpace).property L₀ := hL₀inv
  have hU_s : ∀ w : X₀, i₀ w = pR →
      w ∈ Stacks.SheafOfModules.nonvanishingOpen (X := X₀.toRingedSpace) L₀
        (Stacks.SheafOfModules.sectionsOfTop L₀ m) := hm
  obtain ⟨V, hpR_V, hWV⟩ :=
    Stacks.PicardFibreTrivial.exists_preimage_le_of_fiber_subset i₀
      (Scheme.Hom.isClosedMap i₀)
      (Stacks.SheafOfModules.nonvanishingOpen (X := X₀.toRingedSpace) L₀
        (Stacks.SheafOfModules.sectionsOfTop L₀ m))
      pR hU_s
  -- ## Step E, stage 7: spread `m` to an open of `S` trivializing `L` there.
  -- The trivialization on the subscheme `Ws := i₀ ⁻¹ᵁ V` is transported through the
  -- identification of `pullback i₀ V.ι` with `Ws` and of the latter family with the
  -- family over the image `V'` of `V` in `S`.
  have hO : (i₀ ⁻¹ᵁ V.ι.opensRange) = i₀ ⁻¹ᵁ V :=
    congrArg (fun U => i₀ ⁻¹ᵁ U) (Scheme.Opens.opensRange_ι V)
  rw [← hO] at hWV
  let Ws : X₀.Opens := i₀ ⁻¹ᵁ V.ι.opensRange
  haveI : Stacks.SheafOfModules.IsInvertible X₀.presheaf
      (Stacks.structureSheafRing X₀.toRingedSpace).property L₀ := hL₀inv
  obtain ⟨eV⟩ :=
    Stacks.SheafOfModules.nonempty_restrictIsoUnit_of_le_nonvanishingOpen X₀ L₀
      (Stacks.SheafOfModules.sectionsOfTop L₀ m) Ws hWV
  let Cc3 := Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback
    (IsPullback.of_hasPullback i₀ V.ι).flip
  have hCi : Cc3.inv ≫ pullback.fst i₀ V.ι = Ws.ι :=
    Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback_inv_comp
      (IsPullback.of_hasPullback i₀ V.ι).flip
  have hCh : Cc3.hom ≫ Ws.ι = pullback.fst i₀ V.ι :=
    Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback_hom_ι
      (IsPullback.of_hasPullback i₀ V.ι).flip
  have eA : (Scheme.Modules.pullback Ws.ι).obj L₀ ≅
      SheafOfModules.unit Ws.toScheme.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback Ws.ι).app L₀).symm ≪≫ eV
  have eB : (Scheme.Modules.pullback (pullback.fst i₀ V.ι)).obj L₀ ≅
      SheafOfModules.unit (pullback i₀ V.ι).ringCatSheaf := by
    have eB1 : (Scheme.Modules.pullback (Cc3.hom ≫ Ws.ι)).obj L₀ ≅
        (Scheme.Modules.pullback Cc3.hom).obj
          ((Scheme.Modules.pullback Ws.ι).obj L₀) :=
      ((Scheme.Modules.pullbackComp Cc3.hom Ws.ι).app L₀).symm
    rw [hCh] at eB1
    have eB2 := (Scheme.Modules.pullback Cc3.hom).mapIso eA
    have eB3 := Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso Cc3.hom
    exact eB1 ≪≫ eB2 ≪≫ eB3
  have eL₀ : L₀ ≅ (Scheme.Modules.pullback j₀).obj L.obj := Iso.refl _
  have eD1 : (Scheme.Modules.pullback (pullback.fst i₀ V.ι ≫ j₀)).obj L.obj ≅
      (Scheme.Modules.pullback (pullback.fst i₀ V.ι)).obj
        ((Scheme.Modules.pullback j₀).obj L.obj) :=
    ((Scheme.Modules.pullbackComp (pullback.fst i₀ V.ι) j₀).app L.obj).symm
  have eD : (Scheme.Modules.pullback (pullback.fst i₀ V.ι ≫ j₀)).obj L.obj ≅
      SheafOfModules.unit (pullback i₀ V.ι).ringCatSheaf :=
    eD1 ≪≫ (Scheme.Modules.pullback (pullback.fst i₀ V.ι)).mapIso eL₀ ≪≫ eB
  have hφpR : φ₀ pR = z := by
    have key := Scheme.Hom.comp_apply hU₀.isoSpec.hom hU₀.isoSpec.inv ⟨z, hzU₀⟩
    have h3 : hU₀.isoSpec.hom ⟨z, hzU₀⟩ = pR := rfl
    rw [Iso.hom_inv_id, h3] at key
    show U₀.ι (hU₀.isoSpec.inv pR) = z
    rw [← key]
    rfl
  have hzV : z ∈ (φ₀ ''ᵁ V : Set S) := ⟨pR, hpR_V, hφpR⟩
  have hTrivD : Stacks.SheafOfModules.IsTrivial (pullback i₀ V.ι).presheaf
      (Stacks.AlgebraicGeometry.Scheme.ringCatIsSheaf (pullback i₀ V.ι))
      ((Scheme.Modules.pullback (pullback.fst i₀ V.ι ≫ j₀)).obj L.obj) :=
    ⟨eD⟩
  have hV' : Stacks.SheafOfModules.IsTrivial
      (pullback π (φ₀ ''ᵁ V).ι).presheaf
      (Stacks.AlgebraicGeometry.Scheme.ringCatIsSheaf (pullback π (φ₀ ''ᵁ V).ι))
      ((Scheme.Modules.pullback (pullback.fst π (φ₀ ''ᵁ V).ι)).obj L.obj) :=
    Stacks.CubeOpenAtUnit.isTrivial_pullback_fst_image π φ₀ L.obj V hTrivD
  obtain ⟨eMod⟩ := hV'
  refine ⟨φ₀ ''ᵁ V, hzV, ?_⟩
  refine ⟨CategoryTheory.ObjectProperty.isoMk _ ?_⟩
  refine eqToIso (InvertibleSheaf.pullback_obj_obj
      (pullback.fst π (φ₀ ''ᵁ V).ι) L) ≪≫ ?_ ≪≫
    (TauCeti.SheafOfModules.freePUnitIsoUnit
      (pullback π (φ₀ ''ᵁ V).ι).ringCatSheaf).symm ≪≫
    eqToIso (InvertibleSheaf.trivial_obj (pullback π (φ₀ ''ᵁ V).ι)).symm
  exact eMod


/-- The local affine model at `z` trivializes `L` over an open neighbourhood of `z` whenever
`L` is trivial on the local base `Spec (O_{S,z})`. -/
theorem exists_open_trivial_of_local_trivial {X S : Scheme.{u}} (π : X ⟶ S)
    [PrestableFamily π] [IsLocallyNoetherian S] (L : InvertibleSheaf X)
    (U₀ : S.Opens) (hU₀ : IsAffineOpen U₀) (z : S) (hzU₀ : z ∈ U₀)
    (htriv :
      let A := Γ(S, U₀)
      let pR : PrimeSpectrum A := hU₀.primeIdealOf ⟨z, hzU₀⟩
      let R₀ := Localization.AtPrime pR.asIdeal
      let q : Spec (.of R₀) ⟶ S :=
        Spec.map (CommRingCat.ofHom (algebraMap A R₀)) ≫ hU₀.isoSpec.inv ≫ U₀.ι
      Nonempty ((Scheme.Modules.pullback (pullback.fst π q)).obj L.obj ≅
        SheafOfModules.unit (pullback π q).ringCatSheaf)) :
    ∃ V' : S.Opens, z ∈ V' ∧
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π V'.ι)).obj L ≅
        InvertibleSheaf.trivial (pullback π V'.ι)) := by
  obtain ⟨e_glob⟩ := htriv
  obtain ⟨m, hm⟩ := exists_section_nonvanishing π L U₀ hU₀ z hzU₀ e_glob
  exact exists_open_trivial_of_nonvanishing_section π L U₀ hU₀ z hzU₀ m hm


/-- If `L` is trivial on one geometric fibre over `z`, it is trivial over an open
neighbourhood of `z`. -/
theorem exists_open_trivial_of_geometric_fiber_trivial {S X : Scheme.{u}} (π : X ⟶ S)
    [PrestableFamily π] (hgenus : Stack.GenusZero π) [IsLocallyNoetherian S]
    (L : InvertibleSheaf X) (z : S)
    (htriv : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (t : Spec (.of K) ⟶ S),
      t default = z ∧
        Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj L ≅
          InvertibleSheaf.trivial (pullback π t))) :
    ∃ V' : S.Opens, z ∈ V' ∧
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π V'.ι)).obj L ≅
        InvertibleSheaf.trivial (pullback π V'.ι)) := by
  classical
  obtain ⟨e_z⟩ := fibre_trivial_of_geometric_fiber π L z htriv
  obtain ⟨Wu, ⟨U₀s, hU₀s, rfl⟩, hzU₀, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let U₀ : S.Opens := U₀s
  have hU₀ : IsAffineOpen U₀ := hU₀s
  obtain ⟨e_glob⟩ := local_trivialization_from_fiber_trivial π hgenus L U₀ hU₀ z hzU₀ e_z
  exact exists_open_trivial_of_local_trivial π L U₀ hU₀ z hzU₀ ⟨e_glob⟩


end HodgeAtoms.HilbertGraph
