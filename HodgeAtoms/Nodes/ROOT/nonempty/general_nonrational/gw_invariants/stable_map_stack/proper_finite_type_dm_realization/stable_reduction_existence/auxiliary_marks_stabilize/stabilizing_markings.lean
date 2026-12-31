module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.etale_sections_through_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.etale_neighborhood_dvr_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_fiber_three_markings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_of_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.append_markings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_on_cover

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A discrete valuation ring has a geometric point over its closed point. -/
private theorem exists_geometric_closedPoint (R : Type u) [CommRing R] [IsLocalRing R] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (s : Spec (.of Ω) ⟶ Spec (.of R)),
      s (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint R := by
  let φ : R →+* AlgebraicClosure (IsLocalRing.ResidueField R) :=
    (algebraMap (IsLocalRing.ResidueField R) _).comp (IsLocalRing.residue R)
  have : IsLocalHom φ := RingHom.isLocalHom_comp _ _
  exact ⟨AlgebraicClosure (IsLocalRing.ResidueField R), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom φ), IsLocalRing.comap_closedPoint φ⟩

/-- Three markings in open subsets of every component of the fibre at a geometric point make
the fibre stable. -/
private theorem isStableFiber_of_markings_mem {V S : Scheme.{u}} {q : V ⟶ S} {N : ℕ}
    (W : PrestableMap q N) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {Z : Scheme.{u}} (h : (W.curve.pullback s).total ≅ Z)
    (H : ∀ E ∈ irreducibleComponents Z, ∃ (t : Fin 3 ↪ Fin N) (p : Fin 3 → (Spec (.of Ω) ⟶ Z)),
      ∀ k, (W.curve.pullback s).marking (t k) ≫ h.hom = p k ∧
        p k (IsLocalRing.closedPoint Ω) ∈ E) : (W.pullback s).IsStableFiber := by
  refine isStableFiber_of_three_markings (W.pullback s) fun E hE => ?_
  obtain ⟨t, p, hp⟩ := H _
    (Stacks.Homeomorph.image_mem_irreducibleComponents (h.hom.homeomorph) hE)
  refine ⟨t, fun k => ?_⟩
  obtain ⟨x, hx, hxk⟩ := (hp k).2
  have h1 : h.hom ((W.curve.pullback s).marking (t k) (IsLocalRing.closedPoint Ω)) =
      p k (IsLocalRing.closedPoint Ω) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans congr($((hp k).1) (IsLocalRing.closedPoint Ω))
  have h2 : x = (W.curve.pullback s).marking (t k) (IsLocalRing.closedPoint Ω) :=
    (h.hom.homeomorph).injective (hxk.trans h1.symm)
  exact Set.mem_of_eq_of_mem h2.symm hx

/-- **Auxiliary markings stabilize a prestable map over a trait.** Let `R` be a discrete valuation
ring with fraction field `K` and `F` a prestable map over `Spec R` to a target locally of finite
type whose base change to `K` is stable. After a finite separable extension of `K` with a chosen
place above `R`, the base change of `F` becomes stable by adding finitely many markings. -/
theorem exists_stabilizing_markings (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {V : Scheme.{u}}
    {q : V ⟶ Spec (.of R)} [LocallyOfFiniteType q] {n : ℕ} (F : PrestableMap q n)
    (hF : (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).IsStableMap) :
    ∃ (E : TauCeti.FiniteDVRExtension R K) (r : ℕ)
      (W : PrestableMap (pullback.snd q
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)))) (n + r)),
      W.reindex (Fin.castAddEmb r) =
        F.pullback (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) ∧
        W.IsStableMap := by
  obtain ⟨Ω, _, _, s, hs⟩ := exists_geometric_closedPoint R
  let f := F.curve.toBase
  -- the markings of the geometric fibre
  let T : Set ↥(pullback f s) :=
    Set.range fun j => (F.curve.pullback s).marking j (IsLocalRing.closedPoint Ω)
  have hTf : T.Finite := Set.finite_range _
  have hTc : IsClosed T := by
    change IsClosed
      (Set.range fun j => (F.curve.pullback s).marking j (IsLocalRing.closedPoint Ω))
    rw [← Set.iUnion_singleton_eq_range]
    refine isClosed_iUnion_of_finite fun j => ?_
    have h1 : Set.range ((F.curve.pullback s).marking j) =
        {(F.curve.pullback s).marking j (IsLocalRing.closedPoint Ω)} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, by
        rintro _ ⟨y, rfl⟩
        exact congrArg _ (Subsingleton.elim _ _)⟩
    exact h1 ▸ ((F.curve.pullback s).marking j).isClosedEmbedding.isClosed_range
  have hpre : PrestableFamily (pullback.snd f s) := (F.curve.pullback s).prestableFamily
  have hnoeth : AlgebraicGeometry.IsNoetherian (pullback f s) := by
    have : IsLocallyNoetherian (pullback f s) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
    have : CompactSpace ↥(pullback f s) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd f s)
    exact {}
  have hfin : Finite (irreducibleComponents ↥(pullback f s)) :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  choose U hUo hUi hUs hUE hUT using fun E : irreducibleComponents ↥(pullback f s) =>
    exists_infinite_open_subset_irreducibleComponent (pullback.snd f s) E.2 hTc hTf
  have hUs' : ∀ E, ∀ x ∈ U E, pullback.fst f s x ∈ f.smoothLocus := fun E x hx => by
    have h1 := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback f s) (Or.inl inferInstance)
    have h2 := hUs E hx
    rw [h1] at h2
    exact h2
  obtain ⟨r, ⟨φ⟩⟩ := Finite.exists_equiv_fin (irreducibleComponents ↥(pullback f s) × Fin 3)
  obtain ⟨W₀, e, he, w, σ, p, hw, hσ, hp1, hp2, hpU, hpi⟩ :=
    exists_etale_sections_mem_opens_geometricFiber f s r (fun i => U (φ.symm i).1)
      (fun i => hUo _) (fun i => hUi _) (fun i => hUs' _)
  obtain ⟨E, t, s', ht, hst, hsc⟩ := exists_finiteDVRExtension_of_etale_neighborhood R K e w
    (((Scheme.Hom.comp_apply _ _ _).symm.trans congr($hw (IsLocalRing.closedPoint Ω))).trans hs)
  have hsg : s' ≫ Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) = s := by
    rw [← ht, ← Category.assoc, hst, hw]
  subst hsg
  have hμs : ∀ i, (t ≫ σ i) (IsLocalRing.closedPoint E.localRing) =
      pullback.fst f _ (p i (IsLocalRing.closedPoint Ω)) := fun i => by
    have h1 : p i ≫ pullback.fst f _ = s' ≫ t ≫ σ i := by
      rw [hp1, ← hst, Category.assoc]
    refine (congrArg (t ≫ σ i) hsc).symm.trans ?_
    refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
    exact congr($h1.symm (IsLocalRing.closedPoint Ω)).trans (Scheme.Hom.comp_apply _ _ _)
  obtain ⟨W, h, hWr, hWp⟩ := exists_append_markings F
    (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) s' hsc (fun i => t ≫ σ i)
    (fun i => by rw [Category.assoc, hσ, ht])
    (fun i => Set.mem_of_eq_of_mem (s := (f.smoothLocus : Set F.curve.total)) (hμs i)
      (hUs' _ _ (hpU i)))
    p (fun i => by rw [hp1, ← hst, Category.assoc]) hp2 hpi
    (fun i j hij => Set.disjoint_left.1 (hUT _) (hpU i) ⟨j, hij.symm⟩)
  refine ⟨E, r, W, hWr, isStableMap_of_forall_exists_pullback W fun x => ?_⟩
  by_cases hx : x.asIdeal = ⊥
  · -- the generic point
    refine ⟨_, Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)),
      ⟨(⊥ : PrimeSpectrum E.extensionField), ?_⟩, ?_⟩
    · refine PrimeSpectrum.ext (Eq.trans ?_ hx.symm)
      exact Ideal.comap_bot_of_injective _
        (IsFractionRing.injective E.localRing E.extensionField)
    · refine isStableMap_of_reindex _ (Fin.castAddEmb r) ?_
      have h1 : ((F.pullback (Spec.map (CommRingCat.ofHom
          (algebraMap R E.localRing)))).pullback (Spec.map (CommRingCat.ofHom
            (algebraMap E.localRing E.extensionField)))).IsStableMap := by
        rw [← isStableMap_pullback_comp_iff]
        have h2 : Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) =
            Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
          rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq,
            ← IsScalarTower.algebraMap_eq]
        rw [h2, isStableMap_pullback_comp_iff]
        exact hF.pullback _
      rw [← hWr] at h1
      exact h1
  · -- the closed point
    have hx' : x = IsLocalRing.closedPoint E.localRing :=
      PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (x.isPrime.isMaximal hx))
    refine ⟨_, s', ⟨IsLocalRing.closedPoint Ω, hsc.trans hx'.symm⟩,
      isStableMap_of_isStableFiber _ ?_⟩
    refine isStableFiber_of_markings_mem W s' h fun C hC => ?_
    refine ⟨⟨fun k => Fin.natAdd n (φ (⟨C, hC⟩, k)), fun k l hkl => ?_⟩,
      fun k => p (φ (⟨C, hC⟩, k)), fun k => ⟨hWp _, ?_⟩⟩
    · exact congrArg Prod.snd (φ.injective (Fin.natAdd_injective _ _ hkl))
    · have h1 := hUE _ (hpU (φ (⟨C, hC⟩, k)))
      rw [φ.symm_apply_apply] at h1
      exact h1

end HodgeAtoms.Stack
