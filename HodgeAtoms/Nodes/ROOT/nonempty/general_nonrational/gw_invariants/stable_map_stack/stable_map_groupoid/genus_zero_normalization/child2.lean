module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.stalk_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.base_ring_to_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.branch_difference_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
public import TauCeti.Topology.PureDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization_public.fromGenericPointScheme_quasiCompact
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch_public.concept_normalization_branch
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

noncomputable section

universe u

/-- For an arbitrary individual nonempty connected proper reduced pure one-dimensional nodal
curve `D` over an algebraically closed field `K`, form its actual normalization along
`D.fromGenericPointScheme`, from the residue-field points at the generic points of its irreducible
components. The ordinary-node locus is finite. For every simultaneous ordering of the two actual
normalization branches at each ordinary node, the canonical residue-field maps at the branches are
bijective, and the canonical unit map from `O_D` to the pushforward of the normalized structure
sheaf, followed by the canonical branch-difference map to the finite product of the residue-field
skyscraper sheaves at the nodes, is short exact as a sequence of `O_D`-modules. The terminal map
subtracts the two residue values in the selected order. The empty node locus is included, with its
finite product interpretation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2"]
theorem individual_curve_normalization_exact_sequence
    (K : Type u) [Field K] [IsAlgClosed K]
    (D : Scheme.{u}) [D.Over (Spec (CommRingCat.of K))]
    [IsProper (D ↘ Spec (CommRingCat.of K))]
    [ConnectedSpace D] [Nonempty D] [IsReduced D]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hnodal : ∀ q : D, IsClosed ({q} : Set D) →
      Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk q))
          (D.presheaf.stalk q) ≃ₐ[K] PowerSeries K) ∨
        q ∈ Set.range (fun p : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D (D ↘ Spec (CommRingCat.of K)) => (p.1 : D))) :
    let rho : D ⟶ Spec (CommRingCat.of K) := D ↘ Spec (CommRingCat.of K)
    letI : IsLocallyNoetherian (Spec (CommRingCat.of K)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
    letI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
    letI : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
    letI : IsNoetherian D := {}
    letI : QuasiCompact D.fromGenericPointScheme := fromGenericPointScheme_quasiCompact D
    letI : QuasiSeparated D.fromGenericPointScheme := fromGenericPointScheme_quasiSeparated D
    let nu := D.fromGenericPointScheme.fromNormalization
    let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho
    ∃ _ : Finite Q,
      letI : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
      letI : HasBiproduct (fun q : Q => D.skyscraperResidueField q.1) :=
        HasBiproduct.of_hasProduct _
      ∀ e : ∀ q : Q, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» D.fromGenericPointScheme q.1,
        ∃ hbij : ∀ (q : Q) (j : Fin 2), Function.Bijective
            (((D.residueFieldCongr (e q j).property).inv ≫ nu.residueFieldMap (e q j).val).hom),
          let O : D.Modules := SheafOfModules.unit D.ringCatSheaf
          let u : O ⟶ (Scheme.Modules.pushforward nu).obj (SheafOfModules.unit _) :=
            SheafOfModules.unitToPushforwardObjUnit nu.toRingCatSheafHom
          ∃ w : u ≫ branchDifference nu (fun q : Q => q.1) (fun q j => (e q j).val)
              (fun q j => (e q j).property) hbij = 0,
            (ShortComplex.mk u _ w).ShortExact := by
  intro rho nu Q
  have hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1 := by
    intro Z hZ
    change topologicalKrullDim Z = 1
    exact (TauCeti.isPureDimensional_iff.mp hD) Z hZ
  -- The explicit stalk algebra of the geometric inputs is the canonical one.
  have hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [_hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra K (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (rho x)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (rho x).asIdeal)))) →
      (Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries K)) ∨
        Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) K ⧸
            Ideal.span
              ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                Set (MvPowerSeries (Fin 2) K))))) := by
    intro x hx _ A hA
    rcases hnodal x hx with h | ⟨p, hp⟩
    · have hA' : A = Scheme.stalkBaseAlgebra K D x := hA.trans
        (congrArg RingHom.toAlgebra (stalkMap_comp_stalkIso_inv_comp_algebraMap K D x))
      subst hA'
      exact Or.inl h
    · subst hp
      subst hA
      exact Or.inr p.2.2
  let g := Sigma.desc (fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint)
  let : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K D rho
  let : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K D rho
  have hrange : Finite (Set.range (fun q : Q => (q.1 : D))) :=
    (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
      K D rho hDim hCompleted).1
  have hfinite : Finite Q := Finite.of_injective_finite_range
    (f := fun q : Q => (q.1 : D)) (fun _ _ h => Subtype.ext h)
  have : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
  have : HasBiproduct (fun q : Q => D.skyscraperResidueField q.1) := HasBiproduct.of_hasProduct _
  refine ⟨hfinite, fun e => ?_⟩
  -- Move the ordered branches to the normalization indexed by the irreducible components.
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
  have : IsNoetherian D := {}
  let : QuasiCompact D.fromGenericPointScheme := fromGenericPointScheme_quasiCompact D
  let : QuasiSeparated D.fromGenericPointScheme := fromGenericPointScheme_quasiSeparated D
  obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso D
  let e' : ∀ q : Q, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1 := fun q =>
    (e q).trans ((Scheme.homeoOfIso φ).toEquiv.subtypeEquiv fun x => by
      change nu x = q.1 ↔ g.fromNormalization (φ.hom x) = q.1
      rw [show nu = φ.hom ≫ g.fromNormalization from hφ.symm]
      rfl)
  have happ := stalk_exactness K D rho hDim hCompleted e'
  refine branchDifference_shortExact_of_iso g.fromNormalization nu φ hφ (fun q : Q => q.1)
    (fun q j => (e q j).val) (fun q j => (e' q j).property) (fun q j => (e q j).property)
    ⟨fun q j => ?_, ?_⟩
  · have hbranches := two_branches_and_residue_maps K D rho q
    exact (Function.Bijective.of_comp_iff _ hbranches.1).mp (hbranches.2.2 (e' q j)).2.1
  intro O u
  have hw := happ.2.2.1
  -- Stalks of the underlying maps of abelian sheaves.
  have hstalk := happ.2.2.2.2.1
  refine ⟨hw, ?_⟩
  let Smod : ShortComplex (SheafOfModules D.ringCatSheaf) := ShortComplex.mk u _ hw
  let Fab := SheafOfModules.toSheaf D.ringCatSheaf
  have hAbExact : (Smod.map Fab).Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.ab_exact_iff_range_eq_ker]
    exact (hstalk x).2.1.symm
  have hAbMono : Mono (Smod.map Fab).f := by
    rw [TopCat.Presheaf.mono_iff_stalk_mono]
    intro x
    rw [AddCommGrpCat.mono_iff_injective]
    exact (hstalk x).1
  have hAbEpi : Epi (Smod.map Fab).g := by
    rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro x
    exact (hstalk x).2.2
  exact ShortComplex.ShortExact.mk' ((Smod.exact_map_iff_of_faithful Fab).1 hAbExact)
    (Fab.mono_of_mono_map hAbMono) (Fab.epi_of_epi_map hAbEpi)

end

end HodgeAtoms
