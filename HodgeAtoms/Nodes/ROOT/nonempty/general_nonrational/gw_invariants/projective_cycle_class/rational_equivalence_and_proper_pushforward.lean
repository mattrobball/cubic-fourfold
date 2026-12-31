module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.smooth_principal_divisor_section_diff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.Topology.Sets.Opens

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For every complex projective variety, the resolved rational cycle class descends to its
rational Chow group. These maps are natural for proper pushforward: on a rational multiple of an
integral Chow class, the class map after Chow pushforward agrees with singular-homology
pushforward. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward"]
theorem rationalEquivalenceAndProperPushforward :
    ∃ cl : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
        [IsLocallyNoetherian X.left] [IsProjective X.hom]
        [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
        (k : ℕ),
        TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ)) →ₗ[ℚ]
          AlgebraicTopology.Singular.Homology ℚ
            (TopCat.of (ComplexPoint X)) (2 * k),
      ∀ (X X' : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
        [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X.left]
        [IsLocallyNoetherian X'.left] [IsProjective X.hom] [IsProjective X'.hom]
        [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
        [LocallyOfFiniteType (X'.left ↘ Spec (CommRingCat.of ℂ))]
        (k : ℕ) (p : X ⟶ X') [IsProper p.left]
        (q : ℚ) (a : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ)),
        cl X' k (q ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ p.left a) =
          q • AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
            (AlgebraicGeometry.complexAnalytification.map p)
            (cl X k (1 ⊗ₜ[ℤ] a)) ∧
      ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
        [IsLocallyNoetherian X.left] [IsProjective X.hom]
        [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
        (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left] [DecidableEq V.left]
        [IsLocallyNoetherian V.left] (k : ℕ)
        (i : V ⟶ X) [IsClosedImmersion i.left]
        (hDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
        (α : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension V.left (k : ℤ))
        (hα : (α : AlgebraicCycle V.left ℤ) =
          Function.locallyFinsuppWithin.single (genericPoint V.left) 1)
        (Y : Over (Spec (CommRingCat.of ℂ))) (r : Y ⟶ V)
        [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left]
        [SmoothOfRelativeDimension k Y.hom] [IsProjective Y.hom]
        [IsProjective r.left]
        (hBir : Scheme.BirationalOver r.left (𝟙 V.left)),
        cl X k (1 ⊗ₜ[ℤ]
          TauCeti.AlgebraicGeometry.Chow.cycleClass
            (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward i.left α)) =
          resolvedCycleCandidate X k 1 (fun _ => V) (fun _ => i)
            (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => hDim)
            (fun _ => Y) (fun _ => r)
            (fun _ => inferInstance) (fun _ => hBir)
            (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
            (fun _ => (1 : ℚ)) := by
  classical
  -- Step 1: Existence of a smooth connected projective birational resolution for any integral
  -- projective variety over `ℂ` of dimension `k`.
  have hRes : ∀ (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
      (k : ℕ) (_hDim : topologicalKrullDim V.left = (k : WithBot ℕ∞)),
      ∃ (Y : Over (Spec (CommRingCat.of ℂ))) (r : Y ⟶ V),
        AlgebraicGeometry.IsIntegral Y.left ∧ ConnectedSpace Y.left ∧ SmoothOfRelativeDimension k Y.hom ∧
        IsProjective Y.hom ∧ IsProjective r.left ∧
        Scheme.BirationalOver r.left (𝟙 V.left) ∧
        topologicalKrullDim Y.left = (k : WithBot ℕ∞) := by
    intro V _ _ k hDim
    have : FiniteType V.hom := inferInstance
    have : IsSeparated V.hom := inferInstance
    let Valg : AlgebraicGeometry.AlgScheme ℂ :=
      AlgebraicGeometry.AlgScheme.ofHom V.hom inferInstance inferInstance
    have : AlgebraicGeometry.IsIntegral Valg.left := ‹AlgebraicGeometry.IsIntegral V.left›
    have : IsProjective Valg.hom := ‹IsProjective V.hom›
    obtain ⟨S, hS⟩ := AlgebraicGeometry.exists_strong_resolution (k := ℂ) Valg
    rcases hironakaResolutionResidualBridge k Valg hDim S hS with
      ⟨hYInt, hYConn, hYProj, hYDim, hBir, hRProj, hYSmooth, _, _⟩
    exact ⟨Over.mk (S.composite ≫ V.hom), Over.homMk S.composite rfl,
      hYInt, hYConn, hYSmooth, hYProj, hRProj, hBir, hYDim⟩
  -- Step 2: Reduced closed subscheme associated to a point `x : X` of dimension `k`.
  have hSubvar : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ) (x : X.left)
      (_hx : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.left (k : ℤ)),
      ∃ (V : Over (Spec (CommRingCat.of ℂ))) (i : V ⟶ X)
        (_ : AlgebraicGeometry.IsIntegral V.left) (_ : IsClosedImmersion i.left),
        i.left (genericPoint V.left) = x ∧
        Set.range i.left = closure ({x} : Set X.left) ∧
        topologicalKrullDim V.left = (k : WithBot ℕ∞) := by
    intro X _ _ _ _ k x hx
    let f : Spec (X.left.residueField x) ⟶ X.left := X.left.fromSpecResidueField x
    have : AlgebraicGeometry.IsIntegral (Spec (X.left.residueField x)) := inferInstance
    have : QuasiCompact f := inferInstance
    let V : Over (Spec (CommRingCat.of ℂ)) := Over.mk (f.imageι ≫ X.hom)
    let i : V ⟶ X := Over.homMk f.imageι rfl
    have : AlgebraicGeometry.IsIntegral V.left := AlgebraicGeometry.Scheme.Hom.isIntegral_image f
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion f.imageι)
    have hrange : Set.range i.left = closure ({x} : Set X.left) := by
      change Set.range f.imageι = closure ({x} : Set X.left)
      rw [AlgebraicGeometry.Scheme.Hom.range_imageι, Scheme.range_fromSpecResidueField]
    have hgen : i.left (genericPoint V.left) = x := by
      have hdom : IsDominant f.toImage := inferInstance
      have hto : f.toImage (genericPoint (Spec (X.left.residueField x))) = genericPoint V.left :=
        f.toImage.genericPoint_eq_of_isDominant
      rw [← hto]
      change (f.toImage ≫ f.imageι) (genericPoint (Spec (X.left.residueField x))) = x
      rw [f.toImage_imageι]
      have hmem : f (genericPoint (Spec (X.left.residueField x))) ∈ Set.range f := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecResidueField] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have hdim : topologicalKrullDim V.left = (k : WithBot ℕ∞) := by
      let : V.left.Over (Spec (CommRingCat.of ℂ)) := ⟨i.left ≫ X.left ↘ Spec (CommRingCat.of ℂ)⟩
      have : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (i.left ≫ X.left ↘ Spec (CommRingCat.of ℂ)))
      have : IsLocallyNoetherian V.left :=
        LocallyOfFiniteType.isLocallyNoetherian (V.left ↘ Spec (CommRingCat.of ℂ))
      obtain ⟨n, hnx, hnk⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hx
      have hn : n = k := Int.ofNat.inj hnk
      subst hn
      have h0 : Order.coheight (genericPoint V.left) = 0 :=
        Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
      have hht : Order.height (genericPoint V.left) = n := by
        rw [← Scheme.Hom.height_apply_eq_height i.left (genericPoint V.left), hgen, hnx]
      have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
        (genericPoint V.left)
      rw [h0, hht] at hsum
      simpa using hsum.symm
    exact ⟨V, i, inferInstance, inferInstance, hgen, hrange, hdim⟩
  -- Step 3: Fundamental-class pushforward for a resolved integral closed subvariety.
  let ratFundClass : ∀ (k : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
      [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension k Y.hom] [IsProjective Y.hom],
      AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Y)) (2 * k) :=
    fun k Y _ _ _ =>
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y)) (2 * k)
        (Classical.choose (ExistsUnique.exists
          (HodgeAtoms.analytic_manifold_orientation_fundamental_class k Y).2.2.2))
  -- Step 4: Point cycle class for `x ∈ pointsOfDimension X k`.
  let pointClass : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ) (x : X.left),
      AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) :=
    fun X _ _ _ _ k x =>
      if hx : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.left (k : ℤ) then
        let V := Classical.choose (hSubvar X k x hx)
        let hV := Classical.choose_spec (hSubvar X k x hx)
        let i : V ⟶ X := Classical.choose hV
        let hV1 := Classical.choose_spec hV
        letI : AlgebraicGeometry.IsIntegral V.left := Classical.choose hV1
        let hV2 := Classical.choose_spec hV1
        letI : IsClosedImmersion i.left := Classical.choose hV2
        let hi := Classical.choose_spec hV2
        letI : IsProjective V.hom := by
          rw [← Over.w i]
          exact closedSubscheme_isProjective ℂ X.hom i.left
        let hResV := hRes V k hi.2.2
        let Y := Classical.choose hResV
        let hY := Classical.choose_spec hResV
        let r : Y ⟶ V := Classical.choose hY
        let hr := Classical.choose_spec hY
        letI : AlgebraicGeometry.IsIntegral Y.left := hr.1
        letI : SmoothOfRelativeDimension k Y.hom := hr.2.2.1
        letI : IsProjective Y.hom := hr.2.2.2.1
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (AlgebraicGeometry.complexAnalytification.map (r ≫ i))
          (ratFundClass k Y)
      else 0
  -- Step 5: Cycle-level additive map `clCycle`.
  have hCompact : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [IsProjective X.hom],
      CompactSpace X.left := by
    intro X _
    have : QuasiCompact X.hom := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace X.hom
  let clCycle : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ),
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left (k : ℤ) →+
        AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) :=
    fun X _ _ _ _ k =>
      { toFun := fun α => ∑ᶠ x : X.left, ((α : AlgebraicCycle X.left ℤ) x : ℚ) • pointClass X k x
        map_zero' := by simp
        map_add' := fun α β => by
          have : CompactSpace X.left := hCompact X
          have hfin : ∀ γ : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left (k : ℤ),
              Function.HasFiniteSupport (fun x : X.left =>
                ((γ : AlgebraicCycle X.left ℤ) x : ℚ) • pointClass X k x) := by
            intro γ
            have hsupp : ((γ : AlgebraicCycle X.left ℤ).support).Finite := by
              simpa using (γ : AlgebraicCycle X.left ℤ).locallyFiniteSupport.finite_inter_support_of_isCompact
                isCompact_univ
            exact hsupp.subset fun x hx => by
              intro h0
              exact hx (by simp [h0])
          simp only [AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
            Int.cast_add, add_smul]
          exact finsum_add_distrib (hfin α) (hfin β) }
  -- Helper: two reduced closed immersions into `X` with the same range have equal kernel ideals.
  have hKerEqOfRangeEq : ∀ {X V₁ V₂ : Scheme.{0}} [AlgebraicGeometry.IsReduced V₁] [AlgebraicGeometry.IsReduced V₂]
      (i₁ : V₁ ⟶ X) (i₂ : V₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂],
      Set.range i₁ = Set.range i₂ → i₁.ker = i₂.ker := by
    intro X V₁ V₂ _ _ i₁ i₂ _ _ hrange
    let Z : TopologicalSpace.Closeds X := ⟨Set.range i₁, i₁.isClosedEmbedding.isClosed_range⟩
    have h1 : i₁.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
      apply le_antisymm
      · exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (by
          show Set.range i₁ ⊆ (i₁.ker.support : Set X)
          rw [Scheme.Hom.support_ker, i₁.isClosedEmbedding.isClosed_range.closure_eq])
      · exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i₁ le_rfl
    have h2 : i₂.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
      apply le_antisymm
      · exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (by
          show Set.range i₁ ⊆ (i₂.ker.support : Set X)
          rw [hrange, Scheme.Hom.support_ker, i₂.isClosedEmbedding.isClosed_range.closure_eq])
      · exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i₂ (by
          show Set.range i₂ ⊆ Set.range i₁; rw [hrange])
    exact h1.trans h2.symm
  -- Helper: `IsProjective` is preserved by post-composition with an isomorphism.
  have hProjCompIso : ∀ {Y V V₀ : Scheme.{0}} (r : Y ⟶ V) [IsProjective r]
      (e : V ⟶ V₀) [IsIso e], IsProjective (r ≫ e) := by
    intro Y V V₀ r hr e he
    obtain ⟨P⟩ := hr.nonempty_presentation
    let : IsClosedImmersion P.immersion := P.isClosedImmersion
    let n := Fin (P.ambientDimension + 1)
    let : GradedAlgebra (MvPolynomial.homogeneousSubmodule n (ULift.{0, 0} ℤ)) :=
      MvPolynomial.gradedAlgebra
    let fV := Limits.terminal.from V
    let fV₀ := Limits.terminal.from V₀
    let gP := Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule n (ULift.{0, 0} ℤ)))
    let ψHom : Limits.pullback fV gP ⟶ Limits.pullback fV₀ gP :=
      Limits.pullback.lift (Limits.pullback.fst fV gP ≫ e) (Limits.pullback.snd fV gP)
        (Limits.terminal.hom_ext _ _)
    let ψInv : Limits.pullback fV₀ gP ⟶ Limits.pullback fV gP :=
      Limits.pullback.lift (Limits.pullback.fst fV₀ gP ≫ inv e) (Limits.pullback.snd fV₀ gP)
        (Limits.terminal.hom_ext _ _)
    have hψHI : ψHom ≫ ψInv = 𝟙 _ := by
      apply Limits.pullback.hom_ext <;> simp [ψHom, ψInv]
    have hψIH : ψInv ≫ ψHom = 𝟙 _ := by
      apply Limits.pullback.hom_ext <;> simp [ψHom, ψInv]
    have : IsIso ψHom := ⟨⟨ψInv, hψHI, hψIH⟩⟩
    let ψ : _root_.ProjectiveSpace n V ⟶ _root_.ProjectiveSpace n V₀ := ψHom
    have : IsIso ψ := ‹IsIso ψHom›
    have hψ : ψ ≫ ProjectiveSpace.toBase n V₀ = ProjectiveSpace.toBase n V ≫ e :=
      Limits.pullback.lift_fst _ _ _
    exact ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := P.immersion ≫ ψ
      isClosedImmersion := inferInstance
      immersion_toBase := by
        rw [Category.assoc, hψ, ← Category.assoc, P.immersion_toBase] }⟩⟩
  -- Helper: functoriality of `AlgebraicTopology.Singular.homologyMap`.
  have hHomComp : ∀ {A B C : TopCat.{0}} (k : ℕ) (f : A ⟶ B) (g : B ⟶ C)
      (a : AlgebraicTopology.Singular.Homology ℚ A (2 * k)),
      AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (f ≫ g) a =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k) g
          (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) f a) := by
    intro A B C k f g a
    change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * k)).obj
      (ModuleCat.of ℚ ℚ)).map (f ≫ g)).hom a = _
    rw [Functor.map_comp]
    rfl
  -- Step 6: Agreement of `pointClass` with any integral closed subvariety & resolution.
  have hPointClass_eq : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
      (k : ℕ) (i : V ⟶ X) [IsClosedImmersion i.left]
      (hDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
      (Y : Over (Spec (CommRingCat.of ℂ))) (r : Y ⟶ V)
      [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension k Y.hom] [IsProjective Y.hom]
      [IsProjective r.left] (hBir : Scheme.BirationalOver r.left (𝟙 V.left)),
      pointClass X k (i.left (genericPoint V.left)) =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (AlgebraicGeometry.complexAnalytification.map (r ≫ i))
          (ratFundClass k Y) := by
    intro X _ _ _ _ V _ k i _ hDim Y r _ _ _ _ hBir
    set x : X.left := i.left (genericPoint V.left) with hxdef
    have hx : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.left (k : ℤ) := by
      let : V.left.Over (Spec (CommRingCat.of ℂ)) := ⟨i.left ≫ X.left ↘ Spec (CommRingCat.of ℂ)⟩
      have : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (i.left ≫ X.left ↘ Spec (CommRingCat.of ℂ)))
      have : IsLocallyNoetherian V.left :=
        LocallyOfFiniteType.isLocallyNoetherian (V.left ↘ Spec (CommRingCat.of ℂ))
      have h0 : Order.coheight (genericPoint V.left) = 0 :=
        Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
      have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
        (genericPoint V.left)
      rw [h0, hDim] at hsum
      have hht : Order.height (genericPoint V.left) = k := by
        have hsum' : ((Order.height (genericPoint V.left) : ℕ∞) : WithBot ℕ∞) =
            ((k : ℕ∞) : WithBot ℕ∞) := by simpa using hsum
        exact WithBot.coe_injective hsum'
      rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
      exact ⟨k, by rw [hxdef, Scheme.Hom.height_apply_eq_height i.left, hht], rfl⟩
    have hrangeV : Set.range i.left = closure ({x} : Set X.left) := by
      have hcl : closure ({genericPoint V.left} : Set V.left) = Set.univ :=
        genericPoint_spec V.left
      calc Set.range i.left = i.left '' Set.univ := (Set.image_univ).symm
        _ = i.left '' closure ({genericPoint V.left} : Set V.left) := by rw [hcl]
        _ = closure (i.left '' ({genericPoint V.left} : Set V.left)) :=
            (i.left.isClosedEmbedding.closure_image_eq _).symm
        _ = closure ({x} : Set X.left) := by simp [hxdef]
    have hpt : pointClass X k x =
        let V₀ := Classical.choose (hSubvar X k x hx)
        let hV₀ := Classical.choose_spec (hSubvar X k x hx)
        let i₀ : V₀ ⟶ X := Classical.choose hV₀
        let hV₀1 := Classical.choose_spec hV₀
        letI : AlgebraicGeometry.IsIntegral V₀.left := Classical.choose hV₀1
        let hV₀2 := Classical.choose_spec hV₀1
        letI : IsClosedImmersion i₀.left := Classical.choose hV₀2
        let hi₀ := Classical.choose_spec hV₀2
        letI : IsProjective V₀.hom := by
          rw [← Over.w i₀]
          exact closedSubscheme_isProjective ℂ X.hom i₀.left
        let hResV₀ := hRes V₀ k hi₀.2.2
        let Y₀ := Classical.choose hResV₀
        let hY₀ := Classical.choose_spec hResV₀
        let r₀ : Y₀ ⟶ V₀ := Classical.choose hY₀
        let hr₀ := Classical.choose_spec hY₀
        letI : AlgebraicGeometry.IsIntegral Y₀.left := hr₀.1
        letI : SmoothOfRelativeDimension k Y₀.hom := hr₀.2.2.1
        letI : IsProjective Y₀.hom := hr₀.2.2.2.1
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (AlgebraicGeometry.complexAnalytification.map (r₀ ≫ i₀))
          (ratFundClass k Y₀) := by
      dsimp only [pointClass]
      exact dite_eq_left_of_eq_true (eq_true hx)
    rw [hpt]
    set V₀ := Classical.choose (hSubvar X k x hx)
    set hV₀ := Classical.choose_spec (hSubvar X k x hx)
    set i₀ : V₀ ⟶ X := Classical.choose hV₀
    set hV₀1 := Classical.choose_spec hV₀
    have : AlgebraicGeometry.IsIntegral V₀.left := Classical.choose hV₀1
    set hV₀2 := Classical.choose_spec hV₀1
    have : IsClosedImmersion i₀.left := Classical.choose hV₀2
    set hi₀ := Classical.choose_spec hV₀2
    have : IsProjective V₀.hom := by
      rw [← Over.w i₀]
      exact closedSubscheme_isProjective ℂ X.hom i₀.left
    set hResV₀ := hRes V₀ k hi₀.2.2
    set Y₀ := Classical.choose hResV₀
    set hY₀ := Classical.choose_spec hResV₀
    set r₀ : Y₀ ⟶ V₀ := Classical.choose hY₀
    set hr₀ := Classical.choose_spec hY₀
    have : AlgebraicGeometry.IsIntegral Y₀.left := hr₀.1
    have : ConnectedSpace Y₀.left := hr₀.2.1
    have : SmoothOfRelativeDimension k Y₀.hom := hr₀.2.2.1
    have : IsProjective Y₀.hom := hr₀.2.2.2.1
    have : IsProjective r₀.left := hr₀.2.2.2.2.1
    have hker : i.left.ker = i₀.left.ker :=
      hKerEqOfRangeEq i.left i₀.left (hrangeV.trans hi₀.2.1.symm)
    let eLeft : V.left ⟶ V₀.left := IsClosedImmersion.lift i₀.left i.left hker.ge
    have heFac : eLeft ≫ i₀.left = i.left := IsClosedImmersion.lift_fac i₀.left i.left hker.ge
    have : IsIso eLeft := IsClosedImmersion.isIso_of_ker_eq i.left i₀.left eLeft heFac hker
    let e : V ⟶ V₀ := Over.homMk eLeft (by
      rw [← Over.w i₀, ← Category.assoc, heFac, Over.w i])
    have heOver : e ≫ i₀ = i := Over.OverMorphism.ext heFac
    have : IsProjective (r ≫ e).left := hProjCompIso r.left eLeft
    have hBirComp : Scheme.BirationalOver (r ≫ e).left (𝟙 V₀.left) := by
      have h1 : Scheme.BirationalOver (r.left ≫ eLeft) eLeft := by
        refine ⟨hBir.partialIso, ?_⟩
        change hBir.partialIso.iso.hom ≫ hBir.partialIso.target.ι ≫ eLeft =
          hBir.partialIso.source.ι ≫ r.left ≫ eLeft
        have ho := hBir.partialIso_isOver
        change hBir.partialIso.iso.hom ≫ hBir.partialIso.target.ι ≫ 𝟙 V.left =
          hBir.partialIso.source.ι ≫ r.left at ho
        rw [Category.comp_id] at ho
        rw [← Category.assoc, ← Category.assoc, ho]
      have h2 : Scheme.BirationalOver eLeft (𝟙 V₀.left) :=
        Scheme.Hom.birationalOver eLeft (𝟙 V₀.left) eLeft (Category.comp_id eLeft)
      exact h1.trans h2
    have : ConnectedSpace Y.left := inferInstance
    have hind := (resolution_independence k X).2 1
      (fun _ => V₀) (fun _ => i₀) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => hi₀.2.2) (fun _ => Y₀) (fun _ => Y) (fun _ => r₀) (fun _ => r ≫ e)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => hr₀.2.2.2.2.2.1) (fun _ => hBirComp)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => (1 : ℚ))
    simp only [resolvedCycleCandidate, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_smul] at hind
    rw [Category.assoc, heOver] at hind
    exact hind
  -- Step 7b: Proper pushforward compatibility on a single point `x` of dimension `k`.
  have hPushPoint : ∀ (X X' : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X.left]
      [IsLocallyNoetherian X'.left] [IsProjective X.hom] [IsProjective X'.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      [LocallyOfFiniteType (X'.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ) (p : X ⟶ X') [IsProper p.left]
      (x : X.left) (_hx : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.left (k : ℤ)),
      AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (AlgebraicGeometry.complexAnalytification.map p) (pointClass X k x) =
        (p.left.residueDegree x : ℚ) • pointClass X' k (p.left x) := by
    intro X X' _ _ _ _ _ _ _ _ k p _ x hx
    obtain ⟨V, i, hVInt, hiClosed, hVgen, hVrange, hVdim⟩ := hSubvar X k x hx
    have : IsProjective V.hom := by
      rw [← Over.w i]
      exact closedSubscheme_isProjective ℂ X.hom i.left
    obtain ⟨Y_V, r_V, hYVInt, hYVConn, hYVSmooth, hYVProj, hrVProj, hrVBir, _⟩ := hRes V k hVdim
    rw [← hVgen, hPointClass_eq X V k i hVdim Y_V r_V hrVBir]
    rw [← hHomComp k (AlgebraicGeometry.complexAnalytification.map (r_V ≫ i))
      (AlgebraicGeometry.complexAnalytification.map p) (ratFundClass k Y_V), ← Functor.map_comp]
    set y : X'.left := p.left (i.left (genericPoint V.left)) with hydef
    by_cases hy : y ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X'.left (k : ℤ)
    · -- Same-dimension image case: factor through reduced closure `W` of `y`.
      obtain ⟨W, j, hWInt, hjClosed, hWgen, hWrange, hWdim⟩ := hSubvar X' k y hy
      have : IsProjective W.hom := by
        rw [← Over.w j]
        exact closedSubscheme_isProjective ℂ X'.hom j.left
      obtain ⟨Y_W, r_W, hYWInt, hYWConn, hYWSmooth, hYWProj, hrWProj, hrWBir, _⟩ := hRes W k hWdim
      rw [← hWgen, hPointClass_eq X' W k j hWdim Y_W r_W hrWBir]
      -- Factor `i ≫ p` through `j : W ⟶ X'`.
      have hrangeIP : Set.range (i.left ≫ p.left) ⊆ Set.range j.left := by
        rw [hWrange]
        rintro _ ⟨v, rfl⟩
        have hv : i.left v ∈ closure ({x} : Set X.left) := by
          rw [← hVrange]; exact ⟨v, rfl⟩
        have hcont : p.left (i.left v) ∈ p.left '' closure ({x} : Set X.left) := ⟨i.left v, hv, rfl⟩
        have hsub : p.left '' closure ({x} : Set X.left) ⊆ closure (p.left '' ({x} : Set X.left)) :=
          image_closure_subset_closure_image p.left.continuous
        simpa [hydef, hVgen] using hsub hcont
      have hkerLe : j.left.ker ≤ (i.left ≫ p.left).ker := by
        let Z : TopologicalSpace.Closeds X'.left :=
          ⟨Set.range j.left, j.left.isClosedEmbedding.isClosed_range⟩
        have hjker : j.left.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
          apply le_antisymm
          · exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (by
              show Set.range j.left ⊆ (j.left.ker.support : Set X'.left)
              rw [Scheme.Hom.support_ker, j.left.isClosedEmbedding.isClosed_range.closure_eq])
          · exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset j.left le_rfl
        rw [hjker]
        exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (i.left ≫ p.left) hrangeIP
      let qLeft : V.left ⟶ W.left := IsClosedImmersion.lift j.left (i.left ≫ p.left) hkerLe
      let q : V ⟶ W := Over.homMk qLeft (by
        rw [← Over.w j, ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, Over.w p,
          Over.w i])
      have hqFac : q.left ≫ j.left = i.left ≫ p.left :=
        IsClosedImmersion.lift_fac j.left (i.left ≫ p.left) hkerLe
      have hqOver : q ≫ j = i ≫ p := Over.OverMorphism.ext hqFac
      have : IsProper (q.left ≫ j.left) := by rw [hqFac]; infer_instance
      have : IsProper q.left := IsProper.of_comp q.left j.left
      have hqGen : q.left (genericPoint V.left) = genericPoint W.left := by
        apply j.left.isClosedEmbedding.injective
        change (q.left ≫ j.left) (genericPoint V.left) = j.left (genericPoint W.left)
        rw [hqFac, hWgen]; rfl
      have : IsDominant q.left := by
        refine ⟨denseRange_iff_closure_range.mpr ?_⟩
        have hsub : closure ({genericPoint W.left} : Set W.left) ⊆ closure (Set.range q.left) :=
          closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint V.left, hqGen⟩)
        rw [genericPoint_spec W.left] at hsub
        exact Set.univ_subset_iff.mp hsub
      have hdegEq : q.left.residueDegree (genericPoint V.left) =
          p.left.residueDegree (i.left (genericPoint V.left)) := by
        have h1 : (q.left ≫ j.left).residueDegree (genericPoint V.left) =
            q.left.residueDegree (genericPoint V.left) := by
          rw [Scheme.Hom.residueDegree_comp,
            Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks j.left, one_mul]
        have h2 : (i.left ≫ p.left).residueDegree (genericPoint V.left) =
            p.left.residueDegree (i.left (genericPoint V.left)) := by
          rw [Scheme.Hom.residueDegree_comp,
            Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks i.left, mul_one]
        rw [← h1, hqFac, h2]
      obtain ⟨Ytilde, hYTInt, hYTConn, hYTSmooth, hYTProj, p₁, p₂, hp1Dom, hp2Dom, hcomm,
        hsurj1, hsurj2, hdeg1, hdeg2⟩ :=
        dominantGraphResolution k V W hVdim hWdim q Y_V Y_W r_V r_W hrVBir hrWBir
      obtain ⟨_, e₁, he₁, _, hrat1⟩ := generic_degree_fundamental_class k Ytilde Y_V p₁ hsurj1
      have he1_eq : e₁ = 1 := Option.some.inj (he₁.symm.trans hdeg1)
      subst he1_eq
      obtain ⟨_, e₂, he₂, _, hrat2⟩ := generic_degree_fundamental_class k Ytilde Y_W p₂ hsurj2
      have he2_eq : e₂ = q.left.residueDegree (genericPoint V.left) :=
        Option.some.inj (he₂.symm.trans hdeg2)
      subst he2_eq
      have hrat1' : AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
            (AlgebraicGeometry.complexAnalytification.map p₁) (ratFundClass k Ytilde) =
          ratFundClass k Y_V := by
        dsimp only [ratFundClass]
        rw [Nat.cast_one, one_smul] at hrat1
        exact hrat1
      have hrat2' : AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
            (AlgebraicGeometry.complexAnalytification.map p₂) (ratFundClass k Ytilde) =
          (q.left.residueDegree (genericPoint V.left) : ℚ) • ratFundClass k Y_W := by
        dsimp only [ratFundClass]
        exact hrat2
      rw [← hrat1',
        ← hHomComp k (AlgebraicGeometry.complexAnalytification.map p₁)
          (AlgebraicGeometry.complexAnalytification.map ((r_V ≫ i) ≫ p)) (ratFundClass k Ytilde),
        ← Functor.map_comp, Category.assoc r_V i p, ← hqOver,
        ← Category.assoc p₁ r_V (q ≫ j), ← Category.assoc (p₁ ≫ r_V) q j,
        Category.assoc p₁ r_V q, ← hcomm, Category.assoc p₂ r_W j, Functor.map_comp,
        hHomComp k (AlgebraicGeometry.complexAnalytification.map p₂)
          (AlgebraicGeometry.complexAnalytification.map (r_W ≫ j)) (ratFundClass k Ytilde),
        hrat2']
      exact ((AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
        (AlgebraicGeometry.complexAnalytification.map (r_W ≫ j))).map_smul _ _).trans (by
          rw [hdegEq]; rfl)
    · -- Dimension-drop case: `height y < k`, so both sides are `0`.
      have hpt0 : pointClass X' k y = 0 := by
        dsimp only [pointClass]
        exact dite_eq_right_of_eq_false (eq_false hy)
      rw [hpt0, smul_zero]
      obtain ⟨n, hnx, hnk⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hx
      have hnk' : n = k := Int.ofNat.inj hnk
      subst hnk'
      have hspec : SpecializingMap p.left := p.left.isClosedMap.specializingMap
      have hle : Order.height y ≤ Order.height x := by
        simpa [hydef, hVgen] using hspec.height_apply_le_height x
      rw [hnx] at hle
      have hlt : Order.height y < (n : ℕ∞) := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        exact hy (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨n, heq, rfl⟩)
      have hneTop : Order.height y ≠ ⊤ := ne_top_of_lt hlt
      let d : ℕ := (Order.height y).toNat
      have hd_eq : Order.height y = (d : ℕ∞) := (ENat.natCast_toNat hneTop).symm
      have hdk : d < n := by
        rw [hd_eq] at hlt
        exact_mod_cast hlt
      let I_y : X'.left.IdealSheafData :=
        Scheme.IdealSheafData.vanishingIdeal ⟨closure ({y} : Set X'.left), isClosed_closure⟩
      let W : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I_y.subschemeι ≫ X'.hom)
      let j : W ⟶ X' := Over.homMk I_y.subschemeι rfl
      have : AlgebraicGeometry.IsIntegral W.left := inferInstanceAs
        (AlgebraicGeometry.IsIntegral (Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({y} : Set X'.left), isClosed_closure⟩).subscheme)
      have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion I_y.subschemeι)
      have : IsProjective W.hom := by
        rw [← Over.w j]
        exact closedSubscheme_isProjective ℂ X'.hom j.left
      have hWdim : topologicalKrullDim W.left = (d : WithBot ℕ∞) := by
        let : W.left.Over (Spec (CommRingCat.of ℂ)) := ⟨j.left ≫ X'.left ↘ Spec (CommRingCat.of ℂ)⟩
        have : LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ)) :=
          inferInstanceAs (LocallyOfFiniteType (j.left ≫ X'.left ↘ Spec (CommRingCat.of ℂ)))
        have : IsLocallyNoetherian W.left :=
          LocallyOfFiniteType.isLocallyNoetherian (W.left ↘ Spec (CommRingCat.of ℂ))
        have h0 : Order.coheight (genericPoint W.left) = 0 :=
          Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
        have hgenW : j.left (genericPoint W.left) = y :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
        have hht : Order.height (genericPoint W.left) = d := by
          rw [← Scheme.Hom.height_apply_eq_height j.left, hgenW, hd_eq]
        have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
          (genericPoint W.left)
        rw [h0, hht] at hsum
        simpa using hsum.symm
      -- Factor `r_V ≫ i ≫ p` through `j : W ⟶ X'`.
      have hrangeRIP : Set.range (r_V.left ≫ i.left ≫ p.left) ⊆ closure ({y} : Set X'.left) := by
        rintro _ ⟨z, rfl⟩
        have hz : i.left (r_V.left z) ∈ closure ({x} : Set X.left) := by
          rw [← hVrange]; exact ⟨r_V.left z, rfl⟩
        have hsub : p.left '' closure ({x} : Set X.left) ⊆ closure (p.left '' ({x} : Set X.left)) :=
          image_closure_subset_closure_image p.left.continuous
        simpa [hydef, hVgen] using hsub ⟨i.left (r_V.left z), hz, rfl⟩
      have hkerLe : j.left.ker ≤ (r_V.left ≫ i.left ≫ p.left).ker := by
        change I_y.subschemeι.ker ≤ _
        rw [Scheme.IdealSheafData.ker_subschemeι]
        exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
          (r_V.left ≫ i.left ≫ p.left) hrangeRIP
      let gLeft : Y_V.left ⟶ W.left :=
        IsClosedImmersion.lift j.left (r_V.left ≫ i.left ≫ p.left) hkerLe
      have hgFac : gLeft ≫ j.left = r_V.left ≫ i.left ≫ p.left :=
        IsClosedImmersion.lift_fac j.left (r_V.left ≫ i.left ≫ p.left) hkerLe
      let g : Y_V ⟶ W := Over.homMk gLeft (by
        rw [← Over.w j, ← Category.assoc, hgFac, Category.assoc, Category.assoc, Over.w p, Over.w i,
          Over.w r_V])
      have hgOver : g ≫ j = r_V ≫ i ≫ p := Over.OverMorphism.ext hgFac
      -- `H_{2n}(W(ℂ), ℚ)` is zero by `dimensionDropVanishing` and coefficient iso `ℚ ≅ ULift ℚ`.
      have hZeroULift : Limits.IsZero
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
              (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of (ComplexPoint W))).homology (2 * n)) :=
        (dimensionDropVanishing W d hWdim).1 (2 * n) (by omega)
      let eQ : ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ (ULift ℚ) :=
        (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm.toModuleIso
      let eH : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint W)) (2 * n) ≅
          (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
              (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of (ComplexPoint W))).homology (2 * n) :=
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * n)).mapIso eQ).app
          (TopCat.of (ComplexPoint W))
      have hZeroW : Limits.IsZero
          (AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint W)) (2 * n)) :=
        hZeroULift.of_iso eH
      rw [Category.assoc r_V i p, ← hgOver, Functor.map_comp,
        hHomComp n (AlgebraicGeometry.complexAnalytification.map g)
          (AlgebraicGeometry.complexAnalytification.map j) (ratFundClass n Y_V)]
      have hEq0 : AlgebraicTopology.Singular.homologyMap ℚ (2 * n)
          (AlgebraicGeometry.complexAnalytification.map g) (ratFundClass n Y_V) = 0 := by
        have hsub : Subsingleton
            (AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint W)) (2 * n)) :=
          ModuleCat.isZero_iff_subsingleton.mp hZeroW
        exact @Subsingleton.elim _ hsub _ _
      rw [hEq0]
      exact (AlgebraicTopology.Singular.homologyMap ℚ (2 * n)
        (AlgebraicGeometry.complexAnalytification.map j)).map_zero
  -- Step 7: Proper pushforward compatibility on cycles.
  have hPushforward : ∀ (X X' : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X.left]
      [IsLocallyNoetherian X'.left] [IsProjective X.hom] [IsProjective X'.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      [LocallyOfFiniteType (X'.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ) (p : X ⟶ X') [IsProper p.left]
      (α : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left (k : ℤ)),
      clCycle X' k (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ p.left α) =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (AlgebraicGeometry.complexAnalytification.map p)
          (clCycle X k α) := by
    intro X X' _ _ _ _ _ _ _ _ k p _ α
    have : CompactSpace X.left := hCompact X
    have : CompactSpace X'.left := hCompact X'
    have hS : ((α : AlgebraicCycle X.left ℤ).support).Finite := by
      simpa using (α : AlgebraicCycle X.left ℤ).locallyFiniteSupport.finite_inter_support_of_isCompact
        isCompact_univ
    let S : Finset X.left := hS.toFinset
    have hRHS : AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (AlgebraicGeometry.complexAnalytification.map p) (clCycle X k α) =
        ∑ x ∈ S, ((α : AlgebraicCycle X.left ℤ) x : ℚ) •
          ((p.left.residueDegree x : ℚ) • pointClass X' k (p.left x)) := by
      simp only [clCycle, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [finsum_eq_sum_of_support_subset (s := S) _ (fun x hx => by
        show x ∈ S
        rw [Set.Finite.mem_toFinset]
        intro h0; exact hx (by simp [h0]))]
      refine (_root_.map_sum (AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
        (AlgebraicGeometry.complexAnalytification.map p)) _ _).trans ?_
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxdim : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.left (k : ℤ) :=
        TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mp α.property
          (hS.mem_toFinset.mp hx)
      exact ((AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
        (AlgebraicGeometry.complexAnalytification.map p)).map_smul _ _).trans (by
          congr 1
          exact hPushPoint X X' k p x hxdim)
    rw [hRHS]
    simp only [clCycle, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    let T : Finset X'.left := S.image p.left
    have hsuppT : Function.support (fun y : X'.left =>
        ((TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ p.left α : AlgebraicCycle X'.left ℤ) y : ℚ) •
          pointClass X' k y) ⊆ (T : Set X'.left) := by
      intro y hy
      have hne : (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ p.left α : AlgebraicCycle X'.left ℤ) y ≠ 0 := by
        intro h0; exact hy (by simp [h0])
      rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap,
        AlgebraicCycle.map_height_apply ℂ] at hne
      by_contra hnot
      apply hne
      refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hxS : x ∉ S := fun hxS => hnot (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨x, hxS, Set.mem_singleton_iff.mp hx⟩))
      have hα0 : (α : AlgebraicCycle X.left ℤ) x = 0 := by
        by_contra hαne
        exact hxS (hS.mem_toFinset.mpr hαne)
      simp [hα0]
    rw [finsum_eq_sum_of_support_subset (s := T) _ hsuppT]
    have hcoeff : ∀ y ∈ T,
        ((TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ p.left α : AlgebraicCycle X'.left ℤ) y : ℚ) =
          ∑ x ∈ S.filter (fun x => p.left x = y),
            ((α : AlgebraicCycle X.left ℤ) x : ℚ) * (p.left.residueDegree x : ℚ) := by
      intro y _
      rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap, AlgebraicCycle.map_height_apply ℂ]
      have hfib : (∑ᶠ x ∈ p.left ⁻¹' {y},
          (α : AlgebraicCycle X.left ℤ) x * (p.left.residueDegree x : ℤ)) =
          ∑ x ∈ S.filter (fun x => p.left x = y),
            (α : AlgebraicCycle X.left ℤ) x * (p.left.residueDegree x : ℤ) := by
        have hstep : (∑ᶠ x ∈ p.left ⁻¹' {y},
            (α : AlgebraicCycle X.left ℤ) x * (p.left.residueDegree x : ℤ)) =
            ∑ᶠ x : X.left, if p.left x = y then
              (α : AlgebraicCycle X.left ℤ) x * (p.left.residueDegree x : ℤ) else 0 := by
          refine finsum_congr fun x => ?_
          by_cases hxy : p.left x = y
          · have : Unique (x ∈ p.left ⁻¹' {y}) := ⟨⟨hxy⟩, fun _ => rfl⟩
            simp [hxy]
          · have : IsEmpty (x ∈ p.left ⁻¹' {y}) := ⟨hxy⟩
            simp [hxy]
        rw [hstep, finsum_eq_sum_of_support_subset (s := S.filter (fun x => p.left x = y))]
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [ite_eq_left_iff.mpr (fun h => (h (Finset.mem_filter.mp hx).2).elim)]
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter]
          by_cases hxy : p.left x = y
          · refine ⟨hS.mem_toFinset.mpr fun h0 => hx (by simp [hxy, h0]), hxy⟩
          · exact (hx (by simp [hxy])).elim
      rw [hfib, Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ => by simp
    calc ∑ y ∈ T, ((TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ p.left α : AlgebraicCycle X'.left ℤ) y : ℚ) •
            pointClass X' k y
        = ∑ y ∈ T, (∑ x ∈ S.filter (fun x => p.left x = y),
            ((α : AlgebraicCycle X.left ℤ) x : ℚ) * (p.left.residueDegree x : ℚ)) •
              pointClass X' k y :=
          Finset.sum_congr rfl fun y hy => by rw [hcoeff y hy]
      _ = ∑ y ∈ T, ∑ x ∈ S.filter (fun x => p.left x = y),
            (((α : AlgebraicCycle X.left ℤ) x : ℚ) * (p.left.residueDegree x : ℚ)) •
              pointClass X' k y :=
          Finset.sum_congr rfl fun y _ => Finset.sum_smul
      _ = ∑ y ∈ T, ∑ x ∈ S.filter (fun x => p.left x = y),
            ((α : AlgebraicCycle X.left ℤ) x : ℚ) •
              ((p.left.residueDegree x : ℚ) • pointClass X' k (p.left x)) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
            rw [(Finset.mem_filter.mp hx).2, mul_smul]
      _ = ∑ x ∈ S, ((α : AlgebraicCycle X.left ℤ) x : ℚ) •
            ((p.left.residueDegree x : ℚ) • pointClass X' k (p.left x)) :=
          Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem p.left hx) _
  -- Step 8: Vanishing on rational equivalence.
  have hRatEquiv : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ),
      TauCeti.AlgebraicGeometry.Chow.RatEquiv X.left (k : ℤ) ≤ (clCycle X k).ker := by
    intro X _ _ _ _ k α hα
    rw [AddMonoidHom.mem_ker]
    obtain ⟨F, hF⟩ := TauCeti.AlgebraicGeometry.Chow.mem_ratEquiv_iff.mp hα
    have : CompactSpace X.left := hCompact X
    -- Each `F.W j` is integral hence nonempty, so `F.ι` is finite by compactness + local finiteness.
    have hFinI : (Set.univ : Set F.ι).Finite := by
      have h1 := F.locallyFinite.finite_nonempty_inter_compact (isCompact_univ (X := X.left))
      refine h1.subset fun j _ => ?_
      exact ⟨F.i j (genericPoint (F.W j)), ⟨genericPoint (F.W j), rfl⟩, trivial⟩
    -- Vanishing for a single component `(F.i j)_* div(F.r j)`.
    have hCompZero : ∀ j : F.ι,
        ∃ γ : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left (k : ℤ),
          (γ : AlgebraicCycle X.left ℤ) = F.component j ∧ clCycle X k γ = 0 := by
      intro j
      let W : Over (Spec (CommRingCat.of ℂ)) := Over.mk (F.i j ≫ X.hom)
      let iW : W ⟶ X := Over.homMk (F.i j) rfl
      have : AlgebraicGeometry.IsIntegral W.left := F.isIntegral j
      have : IsClosedImmersion iW.left := F.isClosedImmersion j
      have : IsProjective W.hom := by
        rw [← Over.w iW]
        exact closedSubscheme_isProjective ℂ X.hom iW.left
      have : LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType W.hom)
      have : IsLocallyNoetherian W.left :=
        LocallyOfFiniteType.isLocallyNoetherian (W.left ↘ Spec (CommRingCat.of ℂ))
      have hWdim : topologicalKrullDim W.left = ((k + 1 : ℕ) : WithBot ℕ∞) := by
        obtain ⟨n, hng, hnk⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp
          (F.genericPoint_mem j)
        have hn : n = k + 1 := by omega
        subst hn
        have hng' : Order.height (genericPoint W.left) = ((k + 1 : ℕ) : ℕ∞) := hng
        have h0 : Order.coheight (genericPoint W.left) = 0 :=
          Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
        have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
          (genericPoint W.left)
        rw [h0, hng'] at hsum
        simpa using hsum.symm
      -- `div (F.r j)` is a `k`-cycle on `W`.
      have hdivMem : TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j) ∈
          TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension W.left (k : ℤ) := by
        rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff]
        intro y hy
        have hco : Order.coheight y = 1 := by
          by_contra hne
          exact hy (by
            rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
            exact Scheme.ord_eq_zero_of_coheight_neq_one hne _)
        have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ y
        rw [hco, hWdim] at hsum
        have hht : Order.height y = (k : ℕ∞) := by
          have h1 : (1 : ℕ∞) + Order.height y = ((k + 1 : ℕ) : ℕ∞) := by
            exact_mod_cast hsum
          cases hhy : Order.height y with
          | top => rw [hhy, add_top] at h1; exact (ENat.top_ne_natCast _ h1).elim
          | coe m =>
            rw [hhy] at h1
            have hm : 1 + m = k + 1 := by exact_mod_cast h1
            have : m = k := by omega
            simp [this]
        rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
        exact ⟨k, hht, rfl⟩
      let δ : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension W.left (k : ℤ) :=
        ⟨TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j), hdivMem⟩
      have : iW.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨Over.w iW⟩
      refine ⟨TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ iW.left δ, ?_, ?_⟩
      · rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap,
          TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.component_def]
        rfl
      · rw [hPushforward W X k iW δ]
        suffices hW0 : clCycle W k δ = 0 by
          rw [hW0]
          exact (AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
            (AlgebraicGeometry.complexAnalytification.map iW)).map_zero
        -- Resolve `W` by a smooth connected projective variety `W'`.
        obtain ⟨W', h, hW'Int, hW'Conn, hW'Smooth, hW'Proj, hhProj, hhBir, hW'dim⟩ :=
          hRes W (k + 1) hWdim
        have : h.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨Over.w h⟩
        have : LocallyOfFiniteType (W'.left ↘ Spec (CommRingCat.of ℂ)) :=
          inferInstanceAs (LocallyOfFiniteType W'.hom)
        have : IsLocallyNoetherian W'.left :=
          LocallyOfFiniteType.isLocallyNoetherian (W'.left ↘ Spec (CommRingCat.of ℂ))
        have : IsProper h.left := inferInstance
        -- `h.left` is dominant and induces an isomorphism on function fields.
        let pIso := hhBir.partialIso
        have hpComm : pIso.iso.hom ≫ pIso.target.ι = pIso.source.ι ≫ h.left := by
          have ho := hhBir.partialIso_isOver
          change pIso.iso.hom ≫ pIso.target.ι ≫ 𝟙 W.left = pIso.source.ι ≫ h.left at ho
          simpa using ho
        have : IsDominant h.left := by
          refine ⟨denseRange_iff_closure_range.mpr ?_⟩
          have hsub : (pIso.target : Set W.left) ⊆ Set.range h.left := by
            intro w hw
            refine ⟨pIso.source.ι (pIso.iso.inv ⟨w, hw⟩), ?_⟩
            change (pIso.iso.inv ≫ pIso.source.ι ≫ h.left) ⟨w, hw⟩ = w
            rw [← hpComm, Iso.inv_hom_id_assoc]
            rfl
          exact Set.eq_univ_of_subset (closure_mono hsub) pIso.dense_target.closure_eq
        have : Nonempty (pIso.source : Scheme) := pIso.dense_source.nonempty.to_subtype
        have : Nonempty (pIso.target : Scheme) := pIso.dense_target.nonempty.to_subtype
        have : AlgebraicGeometry.IsIntegral (pIso.source : Scheme) :=
          isIntegral_of_isOpenImmersion pIso.source.ι
        have : AlgebraicGeometry.IsIntegral (pIso.target : Scheme) :=
          isIntegral_of_isOpenImmersion pIso.target.ι
        have : IsDominant pIso.source.ι := ⟨by
          rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
          exact pIso.dense_source.closure_eq⟩
        have : IsDominant pIso.target.ι := ⟨by
          rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
          exact pIso.dense_target.closure_eq⟩
        have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap h.left) := by
          have hkey : ∀ (f₁ f₂ : (pIso.source : Scheme) ⟶ W.left) [IsDominant f₁] [IsDominant f₂],
              f₁ = f₂ → AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂) := by
            rintro f₁ f₂ _ _ rfl; rfl
          have hcomp : AlgebraicGeometry.Scheme.Hom.functionFieldMap h.left ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.source.ι) =
              (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.target.ι) ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.iso.hom) := by
            rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
            exact hkey _ _ hpComm.symm
          have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.source.ι) := inferInstance
          have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.target.ι) := inferInstance
          have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.iso.hom) :=
            Scheme.Hom.isIso_functionFieldMap pIso.iso.hom
          have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap h.left ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.source.ι)) := by
            rw [hcomp]; infer_instance
          exact IsIso.of_isIso_comp_right (AlgebraicGeometry.Scheme.Hom.functionFieldMap h.left) (AlgebraicGeometry.Scheme.Hom.functionFieldMap pIso.source.ι)
        -- Pull back `F.r j` to `g' : W'.left.functionFieldˣ` and push forward `div g'`.
        let rj : W.left.functionFieldˣ := F.r j
        let g' : W'.left.functionFieldˣ :=
          Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap h.left).hom.toMonoidHom rj
        have hdivMem' : TauCeti.AlgebraicGeometry.AlgebraicCycle.div g' ∈
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension W'.left (k : ℤ) := by
          rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff]
          intro y hy
          have hco : Order.coheight y = 1 := by
            by_contra hne
            exact hy (by
              rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
              exact Scheme.ord_eq_zero_of_coheight_neq_one hne _)
          have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ y
          rw [hco, hW'dim] at hsum
          have hht : Order.height y = (k : ℕ∞) := by
            have h1 : (1 : ℕ∞) + Order.height y = ((k + 1 : ℕ) : ℕ∞) := by
              exact_mod_cast hsum
            cases hhy : Order.height y with
            | top => rw [hhy, add_top] at h1; exact (ENat.top_ne_natCast _ h1).elim
            | coe m =>
              rw [hhy] at h1
              have hm : 1 + m = k + 1 := by exact_mod_cast h1
              have : m = k := by omega
              simp [this]
          rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
          exact ⟨k, hht, rfl⟩
        let δ' : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension W'.left (k : ℤ) :=
          ⟨TauCeti.AlgebraicGeometry.AlgebraicCycle.div g', hdivMem'⟩
        have hpushδ : TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ h.left δ' = δ := by
          apply Subtype.ext
          rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap]
          change AlgebraicCycle.map h.left Order.height Order.height
              (TauCeti.AlgebraicGeometry.AlgebraicCycle.div g') =
            TauCeti.AlgebraicGeometry.AlgebraicCycle.div rj
          have hnorm := HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm ℂ h.left
            (hW'dim.trans hWdim.symm) g'
          rw [hnorm]
          congr 1
          let : Algebra W.left.functionField W'.left.functionField :=
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap h.left).hom.toAlgebra
          have hbij : Function.Bijective (algebraMap W.left.functionField W'.left.functionField) := by
            rw [RingHom.algebraMap_toAlgebra]
            exact (ConcreteCategory.bijective_of_isIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap h.left))
          have hfr : Module.finrank W.left.functionField W'.left.functionField = 1 :=
            (LinearEquiv.ofBijective (Algebra.linearMap W.left.functionField W'.left.functionField)
              hbij).finrank_eq.symm.trans (Module.finrank_self W.left.functionField)
          ext
          simp only [Units.coe_map, g']
          change Algebra.norm W.left.functionField
            (algebraMap W.left.functionField W'.left.functionField (rj : W.left.functionField)) = _
          rw [Algebra.norm_algebraMap, hfr, pow_one]
        rw [← hpushδ, hPushforward W' W k h δ']
        suffices hW'0 : clCycle W' k δ' = 0 by
          rw [hW'0]
          exact (AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
            (AlgebraicGeometry.complexAnalytification.map h)).map_zero
        -- Smooth connected projective `W'`: write `div g' = D_s - D_t` and use `section_divisor_class_independent`.
        obtain ⟨L, s, t, hs, ht, hord⟩ := smoothPrincipalDivisorSectionDiff (k + 1) W' g'
        let Ds := OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) L.obj s hs
        let Dt := OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) L.obj t ht
        let Sfin : Finset (TauCeti.AlgebraicGeometry.CodimensionOnePoint W'.left) :=
          Ds.support ∪ Dt.support
        let m : ℕ := Sfin.card
        let eFin : Fin m ≃ Sfin := (Finset.equivFin Sfin).symm
        let E : Fin m → TauCeti.AlgebraicGeometry.CodimensionOnePoint W'.left := fun j => (eFin j).1
        have hEiff : ∀ E₀, (TauCeti.AlgebraicGeometry.WeilDivisor.coeff Ds E₀ ≠ 0 ∨
            TauCeti.AlgebraicGeometry.WeilDivisor.coeff Dt E₀ ≠ 0) ↔ ∃ j, E j = E₀ := by
          intro E₀
          constructor
          · intro h0
            have hmem : E₀ ∈ Sfin := Finset.mem_union.mpr (by
              rcases h0 with h1 | h2
              · left; exact Finsupp.mem_support_iff.mpr h1
              · right; exact Finsupp.mem_support_iff.mpr h2)
            exact ⟨eFin.symm ⟨E₀, hmem⟩, by simp [E]⟩
          · rintro ⟨j, rfl⟩
            rcases Finset.mem_union.mp (eFin j).2 with h1 | h2
            · left; exact Finsupp.mem_support_iff.mp h1
            · right; exact Finsupp.mem_support_iff.mp h2
        have hEinj : Function.Injective E := fun j₁ j₂ h =>
          eFin.injective (Subtype.ext h)
        have hEdim : ∀ j : Fin m, (E j : W'.left) ∈
            TauCeti.AlgebraicGeometry.Chow.pointsOfDimension W'.left (k : ℤ) := by
          intro j
          have hco : Order.coheight (E j : W'.left) = 1 := (E j).2
          have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
            (E j : W'.left)
          rw [hco, hW'dim] at hsum
          have hht : Order.height (E j : W'.left) = (k : ℕ∞) := by
            have h1 : (1 : ℕ∞) + Order.height (E j : W'.left) = ((k + 1 : ℕ) : ℕ∞) := by
              exact_mod_cast hsum
            cases hhy : Order.height (E j : W'.left) with
            | top => rw [hhy, add_top] at h1; exact (ENat.top_ne_natCast _ h1).elim
            | coe r =>
              rw [hhy] at h1
              have hr : 1 + r = k + 1 := by exact_mod_cast h1
              have : r = k := by omega
              simp [this]
          rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
          exact ⟨k, hht, rfl⟩
        choose V iV hVInt hVClosed hVgen hVrange hVdim using fun j : Fin m =>
          hSubvar W' k (E j : W'.left) (hEdim j)
        have hVProj : ∀ j : Fin m, IsProjective (V j).hom := fun j => by
          rw [← Over.w (iV j)]
          exact closedSubscheme_isProjective ℂ W'.hom (iV j).left
        choose Y rY hYInt hYConn hYSmooth hYProj hrProj hrBir _ using fun j : Fin m =>
          @hRes (V j) (hVInt j) (hVProj j) k (hVdim j)
        have hsec := section_divisor_class_independent k W' L s t hs ht m E hEiff hEinj
          V iV hVInt hVClosed hVrange hVdim Y rY hrProj hrBir hYInt hYSmooth hYProj hYConn
        -- Rewrite `clCycle W' k δ'` as the difference of the two `resolvedCycleCandidate`s.
        have hCand : ∀ a : Fin m → ℚ,
            resolvedCycleCandidate W' k m V iV hVInt hVClosed hVdim Y rY hrProj hrBir
              hYInt hYSmooth hYProj a =
            ∑ j : Fin m, a j • pointClass W' k (E j : W'.left) := by
          intro a
          simp only [resolvedCycleCandidate]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have := @hPointClass_eq W' _ _ _ _ (V j) (hVInt j) k (iV j) (hVClosed j) (hVdim j)
            (Y j) (rY j) (hYInt j) (hYSmooth j) (hYProj j) (hrProj j) (hrBir j)
          rw [hVgen j] at this
          rw [this]
          rfl
        have hEqSum : clCycle W' k δ' =
            ∑ j : Fin m, ((W'.left.ord (g' : W'.left.functionField) (E j : W'.left) : ℤ) : ℚ) •
              pointClass W' k (E j : W'.left) := by
          simp only [clCycle, AddMonoidHom.coe_mk, ZeroHom.coe_mk, δ']
          let imgFin : Finset W'.left := Finset.univ.image (fun j : Fin m => (E j : W'.left))
          have hsuppSub : Function.support (fun x : W'.left =>
              ((TauCeti.AlgebraicGeometry.AlgebraicCycle.div g' : AlgebraicCycle W'.left ℤ) x : ℚ) •
                pointClass W' k x) ⊆ (imgFin : Set W'.left) := by
            intro x hx
            have hne : W'.left.ord (g' : W'.left.functionField) x ≠ 0 := by
              intro h0
              exact hx (by simp [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, h0])
            have hco : Order.coheight x = 1 := by
              by_contra hne1
              exact hne (Scheme.ord_eq_zero_of_coheight_neq_one hne1 _)
            let E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint W'.left := ⟨x, hco⟩
            have hne' : TauCeti.AlgebraicGeometry.WeilDivisor.coeff Ds E₀ ≠ 0 ∨
                TauCeti.AlgebraicGeometry.WeilDivisor.coeff Dt E₀ ≠ 0 := by
              by_contra hboth
              push Not at hboth
              have := hord E₀
              rw [hboth.1, hboth.2, sub_self] at this
              exact hne this
            obtain ⟨j, hj⟩ := (hEiff E₀).mp hne'
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨j, Finset.mem_univ j, congrArg Subtype.val hj⟩)
          rw [finsum_eq_sum_of_support_subset _ hsuppSub]
          rw [Finset.sum_image (fun j₁ _ j₂ _ h => hEinj (Subtype.ext h))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
        rw [hEqSum]
        have hdiff : (∑ j : Fin m,
              ((W'.left.ord (g' : W'.left.functionField) (E j : W'.left) : ℤ) : ℚ) •
                pointClass W' k (E j : W'.left)) =
            (∑ j : Fin m, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff Ds (E j) : ℤ) : ℚ) •
              pointClass W' k (E j : W'.left)) -
            (∑ j : Fin m, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff Dt (E j) : ℤ) : ℚ) •
              pointClass W' k (E j : W'.left)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hord (E j), Int.cast_sub, sub_smul]
        rw [hdiff, ← hCand, ← hCand, hsec, sub_self]
    choose γ hγ_coe hγ_zero using hCompZero
    have hα_eq : α = ∑ j ∈ hFinI.toFinset, γ j := by
      apply Subtype.ext
      ext x
      rw [← hF, TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.cycle_apply]
      rw [finsum_eq_sum_of_support_subset (s := hFinI.toFinset) _
        (fun j _ => hFinI.mem_toFinset.mpr trivial)]
      change (∑ j ∈ hFinI.toFinset, F.component j x) =
        ((TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left (k : ℤ)).subtype
          (∑ j ∈ hFinI.toFinset, γ j)) x
      rw [map_sum]
      simp [hγ_coe]
    rw [hα_eq, map_sum]
    exact Finset.sum_eq_zero fun j _ => hγ_zero j
  -- Step 9: Descent to `ChowGroup` and tensoring with `ℚ`.
  let clZ : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ),
      TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ) →+
        AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) :=
    fun X _ _ _ _ k =>
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.lift (clCycle X k) (hRatEquiv X k)
  let cl : ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℕ),
      TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ)) →ₗ[ℚ]
        AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) :=
    fun X _ _ _ _ k =>
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun q => q • (clZ X k).toIntLinearMap
          map_add' := fun q₁ q₂ => by ext a; simp [add_smul]
          map_smul' := fun r q => by ext a; simp [mul_smul] }
  refine ⟨cl, fun X X' _ _ _ _ _ _ _ _ k p _ q a => ⟨?_, ?_⟩⟩
  · -- Proper pushforward on rational Chow groups.
    obtain ⟨α, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective a
    rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
    simp only [cl, clZ, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, AddMonoidHom.coe_toIntLinearMap,
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.lift_cycleClass, one_smul]
    congr 1
    exact hPushforward X X' k p α
  · -- Normalization on a single resolved integral closed subvariety.
    intro X _ _ _ _ V _ _ _ k i _ hDim α hα Y r _ _ _ _ _ hBir
    simp only [cl, clZ, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
      AddHom.coe_mk, AddMonoidHom.coe_toIntLinearMap,
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.lift_cycleClass, one_smul]
    have hpush : ∀ x : X.left,
        ((TauCeti.AlgebraicGeometry.Chow.cyclesPushforward i.left α : AlgebraicCycle X.left ℤ) x : ℚ) •
          pointClass X k x =
        if x = i.left (genericPoint V.left) then pointClass X k (i.left (genericPoint V.left)) else 0 := by
      intro x
      by_cases hx : x = i.left (genericPoint V.left)
      · subst hx
        rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim),
          TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward,
          AlgebraicCycle.map_height_apply_of_isClosedImmersion, hα,
          Function.locallyFinsuppWithin.single_apply]
        simp
      · rw [ite_eq_right_iff.mpr (fun h => (hx h).elim)]
        have h0 : (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward i.left α : AlgebraicCycle X.left ℤ) x = 0 := by
          rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward]
          by_cases hmem : x ∈ Set.range i.left
          · obtain ⟨y, rfl⟩ := hmem
            rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, hα,
              Function.locallyFinsuppWithin.single_apply]
            have hne : y ≠ genericPoint V.left := fun h => hx (congrArg i.left h)
            simp [hne]
          · exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hmem
        simp [h0]
    simp only [clCycle, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [finsum_congr hpush,
      finsum_eq_single (fun x => if x = i.left (genericPoint V.left) then
        pointClass X k (i.left (genericPoint V.left)) else 0) (i.left (genericPoint V.left))
        (fun x hx => ite_eq_right_iff.mpr (fun h => (hx h).elim))]
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), hPointClass_eq X V k i hDim Y r hBir]
    simp only [resolvedCycleCandidate, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_smul, ratFundClass]
    rfl

end HodgeAtoms
