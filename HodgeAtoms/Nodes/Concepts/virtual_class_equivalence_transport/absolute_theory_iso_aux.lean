module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
public import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.homology_neg_one
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Pretriangulated Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The chart comparison of a transitivity construction respects the transport of its
absolute presentation across the factorisation equality: up to the `eqToHom` of the
transport equality it is the same change-of-base map. Proved by cases on the
factorisation equality, which collapses the transport to `rfl`. -/
theorem chartComparison_transport
    {B : Scheme.{0}} {X C : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hB : IsAlgebraicStack (schemeStack B))
    {f : StackInGroupoids.Hom X (schemeStack B)} {g : StackInGroupoids.Hom X C}
    (h : StackInGroupoids.Hom C (schemeStack B)) (hf : f = g.vcomp h)
    (R : RelativePerfectObstructionTheory g hX hC) (P : RelativeDmCotangentPresentation f)
    (T : StackCotangentTransitivityForComposite g h hX hC hB R.presentation (hf ▸ P))
    (d : (hf ▸ P : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hB =
      P.cotangentObject hX hB) :
    ∃ a cb, eqToHom d ≫
        relativeDmCotangentChangeBaseMap h a cb hX hC hB =
      relativeDmCotangentChangeBaseMap h _ T.chartComparison hX hC hB := by
  cases hf
  refine ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h), T.chartComparison, ?_⟩
  have hd : d = rfl := Subsingleton.elim _ _
  subst hd
  simp only [eqToHom_refl, Category.id_comp]

/-- Transport the absolute arrow between different bases and different moduli
stacks. Only the cotangent comparisons must be invertible, not the stack maps. -/
theorem exists_stableMapAbsoluteObstructionTheory_baseChange_iso
    {B B' : Scheme.{0}} {X C X' C' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hB : IsAlgebraicStack (schemeStack B))
    (hX' : IsDeligneMumford X') (hC' : IsAlgebraicStack C') (hB' : IsAlgebraicStack (schemeStack B'))
    (f : StackInGroupoids.Hom X (schemeStack B)) (f' : StackInGroupoids.Hom X' (schemeStack B'))
    (g₁ : StackInGroupoids.Hom X C) (g₂ : StackInGroupoids.Hom X' C')
    (h : StackInGroupoids.Hom C (schemeStack B)) (h' : StackInGroupoids.Hom C' (schemeStack B'))
    (hSm : IsSmoothOver ⟨C', h'⟩)
    (hf₁ : f = g₁.vcomp h) (hf₂ : f' = g₂.vcomp h')
    (τ : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom C' C)
    (j : StackInGroupoids.Hom (schemeStack B') (schemeStack B))
    (e : (τ ≫ g₁ : St X' ⟶ St C) ≅ g₂ ≫ i)
    (t : (τ ≫ f : St X' ⟶ St (schemeStack B)) ≅ f' ≫ j)
    (R₁ : RelativePerfectObstructionTheory g₁ hX hC)
    (R₂ : RelativePerfectObstructionTheory g₂ hX' hC')
    (compat : R₁.IsBaseChangeCompatible R₂ τ i e)
    (P₁ : RelativeDmCotangentPresentation f) (P₂ : RelativeDmCotangentPresentation f')
    (T₁ : StackCotangentTransitivityForComposite g₁ h hX hC hB R₁.presentation (hf₁ ▸ P₁))
    (T₂ : StackCotangentTransitivityForComposite g₂ h' hX' hC' hB' R₂.presentation (hf₂ ▸ P₂))
    (A₁ : StableMapAbsoluteObstructionTheory g₁ h f hf₁ hX hC hB R₁ P₁ T₁)
    (A₂ : StableMapAbsoluteObstructionTheory g₂ h' f' hf₂ hX' hC' hB' R₂ P₂ T₂)
    (hamp₁ : ∀ k : ℤ, k ≠ 0 → k ≠ -1 → IsZero ((DerivedCategory.homologyFunctor _ k).obj
      ((dmStackDerivedPullback τ hX hX').obj A₁.homotopyFiber.fiber)))
    (hamp₂ : ∀ k : ℤ, k ≠ 0 → k ≠ -1 →
      IsZero ((DerivedCategory.homologyFunctor _ k).obj A₂.homotopyFiber.fiber))
    (d₁ : (hf₁ ▸ P₁ : RelativeDmCotangentPresentation (g₁.vcomp h)).cotangentObject hX hB =
      P₁.cotangentObject hX hB)
    (d₂ : (hf₂ ▸ P₂ : RelativeDmCotangentPresentation (g₂.vcomp h')).cotangentObject hX' hB' =
      P₂.cotangentObject hX' hB')
    (hsquare : ∀ (a₁ : 𝟙 (St X) ≫ f ≅ g₁ ≫ h) (a₂ : 𝟙 (St X') ≫ f' ≅ g₂ ≫ h')
      (c₁ : RelativeDmCotangentPresentationMap P₁ R₁.presentation (𝟙 (St X)) h a₁)
      (c₂ : RelativeDmCotangentPresentationMap P₂ R₂.presentation (𝟙 (St X')) h' a₂),
      (dmStackDerivedPullback τ hX hX').map
          (relativeDmCotangentChangeBaseMap h a₁ c₁ hX hC hB) ≫
          (RelativeDmCotangentDescent hX hX' hC hC' g₁ g₂ τ i e R₁.presentation R₂.presentation).val =
        (RelativeDmCotangentDescent hX hX' hB hB' f f' τ j t P₁ P₂).val ≫
          relativeDmCotangentChangeBaseMap h' a₂ c₂ hX' hC' hB')
    (hchart₁ : ∃ a₁ cb₁, eqToHom d₁ ≫
        relativeDmCotangentChangeBaseMap h a₁ cb₁ hX hC hB =
      relativeDmCotangentChangeBaseMap h _ T₁.chartComparison hX hC hB)
    (hchart₂ : ∃ a₂ cb₂, eqToHom d₂ ≫
        relativeDmCotangentChangeBaseMap h' a₂ cb₂ hX' hC' hB' =
      relativeDmCotangentChangeBaseMap h' _ T₂.chartComparison hX' hC' hB')
    (hIsoE : IsIso (RelativeDmCotangentDescent hX hX' hC hC' g₁ g₂ τ i e
        R₁.presentation R₂.presentation).val)
    (hIsoT : IsIso (RelativeDmCotangentDescent hX hX' hB hB' f f' τ j
        t P₁ P₂).val) :
    ∃ θ : (dmStackDerivedPullback τ hX hX').obj A₁.homotopyFiber.fiber ≅ A₂.homotopyFiber.fiber,
      θ.hom ≫ A₂.morphism ≫ eqToHom d₂ =
        (dmStackDerivedPullback τ hX hX').map (A₁.morphism ≫ eqToHom d₁) ≫
          (RelativeDmCotangentDescent hX hX' hB hB' f f' τ j t P₁ P₂).val := by
  classical
  obtain ⟨hSTcomm, hSTtri⟩ := (dmStackDerivedPullback_isTriangulated_isLE τ hX hX').1
  letI := hSTcomm
  letI := hSTtri
  obtain ⟨a₁, cb₁, hc₁⟩ := hchart₁
  obtain ⟨a₂, cb₂, hc₂⟩ := hchart₂
  haveI := hIsoE
  haveI := hIsoT
  obtain ⟨eE, hcomp⟩ := compat
  let dp := dmStackDerivedPullback τ hX hX'
  let eDescent := RelativeDmCotangentDescent hX hX' hC hC' g₁ g₂ τ i e R₁.presentation R₂.presentation
  let tDescent := RelativeDmCotangentDescent hX hX' hB hB' f f' τ j t P₁ P₂
  let i₁ := dp.map A₁.homotopyFiber.inclusion
  let i₂ := A₂.homotopyFiber.inclusion
  let r₁ := dp.map R₁.morphism
  let r₂ := R₂.morphism
  let t₁ := dp.map T₁.transitivity
  let t₂ := T₂.transitivity
  let o₁ := dp.map A₁.homotopyFiber.out ≫ (dp.commShiftIso 1).hom.app A₁.homotopyFiber.fiber
  let o₂ := A₂.homotopyFiber.out
  let φ₁ := dp.map A₁.morphism
  let φ₂ := A₂.morphism
  let c₁ := dp.map (relativeDmCotangentChangeBaseMap h _ T₁.chartComparison hX hC hB)
  let c₂ := relativeDmCotangentChangeBaseMap h' _ T₂.chartComparison hX' hC' hB'
  let eL : dp.obj ((hf₁ ▸ P₁ : RelativeDmCotangentPresentation (g₁.vcomp h)).cotangentObject hX hB) ≅
      (hf₂ ▸ P₂ : RelativeDmCotangentPresentation (g₂.vcomp h')).cotangentObject hX' hB' :=
    (asIso (dp.map (eqToHom d₁))).trans
      ((asIso tDescent.val).trans (eqToIso d₂.symm))
  let eR : dp.obj (R₁.presentation.cotangentObject hX hC) ≅ R₂.presentation.cotangentObject hX' hC' :=
    asIso eDescent.val
  have hT₁ : Triangle.mk i₁ (r₁ ≫ t₁) o₁ ∈
      distTriang (DerivedCategory (DifferentialStackModules X')) := by
    have h1 := dp.map_distinguished _ A₁.homotopyFiber.distinguished
    rw [Functor.mapTriangle_obj] at h1
    simp only [Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃, Triangle.mk_obj₁,
      Functor.map_comp] at h1
    exact h1
  have hT₂ : Triangle.mk i₂ (r₂ ≫ t₂) o₂ ∈
      distTriang (DerivedCategory (DifferentialStackModules X')) :=
    A₂.homotopyFiber.distinguished
  have hS₂ : Triangle.mk t₂ T₂.middle T₂.boundary ∈
      distTriang (DerivedCategory (DifferentialStackModules X')) :=
    T₂.distinguished
  have hb₂ := T₂.boundary_eq
  have hφ₁c : φ₁ ≫ c₁ = i₁ ≫ r₁ := by
    show dp.map A₁.morphism ≫ dp.map (relativeDmCotangentChangeBaseMap h _ T₁.chartComparison
      hX hC hB) = _
    rw [← Functor.map_comp, A₁.comm_changeBase, Functor.map_comp]
  have hφ₂c : φ₂ ≫ c₂ = i₂ ≫ r₂ := A₂.comm_changeBase
  have hφ₂o : o₂ ≫ (shiftFunctor (DerivedCategory (DifferentialStackModules X')) (1 : ℤ)).map φ₂ =
      T₂.middle := A₂.comm_out
  have hK₂ : IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj T₂.pullback) := by
    rw [T₂.pullback_eq]
    exact smoothRelativeCotangentPullbackToDm_homologyNegOne_isZero g₂ h' hX' hC' hB' hSm
      R₂.presentation _ _ _ T₂.atlasLift
  have hP2 : IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj (T₂.pullback⟦(1 : ℤ)⟧)) := by
    let eShift := ((DerivedCategory.homologyFunctor _ 0).shiftIso (1 : ℤ) (-2) (-1) (by omega)).app
      T₂.pullback
    have he1 : ((DerivedCategory.homologyFunctor _ 0).shift (-2)).obj (T₂.pullback⟦(1 : ℤ)⟧) =
        (DerivedCategory.homologyFunctor _ (-2)).obj (T₂.pullback⟦(1 : ℤ)⟧) := by
      rw [DerivedCategory.shift_homologyFunctor]
    have he2 : ((DerivedCategory.homologyFunctor _ 0).shift (-1)).obj T₂.pullback =
        (DerivedCategory.homologyFunctor _ (-1)).obj T₂.pullback := by
      rw [DerivedCategory.shift_homologyFunctor]
    exact IsZero.of_iso hK₂ ((eqToIso he1.symm).trans (eShift.trans (eqToIso he2)))
  have hL₁ : ((hf₁ ▸ P₁ : RelativeDmCotangentPresentation (g₁.vcomp h)).cotangentObject hX hB).IsLE 0 :=
    d₁ ▸ relativeDmCotangent_isLE P₁ hX hB
  -- Shift-of-a-vanishing-homology helper for the change-of-base cotangent objects.
  have shiftIsZero : ∀ (m : ℤ) (Y : DerivedCategory (DifferentialStackModules X)),
      IsZero ((DerivedCategory.homologyFunctor _ m).obj Y) →
      IsZero ((DerivedCategory.homologyFunctor _ (m - 1)).obj (Y⟦(1 : ℤ)⟧)) := by
    intro m Y h
    let eShift := ((DerivedCategory.homologyFunctor _ 0).shiftIso (1 : ℤ) (m - 1) m
      (by omega)).app Y
    have he1 : ((DerivedCategory.homologyFunctor _ 0).shift (m - 1)).obj (Y⟦(1 : ℤ)⟧) =
        (DerivedCategory.homologyFunctor _ (m - 1)).obj (Y⟦(1 : ℤ)⟧) := by
      rw [DerivedCategory.shift_homologyFunctor]
    have he2 : ((DerivedCategory.homologyFunctor _ 0).shift m).obj Y =
        (DerivedCategory.homologyFunctor _ m).obj Y := by
      rw [DerivedCategory.shift_homologyFunctor]
    exact IsZero.of_iso h ((eqToIso he1.symm).trans (eShift.trans (eqToIso he2)))
  have hE : (DerivedCategory.Q.obj R₁.resolution).IsLE 0 := by
    haveI := R₁.boundedAbove
    rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff]
    intro i hi
    apply HomologicalComplex.ExactAt.of_isZero
    exact R₁.resolution.isZero_of_isStrictlyLE 0 i hi
  have hA : (R₁.presentation.cotangentObject hX hC).IsLE 0 :=
    relativeDmCotangent_isLE R₁.presentation hX hC
  have hC'LE : (((hf₁ ▸ P₁ : RelativeDmCotangentPresentation (g₁.vcomp h)).cotangentObject
      hX hB)⟦(1 : ℤ)⟧).IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro j hj
    have hL1 := (DerivedCategory.isLE_iff _ 0).1 hL₁ (j + 1) (by omega)
    have h := shiftIsZero (j + 1) _ hL1
    rwa [show j + 1 - 1 = j by omega] at h
  have hB₀ : (T₁.pullback⟦(1 : ℤ)⟧).IsLE 0 :=
    CategoryTheory.Triangulated.TStructure.isLE₂
      DerivedCategory.TStructure.t (Triangle.mk T₁.transitivity T₁.middle T₁.boundary)
      T₁.distinguished 0 hA hC'LE
  let T_f := Triangle.mk A₁.homotopyFiber.inclusion
    (R₁.morphism ≫ T₁.transitivity) A₁.homotopyFiber.out
  have hTf : T_f ∈ distTriang (DerivedCategory (DifferentialStackModules X)) :=
    A₁.homotopyFiber.distinguished
  -- The input-side bound `A₁.homotopyFiber.fiber.IsLE 0`, from the two long exact sequences.
  have hK : A₁.homotopyFiber.fiber.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro k hk
    have hEk : IsZero ((DerivedCategory.homologyFunctor _ k).obj
        (DerivedCategory.Q.obj R₁.resolution)) :=
      (DerivedCategory.isLE_iff _ 0).1 hE k hk
    by_cases hk1 : k = 1
    · subst hk1
      have hC'0 : IsZero ((DerivedCategory.homologyFunctor _ 0).obj
          (((hf₁ ▸ P₁ : RelativeDmCotangentPresentation (g₁.vcomp h)).cotangentObject
            hX hB)⟦(1 : ℤ)⟧)) :=
        shiftIsZero 1 _ ((DerivedCategory.isLE_iff _ 0).1 hL₁ 1 (by omega))
      have hmid0 : (DerivedCategory.homologyFunctor _ 0).map T₁.middle = 0 :=
        hC'0.eq_zero_of_tgt _
      have hepiT : Epi ((DerivedCategory.homologyFunctor _ 0).map T₁.transitivity) :=
        (DerivedCategory.HomologySequence.exact₂ (Triangle.mk T₁.transitivity T₁.middle
          T₁.boundary) T₁.distinguished 0).epi_f_iff.mpr hmid0
      have hsurj : Epi ((DerivedCategory.homologyFunctor _ 0).map
          (R₁.morphism ≫ T₁.transitivity)) := by
        rw [Functor.map_comp]
        haveI := R₁.isoH0
        haveI := hepiT
        infer_instance
      have hδ : DerivedCategory.HomologySequence.δ T_f 0 1 (by omega) = 0 :=
        (DerivedCategory.HomologySequence.exact₃ T_f hTf 0 1 (by omega)).epi_f_iff.mp hsurj
      haveI hmono : Mono ((DerivedCategory.homologyFunctor _ 1).map
          A₁.homotopyFiber.inclusion) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
          T_f hTf 0 1 (by omega)).mpr hδ
      have hE1 : IsZero ((DerivedCategory.homologyFunctor _ 1).obj
          (DerivedCategory.Q.obj R₁.resolution)) :=
        (DerivedCategory.isLE_iff _ 0).1 hE 1 (by omega)
      exact IsZero.of_mono
        ((DerivedCategory.homologyFunctor _ 1).map A₁.homotopyFiber.inclusion) hE1
    · have hkge : 2 ≤ k := by omega
      have hB0k : IsZero ((DerivedCategory.homologyFunctor _ (k - 1)).obj
          (T₁.pullback⟦(1 : ℤ)⟧)) :=
        (DerivedCategory.isLE_iff _ 0).1 hB₀ (k - 1) (by omega)
      have hδ : DerivedCategory.HomologySequence.δ T_f (k - 1) k (by omega) = 0 :=
        hB0k.eq_zero_of_src _
      haveI hmono : Mono ((DerivedCategory.homologyFunctor _ k).map
          A₁.homotopyFiber.inclusion) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T_f hTf (k - 1) k
          (by omega)).mpr hδ
      exact IsZero.of_mono
        ((DerivedCategory.homologyFunctor _ k).map A₁.homotopyFiber.inclusion) hEk
  have hIso₁ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₁) :=
    (dmStackDerivedPullback_homology_iso_epi τ hX hX' A₁.morphism hK hL₁ A₁.isoH0
      A₁.epiHMinus1).1
  have hIso₂ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₂) := A₂.isoH0
  have heLhom : eL.hom = dp.map (eqToHom d₁) ≫ tDescent.val ≫ eqToHom d₂.symm := by
    dsimp only [eL]
    simp only [Iso.trans_hom, asIso_hom, eqToIso.hom]
  have hsquaref := hsquare a₁ a₂ cb₁ cb₂
  have heq_id : ∀ {a b : DerivedCategory (DifferentialStackModules X')} (p : a = b),
      eqToHom p.symm ≫ eqToHom p = 𝟙 b := by
    intro a b p
    cases p
    simp [eqToHom_refl]
  have hc₂' : eqToHom d₂.symm ≫ c₂ = relativeDmCotangentChangeBaseMap h' a₂ cb₂ hX' hC' hB' := by
    show eqToHom d₂.symm ≫ relativeDmCotangentChangeBaseMap h'
        _ T₂.chartComparison hX' hC' hB' =
      relativeDmCotangentChangeBaseMap h' a₂ cb₂ hX' hC' hB'
    rw [← hc₂, ← Category.assoc, heq_id, Category.id_comp]
  have hc : c₁ ≫ eR.hom = eL.hom ≫ c₂ := by
    have step : dp.map (eqToHom d₁ ≫ relativeDmCotangentChangeBaseMap h a₁ cb₁ hX hC hB) ≫
          eDescent.val
        = dp.map (eqToHom d₁) ≫ tDescent.val ≫ relativeDmCotangentChangeBaseMap h' a₂ cb₂ hX' hC' hB' := by
      rw [Functor.map_comp, Category.assoc, hsquaref]
    rw [heLhom]
    show dp.map (relativeDmCotangentChangeBaseMap h _ T₁.chartComparison hX hC hB) ≫
        eDescent.val = (dp.map (eqToHom d₁) ≫ tDescent.val ≫ eqToHom d₂.symm) ≫ c₂
    rw [← hc₁, step, ← hc₂']
    simp only [Category.assoc]
  -- The comparison between the two transitivity triangles after derived pullback:
  -- the derived pullback of the first transitivity triangle is distinguished, so the
  -- commutative square of its rotated morphism with the raw rotated transitivity triangle
  -- extends to a morphism of triangles. The three comparison maps are the shifted
  -- versions of the descent isomorphisms `eL` and `eDescent`.
  obtain ⟨κ, hκE⟩ : ∃ κ : dp.obj
      ((shiftFunctor (DerivedCategory (DifferentialStackModules X)) (1 : ℤ)).obj T₁.pullback) ≅
      ((shiftFunctor (DerivedCategory (DifferentialStackModules X')) (1 : ℤ)).obj T₂.pullback),
      dp.map T₁.transitivity ≫ κ.hom = eDescent.val ≫ T₂.transitivity := by
    have hSdp : (dp.mapTriangle.obj (Triangle.mk T₁.transitivity T₁.middle T₁.boundary)).rotate ∈
        distTriang (DerivedCategory (DifferentialStackModules X')) := by
      have h1 := dp.map_distinguished _ T₁.distinguished
      rw [Functor.mapTriangle_obj] at h1
      simp only [Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃, Triangle.mk_obj₁,
        Triangle.mk_obj₂, Triangle.mk_obj₃] at h1
      exact Pretriangulated.rot_of_distTriang _ h1
    have hSraw : (Triangle.mk T₂.transitivity T₂.middle T₂.boundary).rotate ∈
        distTriang (DerivedCategory (DifferentialStackModules X')) :=
      Pretriangulated.rot_of_distTriang _ T₂.distinguished
    have hbIso : IsIso ((dp.commShiftIso 1).hom.app _ ≫
        (shiftFunctor _ (1 : ℤ)).map eL.hom) := inferInstance
    have hcIso : IsIso ((shiftFunctor _ (1 : ℤ)).map eDescent.val) := by
      haveI := hIsoE
      infer_instance
    have key : dp.map (relativeDmCotangentChangeBaseMap h _ T₁.chartComparison hX hC hB) ≫
        eDescent.val =
        eL.hom ≫ relativeDmCotangentChangeBaseMap h' _ T₂.chartComparison hX' hC' hB' := by
      rw [← hc₁, ← hc₂, Functor.map_comp, Category.assoc, hsquaref, heLhom]
      rw [show (dp.map (eqToHom d₁) ≫ tDescent.val ≫ eqToHom d₂.symm) ≫
            (eqToHom d₂ ≫ relativeDmCotangentChangeBaseMap h' a₂ cb₂ hX' hC' hB') =
          dp.map (eqToHom d₁) ≫ tDescent.val ≫
            ((eqToHom d₂.symm ≫ eqToHom d₂) ≫
              relativeDmCotangentChangeBaseMap h' a₂ cb₂ hX' hC' hB') from by
        simp only [Category.assoc]]
      rw [heq_id, Category.id_comp]
    have comm : ((dp.mapTriangle.obj (Triangle.mk T₁.transitivity T₁.middle T₁.boundary)).rotate).mor₂ ≫
          (shiftFunctor _ (1 : ℤ)).map eDescent.val =
        ((dp.commShiftIso 1).hom.app _ ≫ (shiftFunctor _ (1 : ℤ)).map eL.hom) ≫
          ((Triangle.mk T₂.transitivity T₂.middle T₂.boundary).rotate).mor₂ := by
      simp only [Triangle.rotate_mor₂, Functor.mapTriangle_obj, Triangle.mk_mor₃,
        Triangle.mk_obj₁, T₁.boundary_eq, T₂.boundary_eq, Functor.map_neg,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_inj]
      rw [dp.commShiftIso_hom_naturality _ 1]
      simp only [Category.assoc]
      congr 1
      rw [← Functor.map_comp, key, Functor.map_comp]
    obtain ⟨a, hcomm₁, hcomm₃⟩ :=
      Pretriangulated.complete_distinguished_triangle_morphism₁ _ _ hSdp hSraw
        ((dp.commShiftIso 1).hom.app _ ≫ (shiftFunctor _ (1 : ℤ)).map eL.hom)
        ((shiftFunctor _ (1 : ℤ)).map eDescent.val) comm
    have haIso : IsIso a := by
      let Ψ : ((dp.mapTriangle.obj (Triangle.mk T₁.transitivity T₁.middle T₁.boundary)).rotate) ⟶
          ((Triangle.mk T₂.transitivity T₂.middle T₂.boundary).rotate) :=
        { hom₁ := a
          hom₂ := (dp.commShiftIso 1).hom.app _ ≫ (shiftFunctor _ (1 : ℤ)).map eL.hom
          hom₃ := (shiftFunctor _ (1 : ℤ)).map eDescent.val
          comm₁ := hcomm₁
          comm₂ := comm
          comm₃ := hcomm₃ }
      exact Pretriangulated.isIso₁_of_isIso₂₃ Ψ hSdp hSraw hbIso hcIso
    refine ⟨asIso a, ?_⟩
    have ht3 : dp.map T₁.transitivity ≫ a = eDescent.val ≫ T₂.transitivity := by
      have h := hcomm₃
      simp only [Triangle.rotate_mor₃, Triangle.mk_mor₃, Functor.mapTriangle_obj,
        Triangle.mk_mor₁, Preadditive.neg_comp, Preadditive.comp_neg, neg_inj,
        ← Functor.map_comp] at h
      exact (shiftFunctor _ (1 : ℤ)).map_injective h
    simpa only [asIso_hom] using ht3
  have hr : r₁ ≫ eR.hom = eE.hom ≫ r₂ := hcomp.symm
  have ht : t₁ ≫ κ.hom = eR.hom ≫ t₂ := hκE
  obtain ⟨θ, hθφ, _⟩ :=
    derivedCategory_homotopyFiber_iso_of_transitivity hT₁ hT₂ hS₂ hb₂ hφ₁c hφ₂c hφ₂o
      hIso₁ hIso₂ eE κ eR eL hr ht hc hP2 hamp₁ hamp₂
  refine ⟨θ, ?_⟩
  have heL : eL.hom ≫ eqToHom d₂ = dp.map (eqToHom d₁) ≫ tDescent.val := by
    rw [heLhom, Category.assoc, Category.assoc, heq_id, Category.comp_id]
  have h1 : θ.hom ≫ A₂.morphism = φ₁ ≫ eL.hom := hθφ
  show θ.hom ≫ A₂.morphism ≫ eqToHom d₂ = dp.map (A₁.morphism ≫ eqToHom d₁) ≫ tDescent.val
  rw [← Category.assoc, h1, Category.assoc, heL, ← Category.assoc,
    show φ₁ = dp.map A₁.morphism from rfl, ← Functor.map_comp]

/-- The absolute theories correspond when the relative ones do, with the change-of-base
square and the two descent isomorphisms taken as hypotheses. -/
theorem exists_stableMapAbsoluteObstructionTheory_flat_iso_aux
    {B : Scheme.{0}} {X C : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hB : IsAlgebraicStack (schemeStack B))
    (f : StackInGroupoids.Hom X (schemeStack B)) (g₁ g₂ : StackInGroupoids.Hom X C)
    (h : StackInGroupoids.Hom C (schemeStack B)) (hSm : IsSmoothOver ⟨C, h⟩)
    (hf₁ : f = g₁.vcomp h) (hf₂ : f = g₂.vcomp h)
    (τ : StackInGroupoids.Hom X X) (_hτ : τ.IsFiberwiseEquiv)
    (i : StackInGroupoids.Hom C C) (_hiE : i.IsFiberwiseEquiv)
    (hi : (i ≫ h : St C ⟶ St (schemeStack B)) ≅ h)
    (e : (τ ≫ g₁ : St X ⟶ St C) ≅ g₂ ≫ i)
    (t : (τ ≫ f : St X ⟶ St (schemeStack B)) ≅ f ≫ 𝟙 (St (schemeStack B)))
    (R₁ : RelativePerfectObstructionTheory g₁ hX hC)
    (R₂ : RelativePerfectObstructionTheory g₂ hX hC)
    (compat : R₁.IsBaseChangeCompatible R₂ τ i e)
    (P₁ P₂ : RelativeDmCotangentPresentation f)
    (T₁ : StackCotangentTransitivityForComposite g₁ h hX hC hB R₁.presentation (hf₁ ▸ P₁))
    (T₂ : StackCotangentTransitivityForComposite g₂ h hX hC hB R₂.presentation (hf₂ ▸ P₂))
    (A₁ : StableMapAbsoluteObstructionTheory g₁ h f hf₁ hX hC hB R₁ P₁ T₁)
    (A₂ : StableMapAbsoluteObstructionTheory g₂ h f hf₂ hX hC hB R₂ P₂ T₂)
    (hamp₁ : ∀ k : ℤ, k ≠ 0 → k ≠ -1 → IsZero ((DerivedCategory.homologyFunctor _ k).obj
      ((dmStackDerivedPullback τ hX hX).obj A₁.homotopyFiber.fiber)))
    (hamp₂ : ∀ k : ℤ, k ≠ 0 → k ≠ -1 →
      IsZero ((DerivedCategory.homologyFunctor _ k).obj A₂.homotopyFiber.fiber))
    (d₁ : (hf₁ ▸ P₁ : RelativeDmCotangentPresentation (g₁.vcomp h)).cotangentObject hX hB =
      P₁.cotangentObject hX hB)
    (d₂ : (hf₂ ▸ P₂ : RelativeDmCotangentPresentation (g₂.vcomp h)).cotangentObject hX hB =
      P₂.cotangentObject hX hB)
    (hsquare : ∀ {B : Scheme.{0}} {X C : StackInGroupoids.{0}}
      (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C)
      (hB : IsAlgebraicStack (schemeStack B))
      (f₁ f₂ : St X ⟶ St (schemeStack B)) (g₁ g₂ : St X ⟶ St C)
      (h : St C ⟶ St (schemeStack B))
      (a₁ : 𝟙 (St X) ≫ f₁ ≅ g₁ ≫ h) (a₂ : 𝟙 (St X) ≫ f₂ ≅ g₂ ≫ h)
      (τ : St X ⟶ St X) (i : St C ⟶ St C) (_hi : i ≫ h ≅ h)
      (e : τ ≫ g₁ ≅ g₂ ≫ i) (t : τ ≫ f₁ ≅ f₂ ≫ 𝟙 (St (schemeStack B)))
      (F₁ : RelativeDmCotangentPresentation f₁) (F₂ : RelativeDmCotangentPresentation f₂)
      (G₁ : RelativeDmCotangentPresentation g₁) (G₂ : RelativeDmCotangentPresentation g₂)
      (c₁ : RelativeDmCotangentPresentationMap F₁ G₁ (𝟙 (St X)) h a₁)
      (c₂ : RelativeDmCotangentPresentationMap F₂ G₂ (𝟙 (St X)) h a₂),
      (dmStackDerivedPullback τ hX hX).map
          (relativeDmCotangentChangeBaseMap h a₁ c₁ hX hC hB) ≫
          (RelativeDmCotangentDescent hX hX hC hC g₁ g₂ τ i e G₁ G₂).val =
        (RelativeDmCotangentDescent hX hX hB hB f₁ f₂ τ (𝟙 (St (schemeStack B))) t F₁ F₂).val ≫
          relativeDmCotangentChangeBaseMap h a₂ c₂ hX hC hB)
    (hchart₁ : ∃ a₁ cb₁, eqToHom d₁ ≫
        relativeDmCotangentChangeBaseMap h a₁ cb₁ hX hC hB =
      relativeDmCotangentChangeBaseMap h _ T₁.chartComparison hX hC hB)
    (hchart₂ : ∃ a₂ cb₂, eqToHom d₂ ≫
        relativeDmCotangentChangeBaseMap h a₂ cb₂ hX hC hB =
      relativeDmCotangentChangeBaseMap h _ T₂.chartComparison hX hC hB)
    (hIsoE : IsIso (RelativeDmCotangentDescent hX hX hC hC g₁ g₂ τ i e
        R₁.presentation R₂.presentation).val)
    (hIsoT : IsIso (RelativeDmCotangentDescent hX hX hB hB f f τ (𝟙 (St (schemeStack B)))
        t P₁ P₂).val) :
    ∃ θ : (dmStackDerivedPullback τ hX hX).obj A₁.homotopyFiber.fiber ≅ A₂.homotopyFiber.fiber,
      θ.hom ≫ A₂.morphism ≫ eqToHom d₂ =
        (dmStackDerivedPullback τ hX hX).map (A₁.morphism ≫ eqToHom d₁) ≫
          (RelativeDmCotangentDescent hX hX hB hB f f τ (𝟙 (St (schemeStack B))) t P₁ P₂).val := by
  exact exists_stableMapAbsoluteObstructionTheory_baseChange_iso
    hX hC hB hX hC hB f f g₁ g₂ h h hSm hf₁ hf₂ τ i (𝟙 (St (schemeStack B))) e t
    R₁ R₂ compat P₁ P₂ T₁ T₂ A₁ A₂ hamp₁ hamp₂ d₁ d₂
    (fun a₁ a₂ => hsquare hX hC hB f f g₁ g₂ h a₁ a₂ τ i hi e t P₁ P₂
      R₁.presentation R₂.presentation) hchart₁ hchart₂ hIsoE hIsoT

end HodgeAtoms.Stack
