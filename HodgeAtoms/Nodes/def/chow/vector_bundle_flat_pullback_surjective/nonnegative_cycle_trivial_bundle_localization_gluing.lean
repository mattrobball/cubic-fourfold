module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.finite_etale_bundle_trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_gluing_open
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_gluing_diagram

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Glue a lift on the closed part to a lift on the open complement.
For the latter, apply the trivial case on the finite étale cover and push
forward, dividing by the positive degree over the rationals. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle.localization_gluing"]
theorem vectorBundleNonnegativeCycleTrivialBundleLocalizationGluing
    {K : Type u} [Field K]
    (hfree : ∀ (Y : StackOver (Spec (CommRingCat.of K)))
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r E),
      (E.carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))))) →
      let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
      let π : StackOver.Hom V Y := Over.homMk bundle.proj rfl
      ∀ (hV : IsDeligneMumford V.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
        (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left r)
        (d : ℤ) (hd : 0 ≤ d)
        (W : {W : IntegralSubstack.IntegralClosedSubstack V //
          W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
            0 ≤ d + (r : ℤ)}),
          ∃ x : (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
              rationalEquivalenceSubspace K Y hY d),
            FlatPullback K hV hY π hf r hr d x =
              (rationalEquivalenceSubspace K V hV (d + (r : ℤ))).mkQ
                (Finsupp.single W (1 : ℚ)))
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford bundle.total ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hf : IsFlatMorphismDMStacks bundle.proj)
    (hr : IsPureRelativeDimensionDMStacks bundle.proj r)
    (d : ℤ) (hd : 0 ≤ d)
    (W : {W : IntegralSubstack.IntegralClosedSubstack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ //
      W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
        0 ≤ d + (r : ℤ)})
    (Z₀ : ClosedSubstack X.X) (_hZ₀ : Z₀ ≠ ClosedSubstack.top X.X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (bundleZ : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.toStackOver X).X hZ.1 r
      (stackFiniteLocallyFree_pullback (Z₀.inclusionOver X).left E))
    (bundleU : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.openComplement X).1.X hU.1 r
      (stackFiniteLocallyFree_pullback (Z₀.openComplement X).2.left E))
    (triv : FiniteEtaleBundleTrivialization (Z₀.openComplement X).1 r
      (stackFiniteLocallyFree_pullback (Z₀.openComplement X).2.left E))
    (hVZ : IsDeligneMumford bundleZ.total ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩)
    (hfZ : IsFlatMorphismDMStacks bundleZ.proj)
    (hrZ : IsPureRelativeDimensionDMStacks bundleZ.proj r)
    (hVU : IsDeligneMumford bundleU.total ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩)
    (hfU : IsFlatMorphismDMStacks bundleU.proj)
    (hrU : IsPureRelativeDimensionDMStacks bundleU.proj r)
    (gVZ : StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
      ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (eVZ : (gVZ.left ≫ bundle.proj : bundleZ.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      bundleZ.proj ≫ (Z₀.inclusionOver X).left)
    (sqVZ : TwoCartesianSquare bundle.proj (Z₀.inclusionOver X).left)
    (gVU : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
      ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hgVUflat : IsFlatMorphismDMStacks gVU.left)
    (hgVUpure : IsPureRelativeDimensionDMStacks gVU.left 0)
    (eVU : (gVU.left ≫ bundle.proj : bundleU.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      bundleU.proj ≫ (Z₀.openComplement X).2.left)
    (sqVU : TwoCartesianSquare bundle.proj (Z₀.openComplement X).2.left)
    (_hsqVZ : sqVZ.apex = bundleZ.total.toSchPseudofunctor ∧
      HEq sqVZ.fst gVZ.left ∧ HEq sqVZ.snd bundleZ.proj ∧ HEq sqVZ.comm eVZ)
    (_hsqVU : sqVU.apex = bundleU.total.toSchPseudofunctor ∧
      HEq sqVU.fst gVU.left ∧ HEq sqVU.snd bundleU.proj ∧ HEq sqVU.comm eVU)
    (hZcase : let VZ : StackOver (Spec (CommRingCat.of K)) :=
        ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
      let πZ : StackOver.Hom VZ (Z₀.toStackOver X) := Over.homMk bundleZ.proj rfl
      ∀ (hVZ' : IsDeligneMumford VZ.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack VZ ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack VZ)
        (hfZ' : IsFlatMorphismDMStacks πZ.left) (hrZ' : IsPureRelativeDimensionDMStacks πZ.left r)
        (d' : ℤ) (hd' : 0 ≤ d')
        (W' : {W' : IntegralSubstack.IntegralClosedSubstack VZ //
          W'.dimension = WithBot.some (Int.toNat (d' + (r : ℤ)) : ℕ∞) ∧
            0 ≤ d' + (r : ℤ)}),
          ∃ x : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 d' ⧸
              rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d'),
            FlatPullback K hVZ' hZ πZ hfZ' r hrZ' d' x =
              (rationalEquivalenceSubspace K VZ hVZ' (d' + (r : ℤ))).mkQ
                (Finsupp.single W' (1 : ℚ))) :
    ∃ x : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
        rationalEquivalenceSubspace K X hX d),
      FlatPullback K hV hX
          (Over.homMk bundle.proj rfl :
            StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X) hf r hr d x =
        (rationalEquivalenceSubspace K ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV
          (d + (r : ℤ))).mkQ (Finsupp.single W (1 : ℚ)) := by
  obtain ⟨pushZ, restrictX, pushVZ, restrictVU, hsurjX, hexV, hcommZ, hcommU⟩ :=
    vectorBundleNonnegativeCycleTrivialBundleLocalizationGluingDiagram
      X hX r E bundle hV hf hr d Z₀ hZ hU bundleZ bundleU hVZ hfZ hrZ hVU hfU hrU
      gVZ eVZ sqVZ gVU hgVUflat hgVUpure eVU sqVU _hsqVZ _hsqVU
  have hsurjZ : Function.Surjective (FlatPullback K hVZ hZ
      (Over.homMk bundleZ.proj rfl :
        StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
          (Z₀.toStackOver X)) hfZ r hrZ d) := by
    have hgen := fun W' => hZcase hVZ hfZ hrZ d hd W'
    intro b
    obtain ⟨z, rfl⟩ := (rationalEquivalenceSubspace K
      ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ
      (d + (r : ℤ))).mkQ_surjective b
    have hle : Submodule.span ℚ (Set.range fun W' =>
        (rationalEquivalenceSubspace K
          ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ
          (d + (r : ℤ))).mkQ (Finsupp.single W' (1 : ℚ))) ≤
        LinearMap.range (FlatPullback K hVZ hZ
          (Over.homMk bundleZ.proj rfl :
            StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
              (Z₀.toStackOver X)) hfZ r hrZ d) := by
      rw [Submodule.span_le]
      rintro _ ⟨W', rfl⟩
      obtain ⟨x, hx⟩ := hgen W'
      exact LinearMap.mem_range.mpr ⟨x, hx⟩
    have hz : (rationalEquivalenceSubspace K
        ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ
        (d + (r : ℤ))).mkQ z ∈
        Submodule.span ℚ (Set.range fun W' =>
          (rationalEquivalenceSubspace K
            ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ hVZ
            (d + (r : ℤ))).mkQ (Finsupp.single W' (1 : ℚ))) := by
      induction z using Finsupp.induction with
      | zero =>
          rw [map_zero]
          exact zero_mem _
      | single_add a b f _ _ ih =>
          have h1 : Finsupp.single a b = b • Finsupp.single a (1 : ℚ) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [map_add, h1, map_smul]
          exact add_mem (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨a, rfl⟩)) ih
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hle hz)
    exact ⟨x, hx⟩
  have hsurjU : Function.Surjective (FlatPullback K hVU hU
      (Over.homMk bundleU.proj rfl :
        StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
          (Z₀.openComplement X).1) hfU r hrU d) := by
    have hgen := fun W' => vectorBundleNonnegativeCycleTrivialBundleLocalizationGluingOpen
      hfree X Z₀ hU r E bundleU triv hVU hfU hrU d hd W'
    intro b
    obtain ⟨z, rfl⟩ := (rationalEquivalenceSubspace K
      ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU
      (d + (r : ℤ))).mkQ_surjective b
    have hle : Submodule.span ℚ (Set.range fun W' =>
        (rationalEquivalenceSubspace K
          ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU
          (d + (r : ℤ))).mkQ (Finsupp.single W' (1 : ℚ))) ≤
        LinearMap.range (FlatPullback K hVU hU
          (Over.homMk bundleU.proj rfl :
            StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
              (Z₀.openComplement X).1) hfU r hrU d) := by
      rw [Submodule.span_le]
      rintro _ ⟨W', rfl⟩
      obtain ⟨x, hx⟩ := hgen W'
      exact LinearMap.mem_range.mpr ⟨x, hx⟩
    have hz : (rationalEquivalenceSubspace K
        ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU
        (d + (r : ℤ))).mkQ z ∈
        Submodule.span ℚ (Set.range fun W' =>
          (rationalEquivalenceSubspace K
            ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ hVU
            (d + (r : ℤ))).mkQ (Finsupp.single W' (1 : ℚ))) := by
      induction z using Finsupp.induction with
      | zero =>
          rw [map_zero]
          exact zero_mem _
      | single_add a b f _ _ ih =>
          have h1 : Finsupp.single a b = b • Finsupp.single a (1 : ℚ) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [map_add, h1, map_smul]
          exact add_mem (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨a, rfl⟩)) ih
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hle hz)
    exact ⟨x, hx⟩
  have red : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : Type (u + 1)}
      [AddCommGroup A₁] [Module ℚ A₁] [AddCommGroup A₂] [Module ℚ A₂]
      [AddCommGroup A₃] [Module ℚ A₃] [AddCommGroup B₁] [Module ℚ B₁]
      [AddCommGroup B₂] [Module ℚ B₂] [AddCommGroup B₃] [Module ℚ B₃]
      (iA : A₁ →ₗ[ℚ] A₂) (jA : A₂ →ₗ[ℚ] A₃) (iB : B₁ →ₗ[ℚ] B₂) (jB : B₂ →ₗ[ℚ] B₃)
      (f₁ : A₁ →ₗ[ℚ] B₁) (f₂ : A₂ →ₗ[ℚ] B₂) (f₃ : A₃ →ₗ[ℚ] B₃)
      (hTopSurj : Function.Surjective jA)
      (hBottomExact : ∀ y, jB y = 0 → ∃ x, iB x = y)
      (hLeftComm : ∀ x, f₂ (iA x) = iB (f₁ x))
      (hRightComm : ∀ x, f₃ (jA x) = jB (f₂ x))
      (hSurj₁ : Function.Surjective f₁) (hSurj₃ : Function.Surjective f₃),
      Function.Surjective f₂ := by
    intro A₁ A₂ A₃ B₁ B₂ B₃ _ _ _ _ _ _ _ _ _ _ _ _ iA jA iB jB f₁ f₂ f₃ hTopSurj hBottomExact
      hLeftComm hRightComm hSurj₁ hSurj₃ b
    obtain ⟨c, hc⟩ := hSurj₃ (jB b)
    obtain ⟨a, ha⟩ := hTopSurj c
    have hker : jB (b - f₂ a) = 0 := by
      calc
        jB (b - f₂ a) = jB b - jB (f₂ a) := map_sub _ _ _
        _ = f₃ c - f₃ (jA a) := by rw [← hc, ← hRightComm]
        _ = 0 := by rw [ha]; simp
    obtain ⟨b₁, hb₁⟩ := hBottomExact (b - f₂ a) hker
    obtain ⟨a₁, ha₁⟩ := hSurj₁ b₁
    refine ⟨a + iA a₁, ?_⟩
    calc
      f₂ (a + iA a₁) = f₂ a + iB b₁ := by rw [map_add, hLeftComm, ha₁]
      _ = f₂ a + (b - f₂ a) := by rw [← hb₁]
      _ = b := by
        rw [add_comm (f₂ a) (b - f₂ a)]
        exact sub_add_cancel _ _
  have hsurj := red
    pushZ restrictX pushVZ restrictVU
    (FlatPullback K hVZ hZ
      (Over.homMk bundleZ.proj rfl :
        StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
          (Z₀.toStackOver X)) hfZ r hrZ d)
    (FlatPullback K hV hX
      (Over.homMk bundle.proj rfl :
        StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ X) hf r hr d)
    (FlatPullback K hVU hU
      (Over.homMk bundleU.proj rfl :
        StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
          (Z₀.openComplement X).1) hfU r hrU d)
    hsurjX (fun y hy => Set.mem_range.mp ((hexV y).mp hy)) hcommZ hcommU hsurjZ hsurjU
  obtain ⟨x, hx⟩ := hsurj ((rationalEquivalenceSubspace K
    ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ hV (d + (r : ℤ))).mkQ
    (Finsupp.single W (1 : ℚ)))
  exact ⟨x, hx⟩

end HodgeAtoms.Stack
