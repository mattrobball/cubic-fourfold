module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback.flat_pullback_bundleProj

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `α` on the base of a bundle `π : N ⟶ W` pulls back to the pushforward of `c` along
`e : C ⟶ N`, then `c₁ ∩ α` pulls back to the pushforward of `c₁ ∩ c`, for a rank-one module of `W`
and its pullbacks. -/
private theorem bundleClass_firstChern {K : Type u} [Field K]
    {C N W : StackOver (Spec (CommRingCat.of K))} (hC : IsSeparatedDMFiniteType C)
    (hN : IsSeparatedDMFiniteType N) (hW : IsSeparatedDMFiniteType W)
    (e : StackOver.Hom C N) (he : IsProperMorphismDMStacks hC hN e)
    (π : StackOver.Hom N W) (hf : IsFlatMorphismDMStacks π.left) (r : ℕ)
    (hr : IsPureRelativeDimensionDMStacks π.left r)
    (MW : StackFiniteLocallyFreeModule W.X) (MN : StackFiniteLocallyFreeModule N.X)
    (MC : StackFiniteLocallyFreeModule C.X)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf W.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale MW)]
    [hMN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf N.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale MN)]
    [hMC : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf C.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale MC)]
    [hCN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf C.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.left MN))]
    (eN : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback π.left MW) ≅
      stackFiniteLocallyFree_toEtale MN))
    (eC : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.left MN) ≅
      stackFiniteLocallyFree_toEtale MC))
    {n b m l : ℤ} (c : rationalChowGroup C.X n) (α : rationalChowGroup W.X m)
    (h₀ : n = m + (r : ℤ))
    (hα : rationalChowFlatPullback hN hW π hf r hr m α =
      rationalChowReindex h₀ (chowProperPushforward K n hC hN e he c))
    (h₁ : m - 1 = l) (h₂ : b = l + (r : ℤ)) (h₃ : n - 1 = b) :
    rationalChowFlatPullback hN hW π hf r hr l
        (rationalChowReindex h₁
          (firstChernChowOperation W hW (stackFiniteLocallyFree_toEtale MW) m α)) =
      rationalChowReindex h₂ (chowProperPushforward K b hC hN e he
        (rationalChowReindex h₃
          (firstChernChowOperation C hC (stackFiniteLocallyFree_toEtale MC) n c))) := by
  obtain ⟨eC⟩ := eC
  have a₁ : m - 1 + (r : ℤ) = l + (r : ℤ) := by omega
  have a₂ : m + (r : ℤ) - 1 = l + (r : ℤ) := by omega
  have a₃ : n - 1 = m + (r : ℤ) - 1 := by omega
  let P := chowProperPushforward K n hC hN e he c
  let v := firstChernChowOperation C hC (stackFiniteLocallyFree_toEtale MC) n c
  have s₁ := rationalChowFlatPullback_degree_transport hN hW π hf r hr h₁ a₁
    (firstChernChowOperation W hW (stackFiniteLocallyFree_toEtale MW) m α)
  have s₂ := firstChernChowOperation_flatPullback_reindex hN hW π hf r hr MW MN eN a₂ a₁ α
  have s₃ := firstChernChowOperation_reindex N hN (stackFiniteLocallyFree_toEtale MN) h₀ a₃ P
  have s₄ : firstChernChowOperation N hN (stackFiniteLocallyFree_toEtale MN) n P =
      chowProperPushforward K (n - 1) hC hN e he v :=
    (firstChernChowOperation_pushforward_toEtale hC hN e he MN (hB := hMN) (hB' := hCN) n c).trans
      (congrArg (chowProperPushforward K (n - 1) hC hN e he)
        (LinearMap.congr_fun (@firstChernChowOperation_iso K _ C hC _ _ hCN hMC eC n) c))
  have s₅ := rationalChowReindex_properPushforward hC hN e he h₃ v
  calc
    _ = rationalChowReindex a₂ (firstChernChowOperation N hN (stackFiniteLocallyFree_toEtale MN)
          (m + (r : ℤ)) (rationalChowFlatPullback hN hW π hf r hr m α)) := s₁.trans s₂.symm
    _ = rationalChowReindex a₂ (firstChernChowOperation N hN (stackFiniteLocallyFree_toEtale MN)
          (m + (r : ℤ)) (rationalChowReindex h₀ P)) :=
        congrArg (fun z => rationalChowReindex a₂ (firstChernChowOperation N hN
          (stackFiniteLocallyFree_toEtale MN) (m + (r : ℤ)) z)) hα
    _ = rationalChowReindex a₂ (rationalChowReindex a₃
          (chowProperPushforward K (n - 1) hC hN e he v)) :=
        congrArg (rationalChowReindex a₂) (s₃.trans (congrArg (rationalChowReindex a₃) s₄))
    _ = rationalChowReindex h₂ (rationalChowReindex h₃
          (chowProperPushforward K (n - 1) hC hN e he v)) :=
        (rationalChowReindex_trans a₃ a₂ _).trans (rationalChowReindex_trans h₃ h₂ _).symm
    _ = _ := congrArg (rationalChowReindex h₂) s₅

/-- A class on the base of the bundle is determined by its pullback: a class whose pullback is the
pushforward of the specialization of `x` is the virtual pullback of `x`. -/
private theorem normalConeBundleVirtualPullback_eq_of_flatPullback {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z) (a : ℤ)
    (x : rationalChowGroup Z.X a) (β : rationalChowGroup W.X (a - (r : ℤ)))
    (hβ : rationalChowFlatPullback G.bundleFinite hW (bundleProj hW.1 G.bundle) G.bundleFlat r
        G.bundleDim (a - (r : ℤ)) β =
      rationalChowReindex (Int.sub_add_cancel a (r : ℤ)).symm
        (chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper
          (stackDeformationSpecialization G.deformation hZ G.deformationFinite G.parameterFlat
            G.openFlat G.openDim a x))) :
    normalConeBundleVirtualPullback G hZ a x = β :=
  (congrArg (rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite G.bundleFlat
    G.bundleDim (a - (r : ℤ))) hβ).symm.trans
    (rationalChowZeroSectionGysin_rationalChowFlatPullback W hW r E G.bundle G.bundleFinite
      G.bundleFlat G.bundleDim (a - (r : ℤ)) β)

/-- On the cone, the pullback of a module of `Z` through the bundle over `W` is its pullback through
the deformation space. -/
private theorem cone_module_iso {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (L : StackFiniteLocallyFreeModule Z.X) :
    Nonempty ((stackFiniteLocallyFree_pullback G.embed.left
        (stackFiniteLocallyFree_pullback (bundleProj hW.1 G.bundle).left
          (stackFiniteLocallyFree_pullback w.left L))).carrier ≅
      (stackFiniteLocallyFree_pullback
        (G.deformation.zero.inclusionOver G.deformation.total).left
        (stackFiniteLocallyFree_pullback G.deformation.projection.left L)).carrier) := by
  obtain ⟨σ⟩ := G.overCentre
  obtain ⟨τ⟩ := G.deformation.zeroProjection_comm
  obtain ⟨e₁⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso G.embed.left
    (bundleProj hW.1 G.bundle).left G.deformation.zeroProjection.left σ
    (stackFiniteLocallyFree_pullback w.left L)
  obtain ⟨e₂⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
    G.deformation.zeroProjection.left w.left
    ((G.deformation.zero.inclusionOver G.deformation.total).left.vcomp
      G.deformation.projection.left) τ L
  exact ⟨e₁ ≪≫ e₂ ≪≫ (stackFiniteLocallyFree_pullbackCompIso _ _ L).symm⟩

/-- The virtual pullback given by an embedding of the normal cone in a bundle commutes with the
first Chern operation of a rank-one module `L` on the ambient stack. -/
theorem normalConeBundleVirtualPullback_firstChern {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z)
    (L : StackFiniteLocallyFreeModule Z.X)
    (hL : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (L.pullback x).rank s = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    [hLW : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf W.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback w.left L))]
    (b : ℤ) (x : rationalChowGroup Z.X (b + 1)) :
    normalConeBundleVirtualPullback G hZ b
        (rationalChowReindex (by omega : b + 1 - 1 = b)
          (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale L) (b + 1) x)) =
      rationalChowReindex (by omega : b + 1 - (r : ℤ) - 1 = b - (r : ℤ))
        (firstChernChowOperation W hW
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback w.left L))
          (b + 1 - (r : ℤ)) (normalConeBundleVirtualPullback G hZ (b + 1) x)) := by
  let D := G.deformation
  let N := bundleTotalSpace hW.1 G.bundle
  let C := D.zero.toStackOver D.total
  let LW : StackFiniteLocallyFreeModule W.X := stackFiniteLocallyFree_pullback w.left L
  let LN : StackFiniteLocallyFreeModule N.X :=
    stackFiniteLocallyFree_pullback (bundleProj hW.1 G.bundle).left LW
  let LD : StackFiniteLocallyFreeModule D.total.X :=
    stackFiniteLocallyFree_pullback D.projection.left L
  let LC : StackFiniteLocallyFreeModule C.X :=
    stackFiniteLocallyFree_pullback (D.zero.inclusionOver D.total).left LD
  let LE : StackFiniteLocallyFreeModule C.X := stackFiniteLocallyFree_pullback G.embed.left LN
  have hN1 : ∀ (x : N.X.toSchPseudofunctor.CoGrothendieck) (s : x.base),
      (LN.pullback x).rank s = 1 := fun x s =>
    hL ((Pseudofunctor.CoGrothendieck.map w.left).obj
      ((Pseudofunctor.CoGrothendieck.map (bundleProj hW.1 G.bundle).left).obj x)) s
  have hC1 : ∀ (x : C.X.toSchPseudofunctor.CoGrothendieck) (s : x.base),
      (LC.pullback x).rank s = 1 := fun x s =>
    hL ((Pseudofunctor.CoGrothendieck.map D.projection.left).obj
      ((Pseudofunctor.CoGrothendieck.map (D.zero.inclusionOver D.total).left).obj x)) s
  have hE1 : ∀ (x : C.X.toSchPseudofunctor.CoGrothendieck) (s : x.base),
      (LE.pullback x).rank s = 1 := fun x s =>
    hN1 ((Pseudofunctor.CoGrothendieck.map G.embed.left).obj x) s
  have hLN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf N.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale LN) :=
    etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale LN)
      (stackFiniteLocallyFree_toEtale_hasRank G.bundleFinite.1 LN 1 hN1)
  have hLC : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf C.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale LC) :=
    etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale LC)
      (stackFiniteLocallyFree_toEtale_hasRank G.coneFinite.1 LC 1 hC1)
  have hLE : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf C.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale LE) :=
    etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale LE)
      (stackFiniteLocallyFree_toEtale_hasRank G.coneFinite.1 LE 1 hE1)
  have eC : Nonempty (stackFiniteLocallyFree_toEtale LE ≅ stackFiniteLocallyFree_toEtale LC) :=
    (cone_module_iso G L).elim fun e => stackFiniteLocallyFree_toEtale_nonempty_iso e
  have h₃ : b + 1 - 1 = b := by omega
  have h₁ : b + 1 - (r : ℤ) - 1 = b - (r : ℤ) := by omega
  refine normalConeBundleVirtualPullback_eq_of_flatPullback G hZ b _ _ ?_
  refine (bundleClass_firstChern G.coneFinite G.bundleFinite hW G.embed G.embedProper
    (bundleProj hW.1 G.bundle) G.bundleFlat r G.bundleDim LW LN LC ⟨Iso.refl _⟩ eC
    (stackDeformationSpecialization D hZ G.deformationFinite G.parameterFlat G.openFlat G.openDim
      (b + 1) x) (normalConeBundleVirtualPullback G hZ (b + 1) x)
    (Int.sub_add_cancel (b + 1) (r : ℤ)).symm
    (flatPullback_normalConeBundleVirtualPullback G hZ (b + 1) x) h₁
    (Int.sub_add_cancel b (r : ℤ)).symm h₃).trans ?_
  exact congrArg (fun z => rationalChowReindex (Int.sub_add_cancel b (r : ℤ)).symm
    (chowProperPushforward k b G.coneFinite G.bundleFinite G.embed G.embedProper z))
    (stackDeformationSpecialization_firstChern D hZ G.deformationFinite G.coneFinite
      G.parameterFlat G.openFlat G.openDim L hL (hBC := hLC) b x).symm

end HodgeAtoms.Stack
