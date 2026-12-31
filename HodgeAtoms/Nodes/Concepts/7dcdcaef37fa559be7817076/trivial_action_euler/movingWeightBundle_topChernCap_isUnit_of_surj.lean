module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.tensor_torusCharacterLine_topChernCap_isUnit
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.pullback_chernClass_isNilpotent
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For an affine equivariant DM stack `X` and a moving weight bundle built from nonzero
characters and constant-rank bundles whose positive-degree pulled-back localized equivariant
Chern caps are nilpotent, the top Chern cap of the moving weight bundle is invertible after
character localization. -/
theorem movingWeightBundle_topChernCap_isUnit_of_nilpotent
    {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X Z)
    (characters : List (Fin r →₀ ℤ))
    (hmoving : ∀ χ ∈ characters, χ ≠ 0)
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule Z)
    (rank : {χ // χ ∈ characters} → ℕ)
    (hrank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ)
    (hnil : ∀ χ, ∀ j ∈ Finset.Icc 1 (rank χ),
      IsNilpotent (localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback p (bundle χ)) j)) :
    IsUnit (localizedEquivariantChernCap X
      (movingWeightBundle X p characters bundle) (characters.attach.map rank).sum) := by
  let piece : {χ // χ ∈ characters} →
      StackFiniteLocallyFreeModule (stackActionQuotient
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X :=
    fun χ => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (bundle χ))
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
            (-χ.val))))
  let L := characters.attach.map fun χ => (piece χ, rank χ)
  have hfst : L.map Prod.fst = characters.attach.map piece := by
    simp only [L, List.map_map, Function.comp_def]
  have hsnd : L.map Prod.snd = characters.attach.map rank := by
    simp only [L, List.map_map, Function.comp_def]
  have hLrank : ∀ q ∈ L, ∀ x, ∀ t : x.base, (q.1.pullback x).rank t = q.2 := by
    intro q hq x t
    simp only [L, List.mem_map, List.mem_attach, true_and] at hq
    obtain ⟨χ, rfl⟩ := hq
    apply stackFiniteLocallyFree_tensor_rank_one
    · intro y s
      exact stackFiniteLocallyFree_pullback_rank p (bundle χ) (rank χ) (hrank χ) y s
    · intro y s
      exact stackFiniteLocallyFree_pullback_rank _ _ 1
        (fun z w => torusCharacterLine_rank _ z w) y s
  rw [movingWeightBundle_eq]
  change IsUnit (localizedEquivariantChernCap X
    ((characters.attach.map piece).foldr stackFiniteLocallyFree_biprod
      (stackFiniteLocallyFree_zero _))
    (characters.attach.map rank).sum)
  rw [← hfst, ← hsnd, localizedTopChernCap_foldr_biprod X L hLrank]
  have hfold : ∀ l : List (Module.End (Localization (equivariantChowDenominators.{u} r))
      (LocalizedEquivariantChow X)),
      (∀ a ∈ l, IsUnit a) → IsUnit (l.foldr (· * ·) 1) := by
    intro l hl
    induction l with
    | nil => exact isUnit_one
    | cons a l ih =>
      simp only [List.foldr_cons]
      exact IsUnit.mul (hl a List.mem_cons_self)
        (ih (fun b hb => hl b (List.mem_cons_of_mem a hb)))
  apply hfold
  intro a ha
  simp only [L, List.mem_map, List.mem_attach, true_and] at ha
  obtain ⟨_, ⟨χ, rfl⟩, rfl⟩ := ha
  have hne : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
      (-χ.val) ≠ 0 := by
    intro hzero
    rw [Finsupp.embDomain_eq_mapDomain] at hzero
    have hval : Finsupp.mapDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
          (-χ.val) =
        Finsupp.mapDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) 0 := by
      rw [hzero]; simp
    have hneg : -χ.val = 0 := Finsupp.mapDomain_injective
      (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)).injective hval
    exact hmoving χ.val χ.prop (neg_eq_zero.mp hneg)
  exact tensor_torusCharacterLine_topChernCap_isUnit X
    (stackFiniteLocallyFree_pullback p (bundle χ)) (rank χ)
    (fun y s => stackFiniteLocallyFree_pullback_rank p (bundle χ) (rank χ) (hrank χ) y s)
    (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-χ.val))
    hne (hnil χ)

/-- Conditional assembly of `movingBundle_topChernCap_isUnit`: for a split torus acting
trivially on a separated finite-type DM stack `F` over `k`, the top Chern cap of any moving
weight bundle on `[F/T]` is invertible after character localization, assuming
hyperplane-complement flat pullback surjectivity on products with projective space over `k`. -/
theorem movingWeightBundle_topChernCap_isUnit_of_surj
    {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    (characters : List (Fin r →₀ ℤ))
    (hmoving : ∀ χ ∈ characters, χ ≠ 0)
    (bundle : {χ // χ ∈ characters} →
      StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (rank : {χ // χ ∈ characters} → ℕ)
    (hrank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ)
    (hsurj : ∀ (Y : StackOver (Spec (CommRingCat.of k)))
      (hY : IsSeparatedDMFiniteType Y) (n : ℕ),
      projProductHyperplanePullbackSurj k Y hY n) :
    IsUnit (localizedEquivariantChernCap
      (⟨F, trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val, hF⟩ :
        AffineEquivariantDMStack k r)
      (movingWeightBundle
        (⟨F, trivialCoherentAction
            (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val, hF⟩ :
          AffineEquivariantDMStack k r)
        (trivialActionQuotientProjection
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F desc hdesc).left
        characters bundle)
      (characters.attach.map rank).sum) :=
  movingWeightBundle_topChernCap_isUnit_of_nilpotent
    (⟨F, trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val, hF⟩ :
      AffineEquivariantDMStack k r)
    (trivialActionQuotientProjection
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F desc hdesc).left
    characters hmoving bundle rank hrank
    (fun χ j hj => pullback_chernClass_isNilpotent F hF hdesc (bundle χ) (rank χ) (hrank χ)
      j (Finset.mem_Icc.mp hj).1 hsurj)

end HodgeAtoms.Stack
