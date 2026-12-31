module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_common_refinement_same_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_etale_generic_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_atlas_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sober
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.UniformMulAction

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Lower bound for the dimension of a flat inverse-image component over a field. -/
@[blueprint "dm_stack_flat_pullback_dimension_ge"]
theorem flat_pullback_dimension_ge
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z) :
    WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ≤ Z.dimension := by
  classical
  have hknn : Int.toNat (k + (n : ℤ)) = Int.toNat k + n := by
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have h : Int.toNat (k + (n : ℤ)) = Int.toNat k + Int.toNat (n : ℤ) :=
      Int.toNat_add hk hn0
    rwa [Int.toNat_natCast] at h
  -- Step 1: Étale surjective atlas `t : T ⟶ V` and base-change étale surjective atlas
  -- `p : U ⟶ X ×_Y T`, giving a flat pure-relative-dimension morphism `g : U ⟶ T` over `Spec K`.
  obtain ⟨T, t, htE, htS⟩ := V.etaleAtlas_exists
  have hVprops := closedSubstack_inherits_stack_properties Y V
  obtain ⟨hVdm, _hVsep, hVft⟩ := hVprops
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  obtain ⟨_, A0, _hqc, hlft0⟩ := hVft
  let AT : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := T
      map := t
      isSmooth := hEtaleToSmooth t htE
      isSurjective := htS }
  let sT : T ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver Y).str ((t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have hlftT : LocallyOfFiniteType sT :=
    finite_type_atlas_lft_transfer _ hVdm.isAlgebraicStack A0 AT hlft0
  have hTnoeth : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  have hTdim : topologicalKrullDim T = V.dimension := V.dimension_eq_atlas T t htE htS
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
    t.vcomp (V.W.inclusionOver Y).left
  obtain ⟨⟨U, p, hpE, hpS⟩, hPureAll⟩ := hn T tY
  let g : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))
  have hPure : TauCeti.AlgebraicGeometry.PureRelativeDimension n g := hPureAll U p hpE hpS
  have hFlat : Flat g := hf T tY U p hpE hpS
  obtain ⟨A0X, _hAqc, hlftA0X⟩ := hX.2.2.exists_atlas
  have hXlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X :=
    ⟨hX.2.2.isAlgebraicStack, A0X, hlftA0X⟩
  let W : StackOver T :=
    ⟨twoFibreProductStack f.left tY, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY⟩
  have hWlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack W := by
    simpa [W] using
      (stackBaseChange_locallyOfFiniteType f hXlft hY.1.isAlgebraicStack tY)
  let AU : SmoothAtlas W.X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := hEtaleToSmooth p hpE
      isSurjective := hpS }
  have hlftW : LocallyOfFiniteType (W.atlasStr AU) :=
    (finite_type_atlas_criterion W hWlft.1).1.mpr hWlft AU
  have hWstr_eq : W.atlasStr AU = g := by
    have hg_eq : yoneda.map g = homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)) :=
      yoneda.map_preimage _
    have h := congrArg (fun τ : yoneda.obj U ⟶ yoneda.obj T => (τ.app (op U)) (𝟙 U)) hg_eq
    change 𝟙 U ≫ g = W.atlasStr AU at h
    rw [Category.id_comp] at h
    exact h.symm
  have hlftg : LocallyOfFiniteType g := hWstr_eq ▸ hlftW
  let sU : U ⟶ Spec (CommRingCat.of K) := g ≫ sT
  have hlftU : LocallyOfFiniteType sU := inferInstance
  -- Step 2: Compose `p` into an étale surjective atlas `q : U ⟶ X ×_Y V`, pull back `Z`,
  -- and pick a generic point `a ∈ genericPoints U` lying over `Z`'s generic point.
  obtain ⟨q, hqE, hqS⟩ := flatPullbackAtlasComp f V t htE htS p hpE hpS
  obtain ⟨B_Z, i, hi, _hBred, q_Z, hqZE, hqZS, _hqEq, _hpb, hgeneric⟩ :=
    closed_substack_etale_pullback f V Z hZ.1 U q hqE hqS
  obtain ⟨a, ha_gen, T', t', x', hgen', heq'⟩ :=
    atlas_generic_point hX hY f V Z hZ U q hqE hqS
  obtain ⟨a₀, ha₀⟩ := hgeneric a ⟨T', t', x', hgen', heq'⟩
  -- Step 3: `Order.height a ≤ Z.dimension`, and `Order.height a = Order.height (g a) + n`.
  have hEmb : Topology.IsClosedEmbedding i.base :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i
  have ha_le_Z : (Order.height a : WithBot ℕ∞) ≤ Z.dimension := by
    rw [← ha₀, hEmb.height_apply_eq_height, ← Z.dimension_eq_atlas B_Z q_Z hqZE hqZS]
    exact TauCeti.height_le_topologicalKrullDim a₀
  have hmax : ∀ a' : U, g a' = g a → a' ⤳ a → a' = a :=
    fun a' _ h => TauCeti.mem_genericPoints_iff.mp ha_gen a' h
  have hheightA : Order.height a = Order.height (g a) + (n : ℕ∞) := by
    let : T.Over (Spec (.of K)) := ⟨sT⟩
    let : U.Over (Spec (.of K)) := ⟨sU⟩
    have : LocallyOfFiniteType (T ↘ Spec (.of K)) := hlftT
    have : LocallyOfFiniteType (U ↘ Spec (.of K)) := hlftU
    have : g.IsOver (Spec (.of K)) := ⟨rfl⟩
    exact HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K g n a hmax
  -- Step 4: Since `g` is flat, `g a ∈ genericPoints T`.
  have hga_gen : g a ∈ genericPoints T := by
    rw [TauCeti.mem_genericPoints_iff]
    intro y' hy'
    obtain ⟨a', ha'a, ha'g⟩ := Flat.generalizingMap g hy'
    rw [← ha'g, TauCeti.mem_genericPoints_iff.mp ha_gen a' ha'a]
  -- Step 5: Every generic point of `T` has the same height (using `V.irreducible` and
  -- common étale refinements), so `Order.height (g a) = topologicalKrullDim T = V.dimension`.
  have hopen_of_gen : ∀ y ∈ genericPoints T,
      ∃ O : Set T, IsOpen O ∧ y ∈ O ∧ ∀ u ∈ O, y ⤳ u := by
    intro y hy
    obtain ⟨idx, y₀, hy₀⟩ := T.affineCover.exists_eq y
    let W₀ : Scheme.{u} := T.affineCover.X idx
    let j₀ : W₀ ⟶ T := T.affineCover.f idx
    have hW₀_noeth : IsLocallyNoetherian W₀ := LocallyOfFiniteType.isLocallyNoetherian j₀
    have : IsNoetherianRing Γ(W₀, ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W₀⟩
    have hW₀_space : TopologicalSpace.NoetherianSpace W₀ := noetherianSpace_of_isAffine
    have hy₀_gen : y₀ ∈ genericPoints W₀ := by
      rw [TauCeti.mem_genericPoints_iff]
      intro w hw
      have hjw : j₀ w = y :=
        TauCeti.mem_genericPoints_iff.mp hy (j₀ w) (hy₀ ▸ hw.map j₀.continuous)
      exact j₀.isOpenEmbedding.injective (hjw.trans hy₀.symm)
    let bad : Set (Set W₀) := {C ∈ irreducibleComponents W₀ | y₀ ∉ C}
    have hbad_fin : bad.Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
    let F : Set W₀ := ⋃ C ∈ bad, C
    have hF_closed : IsClosed F :=
      hbad_fin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
    let O₀ : Set W₀ := Fᶜ
    have hO₀_open : IsOpen O₀ := hF_closed.isOpen_compl
    have hy₀_O₀ : y₀ ∈ O₀ := by
      intro hmem
      simp only [F, Set.mem_iUnion] at hmem
      obtain ⟨C, hCbad, hy₀C⟩ := hmem
      exact hCbad.2 hy₀C
    refine ⟨j₀ '' O₀, j₀.isOpenEmbedding.isOpenMap O₀ hO₀_open, ⟨y₀, hy₀_O₀, hy₀⟩, ?_⟩
    rintro _ ⟨w, hwO₀, rfl⟩
    have hw_comp : w ∈ irreducibleComponent w := mem_irreducibleComponent
    have hCw_mem : irreducibleComponent w ∈ irreducibleComponents W₀ :=
      irreducibleComponent_mem_irreducibleComponents w
    have hy₀_in_Cw : y₀ ∈ irreducibleComponent w := by
      by_contra hnot
      exact hwO₀ (Set.mem_biUnion ⟨hCw_mem, hnot⟩ hw_comp)
    have hcl_sub : closure ({y₀} : Set W₀) ⊆ irreducibleComponent w :=
      closure_minimal (Set.singleton_subset_iff.mpr hy₀_in_Cw) isClosed_irreducibleComponent
    have hcl_eq : closure ({y₀} : Set W₀) = irreducibleComponent w :=
      hy₀_gen.eq_of_subset hCw_mem.1 hcl_sub
    have hy₀_w : y₀ ⤳ w := by
      rw [specializes_iff_mem_closure, hcl_eq]
      exact hw_comp
    exact hy₀ ▸ hy₀_w.map j₀.continuous
  have hheight_eq_gen : ∀ y₁ ∈ genericPoints T, ∀ y₂ ∈ genericPoints T,
      Order.height y₁ = Order.height y₂ := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨O₁, hO₁_open, hy₁_O₁, hO₁_spec⟩ := hopen_of_gen y₁ hy₁
    obtain ⟨O₂, hO₂_open, hy₂_O₂, hO₂_spec⟩ := hopen_of_gen y₂ hy₂
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    have : IrreducibleSpace (StackPoints V.W.toStack) := V.irreducible
    have ht_open : IsOpenMap (StackPoints.ofScheme t) :=
      smoothAtlas_pointOfScheme_isOpenMap V.W.toStack AT
    have h1_open : IsOpen (StackPoints.ofScheme t '' O₁) := ht_open O₁ hO₁_open
    have h2_open : IsOpen (StackPoints.ofScheme t '' O₂) := ht_open O₂ hO₂_open
    have h1_ne : (StackPoints.ofScheme t '' O₁).Nonempty := ⟨_, y₁, hy₁_O₁, rfl⟩
    have h2_ne : (StackPoints.ofScheme t '' O₂).Nonempty := ⟨_, y₂, hy₂_O₂, rfl⟩
    obtain ⟨_, -, ⟨u₁, hu₁_O₁, rfl⟩, ⟨u₂, hu₂_O₂, hu_eq⟩⟩ :=
      (IrreducibleSpace.isIrreducible_univ _).isPreirreducible _ _ h1_open h2_open
        (h1_ne.mono (Set.subset_inter (Set.subset_univ _) le_rfl))
        (h2_ne.mono (Set.subset_inter (Set.subset_univ _) le_rfl))
    obtain ⟨C, _hCnoeth, p₁, p₂, c₀, hp₁, hp₂, hp₁_c₀, hp₂_c₀⟩ :=
      inverseImageAtlasCommonRefinementOfSamePoint (P := V.W.toStack)
        T hTnoeth t htE u₁ T hTnoeth t htE u₂ hu_eq.symm
    have : Etale p₁ := hp₁
    have : Etale p₂ := hp₂
    have hy₁_u₁ : y₁ ⤳ p₁ c₀ := hp₁_c₀.symm ▸ hO₁_spec u₁ hu₁_O₁
    obtain ⟨c, hcc₀, hp₁c⟩ := Flat.generalizingMap p₁ hy₁_u₁
    have hc_gen : c ∈ genericPoints C :=
      schemeEtaleGenericPointLift hTnoeth p₁ hp₁ hy₁ hp₁c
    have hp₂c_u₂ : p₂ c ⤳ u₂ := hp₂_c₀ ▸ hcc₀.map p₂.continuous
    have hp₂c_O₂ : p₂ c ∈ O₂ := hp₂c_u₂.mem_open hO₂_open hu₂_O₂
    have hy₂_p₂c : y₂ ⤳ p₂ c := hO₂_spec (p₂ c) hp₂c_O₂
    obtain ⟨c', hc'c, hp₂c'⟩ := Flat.generalizingMap p₂ hy₂_p₂c
    have hc'_eq : c' = c := TauCeti.mem_genericPoints_iff.mp hc_gen c' hc'c
    have hp₂c : p₂ c = y₂ := hc'_eq ▸ hp₂c'
    have hheight_etale : ∀ (u : C ⟶ T), Etale u → Order.height c = Order.height (u c) := by
      intro u hu
      have : Etale u := hu
      have : LocallyQuasiFinite u := inferInstance
      have : LocallyOfFiniteType u := inferInstance
      have : TauCeti.AlgebraicGeometry.PureRelativeDimension 0 u :=
        TauCeti.AlgebraicGeometry.PureRelativeDimension.of_locallyQuasiFinite u
      let : T.Over (Spec (.of K)) := ⟨sT⟩
      let : C.Over (Spec (.of K)) := ⟨u ≫ sT⟩
      have : LocallyOfFiniteType (T ↘ Spec (.of K)) := hlftT
      have : LocallyOfFiniteType (C ↘ Spec (.of K)) := by
        change LocallyOfFiniteType (u ≫ sT)
        infer_instance
      have : u.IsOver (Spec (.of K)) := ⟨rfl⟩
      have h := HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K u 0 c
        (fun c'' _ hspec => TauCeti.mem_genericPoints_iff.mp hc_gen c'' hspec)
      simpa using h
    rw [← hp₁c, ← hp₂c, ← hheight_etale p₁ hp₁, hheight_etale p₂ hp₂]
  have hTdim_le : topologicalKrullDim T ≤ (Order.height (g a) : WithBot ℕ∞) := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_height T]
    refine iSup_le fun z => ?_
    obtain ⟨idx, z₀, hz₀⟩ := T.affineCover.exists_eq z
    let W₀ : Scheme.{u} := T.affineCover.X idx
    let j₀ : W₀ ⟶ T := T.affineCover.f idx
    have hW₀_noeth : IsLocallyNoetherian W₀ := LocallyOfFiniteType.isLocallyNoetherian j₀
    have : IsNoetherianRing Γ(W₀, ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W₀⟩
    have hC_mem : irreducibleComponent z₀ ∈ irreducibleComponents W₀ :=
      irreducibleComponent_mem_irreducibleComponents z₀
    obtain ⟨η₀, hη₀⟩ := QuasiSober.sober hC_mem.1
      (isClosed_of_mem_irreducibleComponents _ hC_mem)
    have hη₀_gen : η₀ ∈ genericPoints W₀ := by
      change closure ({η₀} : Set W₀) ∈ irreducibleComponents W₀
      rw [hη₀]
      exact hC_mem
    have hjη_gen : j₀ η₀ ∈ genericPoints T := by
      rw [TauCeti.mem_genericPoints_iff]
      intro w hw
      have hopen : IsOpen (Set.range j₀) := j₀.isOpenEmbedding.isOpen_range
      obtain ⟨w₀, rfl⟩ := hw.mem_open hopen ⟨η₀, rfl⟩
      have hw₀ : w₀ ⤳ η₀ := j₀.isOpenEmbedding.isInducing.specializes_iff.mp hw
      rw [TauCeti.mem_genericPoints_iff.mp hη₀_gen w₀ hw₀]
    have hspec : j₀ η₀ ⤳ z := by
      rw [← hz₀]
      exact (hη₀.specializes mem_irreducibleComponent).map j₀.continuous
    have hle : Order.height z ≤ Order.height (j₀ η₀) :=
      Order.height_mono hspec
    rw [hheight_eq_gen (j₀ η₀) hjη_gen (g a) hga_gen] at hle
    exact WithBot.coe_le_coe.mpr hle
  have hheightY : Order.height (g a) = (Int.toNat k : ℕ∞) := by
    have heq : (Order.height (g a) : WithBot ℕ∞) = WithBot.some (Int.toNat k : ℕ∞) := by
      rw [← hV, ← hTdim]
      exact le_antisymm (TauCeti.height_le_topologicalKrullDim (g a)) hTdim_le
    exact WithBot.coe_injective heq
  -- Step 6: Conclude `k + n = height (g a) + n = height a ≤ Z.dimension`.
  have heq : (Order.height a : WithBot ℕ∞) =
      WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) := by
    have h1 : Order.height a = ((Int.toNat k + n : ℕ) : ℕ∞) := by
      rw [hheightA, hheightY]
      push_cast
      rfl
    rw [h1, hknn]
  rw [heq] at ha_le_Z
  exact ha_le_Z

end HodgeAtoms.Stack
