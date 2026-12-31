module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given a stack morphism `k : Y ⟶ Q` whose point map is open, a closed subset `C ⊆ |Q|`, a
closed substack `V ⊆ Y` whose field points are `k⁻¹(C)`, a nonempty open subset `A ⊆ |V|`
saturated under `k ∘ V.pointsMap`, and a closed substack `T_Z ⊆ V` supported on `Aᶜ`, the
complement `Z = C \ k(V.pointsMap(A))` is a proper closed subset of `C` whose preimage in `|V|`
coincides with the support of `T_Z`. -/
theorem exists_proper_closed_quotient_of_saturated_open {S : Scheme.{u}}
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (hk_open : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k))
    (V : ClosedSubstack Y.X) (T_Z : ClosedSubstack (V.toStackOver Y).X)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C)
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (A : Set (dmFiniteTypeProperStacks.points V.toStack))
    (hA_open : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.toStack) A)
    (hA_ne : A.Nonempty)
    (hA_sat : ∀ p₁ p₂ : dmFiniteTypeProperStacks.points V.toStack,
      stackPointsMap k (V.pointsMap p₁) = stackPointsMap k (V.pointsMap p₂) → (p₁ ∈ A ↔ p₂ ∈ A))
    (hTZ_A : ∀ a : StackFieldPoint (V.toStackOver Y).X.toSchPseudofunctor,
      T_Z.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ A) :
    let Z : Set (dmFiniteTypeProperStacks.points Q.X) :=
      C \ (stackPointsMap k '' (V.pointsMap '' A))
    @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) Z ∧ Z ⊂ C ∧
      ∀ a : StackFieldPoint (V.toStackOver Y).X.toSchPseudofunctor,
        T_Z.objects.prop ⟨op a.S⟩ a.x ↔
          stackPointsMap k (V.pointsMap (show dmFiniteTypeProperStacks.points V.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈ Z := by
  intro Z
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q.X) :=
    dmFiniteTypeProperStacks.pointsTopology Q.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.toStack
  -- Every point of `V` maps into `C`, and every point of `k⁻¹(C)` lies in `Set.range V.pointsMap`.
  have hV_mem_C : ∀ p : dmFiniteTypeProperStacks.points V.toStack,
      stackPointsMap k (V.pointsMap p) ∈ C := by
    refine Quot.ind fun a => ?_
    rw [ClosedSubstack.pointsMap_mk V a.S a.isSpecOfField a.x]
    exact (hV ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
  have hV_range : ∀ y : dmFiniteTypeProperStacks.points Y.X,
      stackPointsMap k y ∈ C → ∃ p : dmFiniteTypeProperStacks.points V.toStack, V.pointsMap p = y := by
    refine Quot.ind fun a hy => ?_
    have hmem : V.objects.prop ⟨op a.S⟩ a.x := (hV a).mpr hy
    refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, ?_⟩
    exact ClosedSubstack.pointsMap_mk V a.S a.isSpecOfField ⟨a.x, hmem⟩
  -- Since `V.pointsMap` is an embedding, `A = V.pointsMap ⁻¹' O` for an open `O ⊆ |Y|`.
  have hemb : Topology.IsEmbedding V.pointsMap := ClosedSubstack.pointsMap_embedding V
  obtain ⟨O, hO_open, hO_pre⟩ := hemb.isInducing.isOpen_iff.mp hA_open
  have himg_eq : stackPointsMap k '' (V.pointsMap '' A) = (stackPointsMap k '' O) ∩ C := by
    ext q
    constructor
    · rintro ⟨_, ⟨p, hpA, rfl⟩, rfl⟩
      have hpO : V.pointsMap p ∈ O := by
        rw [← hO_pre] at hpA
        exact hpA
      exact ⟨⟨V.pointsMap p, hpO, rfl⟩, hV_mem_C p⟩
    · rintro ⟨⟨y, hyO, rfl⟩, hyC⟩
      obtain ⟨p, rfl⟩ := hV_range y hyC
      have hpA : p ∈ A := by
        rw [← hO_pre]
        exact hyO
      exact ⟨V.pointsMap p, ⟨p, hpA, rfl⟩, rfl⟩
  -- Hence `Z = C ∩ (k '' O)ᶜ` is closed in `|Q|`.
  have hZ_closed : IsClosed Z := by
    have hZeq : Z = C ∩ (stackPointsMap k '' O)ᶜ := by
      ext q
      simp only [Z, himg_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [hZeq]
    exact hC.inter (hk_open O hO_open).isClosed_compl
  -- `Z ⊂ C` because `A` is nonempty.
  have hZ_ssub : Z ⊂ C := by
    refine ⟨Set.sdiff_subset, fun hsub => ?_⟩
    obtain ⟨p₀, hp₀A⟩ := hA_ne
    have hqC : stackPointsMap k (V.pointsMap p₀) ∈ C := hV_mem_C p₀
    have hqZ : stackPointsMap k (V.pointsMap p₀) ∈ Z := hsub hqC
    exact hqZ.2 ⟨V.pointsMap p₀, ⟨p₀, hp₀A, rfl⟩, rfl⟩
  -- By saturation of `A`, the support of `T_Z` equals `(k ∘ V.pointsMap)⁻¹(Z)`.
  have hTZ : ∀ a : StackFieldPoint (V.toStackOver Y).X.toSchPseudofunctor,
      T_Z.objects.prop ⟨op a.S⟩ a.x ↔
        stackPointsMap k (V.pointsMap (show dmFiniteTypeProperStacks.points V.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈ Z := by
    intro a
    rw [hTZ_A a]
    let pa : dmFiniteTypeProperStacks.points V.toStack := Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩
    constructor
    · intro hnotA
      refine ⟨hV_mem_C pa, ?_⟩
      rintro ⟨_, ⟨p, hpA, rfl⟩, heq⟩
      exact hnotA ((hA_sat p pa heq).mp hpA)
    · intro hmemZ hpA
      exact hmemZ.2 ⟨V.pointsMap pa, ⟨pa, hpA, rfl⟩, rfl⟩
  exact ⟨hZ_closed, hZ_ssub, hTZ⟩

/-- Any big-site trivialization `(jQ^* L).carrier ≅ (stackFiniteLocallyFree_unit U).carrier`
produces a natural section of `L` along `jQ` that is nonzero at every field-valued object of `U`. -/
theorem unitSection_of_pullback_iso_unit {U Q : StackInGroupoids.{u}}
    (jQ : StackInGroupoids.Hom U Q) (L : StackFiniteLocallyFreeModule Q)
    (e : (stackFiniteLocallyFree_pullback jQ L).carrier ≅
      (stackFiniteLocallyFree_unit U).carrier) :
    ∃ s : ∀ u : U.toSchPseudofunctor.CoGrothendieck,
        L.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map jQ).obj u)),
      (∀ {u₁ u₂ : U.toSchPseudofunctor.CoGrothendieck} (b : u₁ ⟶ u₂),
        L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map jQ).map b).op (s u₂) = s u₁) ∧
      (∀ (K : Type u) [Field K]
        (x : U.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        s ⟨Spec (CommRingCat.of K), x⟩ ≠ 0) := by
  obtain ⟨eUnit⟩ := stackFiniteLocallyFree_unit_carrierIso U
  let e' := e ≪≫ eUnit
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf U.toSchPseudofunctor U.isGroupoid)
  let s : ∀ u : U.toSchPseudofunctor.CoGrothendieck,
      L.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map jQ).obj u)) :=
    fun u => e'.inv.val.app (op u) (1 : R.obj.obj (op u))
  refine ⟨s, ?_, ?_⟩
  · intro u₁ u₂ b
    have hnat := congrArg (fun f => f (1 : R.obj.obj (op u₂))) (e'.inv.val.naturality b.op).symm
    change L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map jQ).map b).op
        (e'.inv.val.app (op u₂) (1 : R.obj.obj (op u₂))) =
      e'.inv.val.app (op u₁) (R.obj.map b.op (1 : R.obj.obj (op u₂))) at hnat
    have h1 : R.obj.map b.op (1 : R.obj.obj (op u₂)) = (1 : R.obj.obj (op u₁)) :=
      map_one (R.obj.map b.op).hom
    rw [hnat, h1]
  · intro K _ x hzero
    let uK : U.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of K), x⟩
    have hcancel : e'.hom.val.app (op uK) (e'.inv.val.app (op uK) (1 : R.obj.obj (op uK))) =
        (1 : R.obj.obj (op uK)) :=
      congrArg (fun α => α.val.app (op uK) (1 : R.obj.obj (op uK))) e'.inv_hom_id
    have h0 : (1 : R.obj.obj (op uK)) = 0 := by
      rw [← hcancel, show e'.inv.val.app (op uK) (1 : R.obj.obj (op uK)) = 0 from hzero]
      exact map_zero (e'.hom.val.app (op uK)).hom
    have hK0 : (1 : K) = 0 := by
      have h0' : (1 : Scheme.Γ.obj (op (Spec (CommRingCat.of K)))) = 0 := h0
      have hΓ := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom h0'
      exact (RingHom.map_one _).symm.trans (hΓ.trans (RingHom.map_zero _))
    exact one_ne_zero hK0

/-- Full Step 4 wrapper for generic equivariant line trivialization: given a representable smooth
surjective morphism `k : Y ⟶ Q` whose point map is open, a closed subset `C ⊆ |Q|`, a closed
substack `V ⊆ Y` supported on `k⁻¹(C)`, a nonempty open saturated subset `A ⊆ |V|`, a closed
substack `T_Z ⊆ V` supported on `Aᶜ` with open complement `U_V = V \ T_Z`, and a rank-one module
`L` on `Q` carrying a natural, `Q`-vertical-arrow-invariant, nowhere-vanishing section on `U_V`,
there exists a proper closed subset `Z ⊂ C` such that `L` pulls back to a trivial line on every
integral closed substack `W` of every test `g : X ⟶ Q` mapping into `C \ Z`. -/
theorem exists_closed_trivializing_integral_tests_of_saturated_open_section {S : Scheme.{u}}
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (hks : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hku : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (hk_open : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k))
    (V : ClosedSubstack Y.X) (T_Z : ClosedSubstack (V.toStackOver Y).X)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C)
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (A : Set (dmFiniteTypeProperStacks.points V.toStack))
    (hA_open : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.toStack) A)
    (hA_ne : A.Nonempty)
    (hA_sat : ∀ p₁ p₂ : dmFiniteTypeProperStacks.points V.toStack,
      stackPointsMap k (V.pointsMap p₁) = stackPointsMap k (V.pointsMap p₂) → (p₁ ∈ A ↔ p₂ ∈ A))
    (hTZ_A : ∀ a : StackFieldPoint (V.toStackOver Y).X.toSchPseudofunctor,
      T_Z.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ A)
    (L : StackFiniteLocallyFreeModule Q.X)
    (hL : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1) :
    let U_V := T_Z.openComplement (V.toStackOver Y)
    let jQ : StackInGroupoids.Hom U_V.1.X Q.X :=
      (U_V.2.left.vcomp (V.inclusionOver Y).left).vcomp k
    ∀ (s : ∀ u : U_V.1.X.toSchPseudofunctor.CoGrothendieck,
        L.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map jQ).obj u))),
      (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck} (b : u₁ ⟶ u₂),
        L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map jQ).map b).op (s u₂) = s u₁) →
      (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck}
        (θ : (Pseudofunctor.CoGrothendieck.map jQ).obj u₁ ⟶
          (Pseudofunctor.CoGrothendieck.map jQ).obj u₂)
        (h : u₁.base = u₂.base),
        θ.base = eqToHom h → L.carrier.val.map θ.op (s u₂) = s u₁) →
      (∀ (K : Type u) [Field K]
        (x : U_V.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        s ⟨Spec (CommRingCat.of K), x⟩ ≠ 0) →
    ∃ Z : Set (dmFiniteTypeProperStacks.points Q.X),
      @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) Z ∧ Z ⊂ C ∧
      ∀ (X : StackOver S) (g : StackInGroupoids.Hom X.X Q.X),
        Set.range (stackPointsMap g) ⊆ C \ Z →
        ∀ W : IntegralClosedSubstack X,
          Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
            (stackFiniteLocallyFree_pullback g L)).carrier ≅
            (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier) := by
  intro U_V jQ s hnat hinv hnz
  obtain ⟨hZ_closed, hZ_ssub, hTZ⟩ :=
    exists_proper_closed_quotient_of_saturated_open Y Q k hk_open V T_Z C hC hV A hA_open hA_ne
      hA_sat hTZ_A
  refine ⟨C \ (stackPointsMap k '' (V.pointsMap '' A)), hZ_closed, hZ_ssub, ?_⟩
  exact stackFiniteLocallyFree_pullback_trivial_of_invariant_open_section Y Q k hks hku V T_Z
    C (C \ (stackPointsMap k '' (V.pointsMap '' A))) hV hTZ L hL s hnat hinv hnz

end HodgeAtoms.Stack
