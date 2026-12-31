module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.normalization_proper_dense
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.integralCoarseSpace_exists_dense_affine_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.induced_birational.coarse_chart_projection_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.induced_birational.coarse_pullback_iso_of_projection_equivalence

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Induced coarse morphism for a normalization datum: for every coarse moduli space
`(M_W, π_W)` of `W`, the universal property of coarse moduli spaces gives a morphism
`g : M ⟶ M_W` of algebraic spaces over `Spec K` whose induced stack morphism `g_stack`
is proper and satisfies `π` followed by `g_stack` isomorphic to `ν` followed by `π_W`.
Properness descends along the coarse map `π` from the composite `ν` followed by `π_W`,
both proper. -/
theorem coarseModuli_induced_proper {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left) :
    ∀ (M_W : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
      (π_W : StackOver.Hom (W.W.toStackOver X) (StackOver.ofAlgSpace M_W))
      (hMW : IsDeligneMumford (StackOver.ofAlgSpace M_W).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M_W) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M_W))
      (_ : coarseModuliSpaceDMStack (W.W.toStackOver X)
        (closedSubstack_inherits_stack_properties X W).1
        (closedSubstack_inherits_stack_properties X W).2.1
        (closedSubstack_inherits_stack_properties X W).2.2 M_W.left π_W.left),
      ∃ (g : M ⟶ M_W)
        (gStack : StackOver.Hom (StackOver.ofAlgSpace M) (StackOver.ofAlgSpace M_W)),
        gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom ∧
        IsProperMorphismDMStacks hM hMW gStack ∧
        Nonempty (((show ν.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left) ≫ gStack.left) ≅
          (show ν.source.X.toSchPseudofunctor ⟶
            (W.W.toStackOver X).X.toSchPseudofunctor from ν.nu.left) ≫ π_W.left) := by
  intro M_W π_W hMW hCoarseW
  have hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hWstack : IsDeligneMumford (W.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X) :=
    closedSubstack_inherits_stack_properties X W
  obtain ⟨g, hg, -⟩ := coarseModuliFactorOver_existsUnique hS π hCoarse
    (show ν.source.toOver ⟶ (StackOver.ofAlgSpace M_W).toOver from ν.nu ≫ π_W)
  -- The modification lands in the discrete stack of an algebraic space, so it is an equality.
  have heq : π.left.vcomp (HodgeAtoms.Stack.ofPresheafHom g.left.hom) =
      ν.nu.left.vcomp π_W.left := by
    have heq' : π.left.vcomp (HodgeAtoms.Stack.ofPresheafHom g.left.hom) =
        (show ν.source.toOver ⟶ (StackOver.ofAlgSpace M_W).toOver from ν.nu ≫ π_W).left := by
      obtain ⟨m⟩ := hg
      apply strongTrans_eq_of_pt
      intro T x
      exact hom_eq M_W.left.obj ((m.app ⟨op T⟩).toNatTrans.app x)
    rw [Over.comp_left] at heq'
    exact heq'
  have heq2 : (show ν.source.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left) ≫
      (StackOver.ofAlgSpaceMap g).left =
      (show ν.source.X.toSchPseudofunctor ⟶
        (W.W.toStackOver X).X.toSchPseudofunctor from ν.nu.left) ≫ π_W.left := by
    rw [StackOver.ofAlgSpaceMap_left]
    exact heq
  refine ⟨g, StackOver.ofAlgSpaceMap g, StackOver.ofAlgSpaceMap_left g, ?_, ?_⟩
  · have hνproper : IsProperMorphismDMStacks hS hWstack ν.nu :=
      (coarseModuli_normalization_proper_dense W ν).1
    have hπWproper : IsProperMorphismDMStacks hWstack hMW π_W :=
      coarseMap_isProper hWstack M_W hMW π_W hCoarseW
    exact coarseSquare_isProper hS hWstack M M_W hM hMW π hCoarse ν.nu hνproper π_W
      hπWproper (StackOver.ofAlgSpaceMap g) heq2
  · refine ⟨?_⟩
    rw [heq2]

/-- Birational witness for the induced coarse morphism of a normalization datum: given
`g : M ⟶ M_W` from a coarse moduli space of `W~` to a coarse moduli space of `W` with
`π` followed by `g_stack` isomorphic to `ν` followed by `π_W`, there is a nonempty scheme
`U` with representable open immersions of dense range into `M` and `M_W` identified by
`g`, namely a nonempty scheme open inside the coarse open over the dense
open of `W` where `ν` is an equivalence. -/
theorem coarseModuli_induced_birational_witness {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left) :
    ∀ (M_W : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
      (π_W : StackOver.Hom (W.W.toStackOver X) (StackOver.ofAlgSpace M_W))
      (_ : coarseModuliSpaceDMStack (W.W.toStackOver X)
        (closedSubstack_inherits_stack_properties X W).1
        (closedSubstack_inherits_stack_properties X W).2.1
        (closedSubstack_inherits_stack_properties X W).2.2 M_W.left π_W.left)
      (g : M ⟶ M_W)
      (gStack : StackOver.Hom (StackOver.ofAlgSpace M) (StackOver.ofAlgSpace M_W))
      (_hgStack : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
      (_hiso : Nonempty (((show ν.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left) ≫ gStack.left) ≅
          (show ν.source.X.toSchPseudofunctor ⟶
            (W.W.toStackOver X).X.toSchPseudofunctor from ν.nu.left) ≫ π_W.left)),
      ∃ (U : Scheme.{u}) (j₁ : yoneda.obj U ⟶ M.left.obj) (j₂ : yoneda.obj U ⟶ M_W.left.obj),
          Nonempty U ∧
          (@IsOpenImmersion).presheaf j₁ ∧ DenseRange (Points.map j₁) ∧
          (@IsOpenImmersion).presheaf j₂ ∧ DenseRange (Points.map j₂) ∧
          j₁ ≫ g.left.hom = j₂ := by
  intro M_W π_W hCoarseW g gStack hgStack hiso
  have hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hY : IsDeligneMumford (W.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X) :=
    closedSubstack_inherits_stack_properties X W
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).X
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph hY M_W π_W hCoarseW
  let : IrreducibleSpace (Points M_W.left.obj) := e.irreducibleSpace_iff.mp W.irreducible
  let i := Classical.choose (points_map_continuous (Y := W.W.toStack) ν.birationalOpenMap.left)
  have hi := (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
    ν.birationalOpenMap.left)).2
  have hv := ν.birationalOpenImmersion.representable
  have hiopen : IsOpen (Set.range i) :=
    representableOpenImmersion_points_range_isOpen ν.birationalOpenMap.left hv i hi
  have ho : IsOpen (e '' Set.range i) := e.isOpenMap _ hiopen
  have hd : DenseRange i := ν.birationalDense
  obtain ⟨v⟩ := hd.nonempty
  have hne : (e '' Set.range i).Nonempty := ⟨e (i v), i v, ⟨v, rfl⟩, rfl⟩
  -- Shrink a dense affine chart to the preimage of the coarse open.
  have hInt := integral_coarse_moduli_space X W M_W.left
    ⟨hY.1, hY.2.1, hY.2.2, π_W.left, hCoarseW⟩
  obtain ⟨A, -, -, -, a, ha, had⟩ := integralCoarseSpace_exists_dense_affine_open X W M_W.left
    ⟨hY.1, hY.2.1, hY.2.2, π_W.left, hCoarseW⟩ hInt
  have hcont : Continuous (fun x : A => Points.map a (schemePoint A x)) :=
    continuous_iSup_rng (i := A) (continuous_iSup_rng (i := a) continuous_coinduced_rng)
  let O : A.Opens := ⟨(fun x : A => Points.map a (schemePoint A x)) ⁻¹' (e '' Set.range i),
    ho.preimage hcont⟩
  have hU : Nonempty O.toScheme := by
    obtain ⟨_, hx, z, rfl⟩ :=
      Dense.inter_open_nonempty (s := Set.range (Points.map a)) had _ ho hne
    revert hx
    refine Points.ind ?_ z
    intro b hb
    obtain ⟨s⟩ := (isSpecOfField_subsingleton b.isSpecOfField).2
    let t : b.S ⟶ A := b.x
    have hpt : schemePoint A (t s) = Points.mk b := by
      rw [schemePoint_eq]
      apply Points.sound
      refine ⟨Spec (b.S.residueField s), ⟨b.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        Spec.map (t.residueFieldMap s), b.S.fromSpecResidueField s, ?_⟩
      exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField t s
    rw [← hpt] at hb
    exact ⟨⟨t s, hb⟩⟩
  let j := yoneda.map O.ι ≫ a
  have hj : (@IsOpenImmersion).presheaf j := by
    have : MorphismProperty.IsStableUnderComposition @IsOpenImmersion.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @IsOpenImmersion.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @IsOpenImmersion.{u})
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (F := yoneda) (P := @IsOpenImmersion.{u})
        (inferInstance : IsOpenImmersion O.ι)) ha
  have hsub (x : O.toScheme) : Points.map j (schemePoint O.toScheme x) ∈ e '' Set.range i := by
    rw [show j = yoneda.map O.ι ≫ a from rfl, pointsMap_comp, schemePoint_map]
    exact x.property
  have hp := coarseChart_projection_equivalence (Y := W.W.toStack) (N := M_W.left)
    ν.nu.left ν.birationalOpenMap.left hv ν.birationalProjectionEquivalence π_W.left e he i hi j hsub
  rw [hgStack] at hiso
  have his := coarsePullback_iso_of_projection_equivalence hS hY ν.nu π π_W hCoarse hCoarseW
    g hiso j hj hp
  -- The inverse of the second projection gives a common chart.
  let l := inv (Limits.pullback.snd g.left.hom j) ≫ Limits.pullback.fst g.left.hom j
  have hl : l ≫ g.left.hom = j := by
    simp only [l, Category.assoc, Limits.pullback.condition, IsIso.inv_hom_id_assoc]
  have hpb : IsPullback l (𝟙 _) g.left.hom j :=
    IsPullback.of_iso_pullback ⟨by rw [hl, Category.id_comp]⟩
      (asIso (Limits.pullback.snd g.left.hom j)).symm rfl (IsIso.inv_hom_id _)
  have hlo : (@IsOpenImmersion).presheaf l :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (F := yoneda) (P := @IsOpenImmersion.{u})).of_isPullback hpb.flip hj
  -- Both coarse spaces are irreducible, including the source because its
  -- specified integral closed substack contains every object.
  let : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.X
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    ν.sourceWhole.irreducible
  have hSrc : IrreducibleSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    Function.Surjective.irreducibleSpace ν.sourceWhole.W.pointsMap_embedding.continuous
      (ν.sourceWhole.W.pointsMap_surjective_of_objects_top ν.source_is_whole)
  obtain ⟨eS, -⟩ := coarseMap_pointsHomeomorph hS M π hCoarse
  let : IrreducibleSpace (Points M.left.obj) := eS.irreducibleSpace_iff.mp hSrc
  obtain ⟨x⟩ := hU
  let z := schemePoint O.toScheme x
  exact ⟨O.toScheme, l, j, ⟨x⟩, hlo, (presheafOpen_range_isOpen l hlo).dense
    ⟨_, z, rfl⟩, hj, (presheafOpen_range_isOpen j hj).dense ⟨_, z, rfl⟩, hl⟩

/-- Step (3) for a coarse moduli space `(M, π)` of the source `S = W~` of a normalization
datum `ν : W~ ⟶ W` of an integral closed substack `W` over a field `K`: for every coarse
moduli space `(M_W, π_W)` of `W`, the universal property of coarse moduli spaces gives a
proper morphism `g : M ⟶ M_W` of algebraic spaces over `Spec K` with induced stack morphism
`g_stack`, satisfying `π` followed by `g_stack` is isomorphic to `ν` followed by `π_W`, and
`g` is birational: it is the identification of the two coarse spaces over the dense open of
`W` where `ν` is an equivalence, witnessed by a nonempty scheme `U` with representable open
immersions of dense range into `M` and `M_W` identified by `g`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.induced_birational"]
theorem coarseModuli_induced_birational {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left) :
    ∀ (M_W : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
      (π_W : StackOver.Hom (W.W.toStackOver X) (StackOver.ofAlgSpace M_W))
      (hMW : IsDeligneMumford (StackOver.ofAlgSpace M_W).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M_W) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M_W))
      (_ : coarseModuliSpaceDMStack (W.W.toStackOver X)
        (closedSubstack_inherits_stack_properties X W).1
        (closedSubstack_inherits_stack_properties X W).2.1
        (closedSubstack_inherits_stack_properties X W).2.2 M_W.left π_W.left),
      ∃ (g : M ⟶ M_W)
        (gStack : StackOver.Hom (StackOver.ofAlgSpace M) (StackOver.ofAlgSpace M_W)),
        gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom ∧
        IsProperMorphismDMStacks hM hMW gStack ∧
        Nonempty (((show ν.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left) ≫ gStack.left) ≅
          (show ν.source.X.toSchPseudofunctor ⟶
            (W.W.toStackOver X).X.toSchPseudofunctor from ν.nu.left) ≫ π_W.left) ∧
        ∃ (U : Scheme.{u}) (j₁ : yoneda.obj U ⟶ M.left.obj) (j₂ : yoneda.obj U ⟶ M_W.left.obj),
          Nonempty U ∧
          (@IsOpenImmersion).presheaf j₁ ∧ DenseRange (Points.map j₁) ∧
          (@IsOpenImmersion).presheaf j₂ ∧ DenseRange (Points.map j₂) ∧
          j₁ ≫ g.left.hom = j₂ := by
  intro M_W π_W hMW hCoarseW
  obtain ⟨g, gStack, hgStack, hproper, hiso⟩ :=
    coarseModuli_induced_proper k hk W hW ν M π hM hCoarse M_W π_W hMW hCoarseW
  obtain ⟨U, j₁, j₂, hU, hj₁, hj₁dense, hj₂, hj₂dense, hgj⟩ :=
    coarseModuli_induced_birational_witness k hk W hW ν M π hCoarse M_W π_W
      hCoarseW g gStack hgStack hiso
  exact ⟨g, gStack, hgStack, hproper, hiso, U, j₁, j₂, hU, hj₁, hj₁dense, hj₂, hj₂dense,
    hgj⟩

end HodgeAtoms.Stack
