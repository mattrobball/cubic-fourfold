module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.stabilizer_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A horizontal divisor has pushforward weight the residue degree of its generic-fibre
point. A vertical divisor has zero pushforward in dimension `k`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight"]
theorem genericFibre_basisWeight {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (hq : IsProperMorphismDMStacks
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩ hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack))
    (D : {D : IntegralClosedSubstack νM₁.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    let IsHorizontalPoint (x : {x : F // Order.coheight x = 1})
        (D : {D : IntegralClosedSubstack νM₁.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :=
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
        (Set.range D.1.W.pointsMap)
    let w := cyclePushforward
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩ hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack) hq k (Finsupp.single D 1) V
    (∀ x, IsHorizontalPoint x D →
      w = ((yoneda.preimage (e.hom ≫ R.toBase)).residueDegree x.1 : ℚ)) ∧
      ((¬ ∃ x, IsHorizontalPoint x D) → w = 0) := by
  classical
  intro IsHorizontalPoint w
  let hWtilde : IsDeligneMumford νM₁.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM₁.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM₁.source :=
    ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
      νM₁.sourceWhole.isFiniteType⟩
  obtain ⟨V₀, r, d, hr_proper, hr_factor, hr_dense, hd_coarse, hformula_dim,
      hformula_nodim⟩ :=
    cyclePushforward_single_spec hWtilde hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack) hq k D
  have hstab := genericFibre_basisWeight_stabilizer_one M₁ M₂ MW₁ νM₁ D.1 V₀
  have hiff : (V₀.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k ∧ V₀ = V.1) ↔
      ∃ x, IsHorizontalPoint x D :=
    genericFibre_basisWeight_reducedImage_iff_horizontal k hk M₁ M₂ hM₁ hM₂ hM₂_int
      B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
      hg_proper hg_dense R F e hF_proper hq D V V₀ r hr_proper hr_factor hr_dense
  have hw_eq : w = (cyclePushforward hWtilde hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack) hq k (Finsupp.single D 1)) V := rfl
  constructor
  · intro x hx
    obtain ⟨hdim_eq, hk', hV₀eq⟩ := hiff.mpr ⟨x, hx⟩
    have hdim : V₀.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := ⟨hdim_eq, hk'⟩
    rw [hw_eq, hformula_dim hdim]
    have hveq : (⟨V₀, hdim⟩ :
        {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
          V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) = V :=
      Subtype.ext hV₀eq
    rw [hveq]
    simp only [Finsupp.single_eq_same, hstab.1, hstab.2, Nat.cast_one, mul_one, div_one]
    exact genericFibre_basisWeight_coarseDegree_eq_residueDegree k hk M₁ M₂ hM₁ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
      hg_eq hg_proper hg_dense R F e hF_proper hq D V₀ r hr_proper d hr_factor hr_dense
      hd_coarse x hx
  · intro hne
    rw [hw_eq]
    by_cases hdim : V₀.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · have hV₀ne : V₀ ≠ V.1 := fun h => hne (hiff.mp ⟨hdim.1, hdim.2, h⟩)
      rw [hformula_dim hdim]
      have hne' : (⟨V₀, hdim⟩ :
          {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
            V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) ≠ V := by
        intro h
        exact hV₀ne (congrArg Subtype.val h)
      rw [Finsupp.single_apply, ite_eq_right hne']
    · rw [hformula_nodim hdim]
      simp

end HodgeAtoms.Stack
