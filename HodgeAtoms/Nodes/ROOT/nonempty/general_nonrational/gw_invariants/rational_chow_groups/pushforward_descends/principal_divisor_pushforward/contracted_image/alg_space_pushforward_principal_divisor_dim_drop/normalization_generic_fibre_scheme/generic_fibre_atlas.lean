module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.PureDimension
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_scheme_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilyLocallyClosed
import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
import StacksFrontier.AlgebraicGeometry.ChowQcqs.Basic
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.point_over_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.atlas_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The full generic fibre of the restricted atlas scheme is a reduced, locally Noetherian,
purely one-dimensional étale atlas of the representing algebraic space `R`: it is the pullback
of the restricted atlas along `R`, hence an étale atlas of `R.space`, and each of its
irreducible components comes from a component of the restricted atlas dominating `B`, whose
generic fibre is integral of dimension one by the scheme generic-fibre dimension lemma. No
single component is claimed to surject onto `R.space`. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.generic_fibre_atlas"]
theorem normalizationGenericFibre_atlas_genericFibre {K : Type u} [Field K]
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
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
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
    (U : Scheme.{u}) (hUred : AlgebraicGeometry.IsReduced U)
    (pU : U ⟶ Spec (CommRingCat.of K)) (hpU : LocallyOfFiniteType pU)
    (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
    (φ : yoneda.obj U ⟶ M₂.left.obj)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hUdim : topologicalKrullDim U = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (hφ : φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left))
    (hφ_dense : DenseRange (Points.map φ))
    (X₁ : Scheme.{u}) (hX₁red : AlgebraicGeometry.IsReduced X₁)
    (i₁ : X₁ ⟶ U) (hi₁ : IsOpenImmersion i₁)
    (f₁ : X₁ ⟶ B) (hf₁ : IsDominant f₁)
    (pX₁ : X₁ ⟶ Spec (CommRingCat.of K)) (pB : B ⟶ Spec (CommRingCat.of K))
    (hpX₁ : LocallyOfFiniteType pX₁) (hpB : LocallyOfFiniteType pB)
    (hfp : f₁ ≫ pB = pX₁)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB)
    (hX₁dim : topologicalKrullDim X₁ = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (ha₁E : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t)) :
    ∃ (U₁ : Scheme.{u}) (_ : AlgebraicGeometry.IsReduced U₁)
      (_ : AlgebraicGeometry.IsLocallyNoetherian U₁)
      (p : yoneda.obj U₁ ⟶ R.space),
      Spaces.EtaleAtlas p ∧ TauCeti.IsPureDimensional 1 ↥U₁ ∧
        topologicalKrullDim U₁ = 1 := by
  classical
  let U₁ : Scheme.{u} := f₁.fiber (genericPoint B)
  haveI : AlgebraicGeometry.IsReduced X₁ := hX₁red
  have hred : AlgebraicGeometry.IsReduced U₁ :=
    Stacks.AlgebraicGeometry.isReduced_fiber_genericPoint f₁
  haveI : LocallyOfFiniteType pX₁ := hpX₁
  haveI : LocallyOfFiniteType pB := hpB
  haveI : LocallyOfFiniteType f₁ := by
    haveI : LocallyOfFiniteType (f₁ ≫ pB) := by rw [hfp]; exact hpX₁
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp f₁ pB
  have hnoeth : AlgebraicGeometry.IsLocallyNoetherian U₁ :=
    Stacks.AlgebraicGeometry.isLocallyNoetherian_fiber_of_locallyOfFiniteType f₁ (genericPoint B)
  obtain ⟨x₀, hx₀⟩ : ∃ x : X₁, f₁ x = genericPoint B :=
    normalizationGenericFibre_atlas_genericFibre_point_over_generic k hk M₁ M₂ hM₁ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
      hg_proper hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense X₁ hX₁red i₁ hi₁ f₁ hf₁
      pX₁ pB hpX₁ hpB hfp hsq hX₁dim ha₁E
  haveI : LocallyOfFiniteType pU := hpU
  have hdims : νM₁.sourceWhole.dimension = ((k.toNat + 1 : ℕ) : WithBot ℕ∞) := by
    have h1 := HodgeAtoms.Stack.IntegralSubstack.source_dimension_eq
      (StackOver.ofAlgSpace M₁) MW₁ νM₁
    rw [h1, hMW₁_dim]
    have hk1 : 0 ≤ k + 1 := by omega
    rw [if_pos hk1]
    have h2 : (k + 1).toNat = k.toNat + 1 := by omega
    rw [h2]
  have hUpure : TauCeti.IsPureDimensional (k.toNat + 1) U :=
    HodgeAtoms.Stack.IntegralSubstack.atlas_isPureDimensional K νM₁.source
      νM₁.sourceWhole (k.toNat + 1) hdims U a haE haS
  haveI : IsOpenImmersion i₁ := hi₁
  have hX1pure : TauCeti.IsPureDimensional (k.toNat + 1) X₁ := by
    refine TauCeti.IsPureDimensional.of_isOpenEmbedding hUpure (e := (i₁ : X₁ → U)) ?_ ?_
    · intro Z hZ W hWopen hne
      exact Stacks.AlgebraicGeometry.topologicalKrullDim_inter_isOpen_eq K pU
        (isClosed_of_mem_irreducibleComponents Z hZ) hZ.1 hWopen hne
    · exact i₁.isOpenEmbedding
  have hfiberpure : TauCeti.IsPureDimensional 1 U₁ := by
    letI : X₁.Over (Spec (CommRingCat.of K)) := ⟨pX₁⟩
    letI : B.Over (Spec (CommRingCat.of K)) := ⟨pB⟩
    letI : f₁.IsOver (Spec (CommRingCat.of K)) := ⟨by exact hfp⟩
    haveI : LocallyOfFiniteType (X₁ ↘ Spec (CommRingCat.of K)) := by exact hpX₁
    haveI : LocallyOfFiniteType (B ↘ Spec (CommRingCat.of K)) := by exact hpB
    rw [AlgebraicGeometry.Scheme.Hom.isPureDimensional_fiber_iff_forall_isFiberGenericPoint]
    intro x hx hxgen
    have hxcomp : closure {x} ∈ irreducibleComponents X₁ := by
      refine ⟨Stacks.isIrreducible_closure_singleton x, fun W hWirr hsub => ?_⟩
      set w := hWirr.genericPoint with hwdef
      have hwW : closure ({w} : Set X₁) = closure W :=
        isGenericPoint_def.mp hWirr.isGenericPoint_genericPoint_closure
      have hxW : x ∈ closure W :=
        closure_mono hsub (subset_closure (subset_closure (Set.mem_singleton x)))
      have hwx : w ⤳ x := by
        rw [specializes_iff_mem_closure, hwW]; exact hxW
      have hfw : f₁ w = genericPoint B := by
        apply Stacks.AlgebraicGeometry.eq_of_specializes_genericPoints
          (Stacks.Chow.genericPoint_mem_genericPoints B)
        have hmap := hwx.map f₁.continuous
        rwa [hx] at hmap
      have hwxeq : w = x :=
        (AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_iff_forall_specializes f₁ x).mp
          hxgen w (by rw [hfw, hx]) hwx
      have hWeq : W ⊆ closure {x} := by
        calc W ⊆ closure W := subset_closure
          _ = closure {x} := by rw [← hwW, hwxeq]
      exact hWeq
    have hdimx : topologicalKrullDim (closure ({x} : Set X₁)) =
        ((k.toNat + 1 : ℕ) : WithBot ℕ∞) := by
      have h := TauCeti.isPureDimensional_iff.mp hX1pure _ hxcomp
      simpa using h
    have hheightx : (Order.height x : WithBot ℕ∞) =
        ((k.toNat + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← Stacks.AlgebraicGeometry.topologicalKrullDim_closure_singleton_eq_height x]; exact hdimx
    have hheightfx : (Order.height (f₁ x) : WithBot ℕ∞) =
        ((k.toNat : ℕ) : WithBot ℕ∞) := by
      rw [hx]
      have h := (genericPoint_spec (α := B)).height_eq_topologicalKrullDim
      rw [h, hB_dim]
      simp
    have hheight := TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber K f₁ x
    have h1 : (Order.height (f₁.asFiber x) : WithBot ℕ∞) = 1 := by
      have hc := congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hheight
      simp only [WithBot.coe_add] at hc
      rw [hheightx, hheightfx] at hc
      have h2 : (k.toNat : ℕ∞) + Order.height (f₁.asFiber x) =
          ((k.toNat + 1 : ℕ) : ℕ∞) := by
        apply WithBot.coe_injective
        simp only [WithBot.coe_add]
        exact hc.symm
      have h3 : Order.height (f₁.asFiber x) = 1 := by
        have hn : (k.toNat : ℕ∞) ≠ ⊤ := by simp
        refine WithTop.add_left_cancel hn ?_
        exact h2.trans (by simp only [Nat.cast_add, Nat.cast_one]; rfl)
      rw [h3]
      simp
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_closure_singleton_eq_height]
    simpa using h1
  have hdimU1 : topologicalKrullDim U₁ = 1 := by
    have hne : Nonempty U₁ := by
      have h : Nonempty (f₁.fiber (f₁ x₀)) := ⟨f₁.asFiber x₀⟩
      rw [hx₀] at h
      exact h
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents]
    apply le_antisymm
    · apply iSup_le
      intro C
      apply iSup_le
      intro hC
      have hC' := TauCeti.isPureDimensional_iff.mp hfiberpure C hC
      simpa using hC'.le
    · obtain ⟨y⟩ := hne
      refine le_iSup_of_le (irreducibleComponent y)
        (le_iSup_of_le (irreducibleComponent_mem_irreducibleComponents y) ?_)
      have hC := TauCeti.isPureDimensional_iff.mp hfiberpure _
        (irreducibleComponent_mem_irreducibleComponents y)
      simpa using hC.ge
  obtain ⟨p, hp⟩ := normalizationGenericFibre_atlas_genericFibre_atlas_map k hk M₁ M₂ hM₁
    hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
    hg_proper hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense X₁ hX₁red i₁ hi₁ f₁ hf₁
    pX₁ pB hpX₁ hpB hfp hsq hX₁dim ha₁E R
  exact ⟨U₁, hred, hnoeth, p, hp, hfiberpure, hdimU1⟩

end HodgeAtoms.Stack
