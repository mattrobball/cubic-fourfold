module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.transport
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.no_dim
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_embed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.gysin_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "CL(" X "," hX "," m ")" =>
  closedSubstackFundamentalChowClass X hX (ClosedSubstack.top (StackOver.X X)) m

/-- The Chern character of the pullback of a bundle along a flat map `q : R → F` kills the
fundamental class of `R` in degrees above the dimension of `F`. -/
theorem qrrFlowGRRCharacter_flat_eq_zero {R F : StackOver B₀} (hR : IsSeparatedDMFiniteType R)
    (hF : IsSeparatedDMFiniteType F) (q : StackOver.Hom R F) (flat : IsFlatMorphismDMStacks q.left)
    (k : ℕ) (pure : IsPureRelativeDimensionDMStacks q.left k)
    (E : StackFiniteLocallyFreeModule F.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (d l : ℕ) (hl : d < l) :
    (dmStackChernCharacter R hR).1 (stackFiniteLocallyFree_pullback q.left E) r
      (stackFiniteLocallyFree_pullback_rank q.left E r hr) l ((d : ℤ) + (k : ℤ))
      CL(R,hR,(d : ℤ) + (k : ℤ)) = 0 := by
  have := rationalChowGroup_subsingleton_of_neg F.X ((d : ℤ) - (l : ℤ)) (by omega)
  have t := qrrFlowGRRCharacterTotal_pull hR hF q flat k pure E r hr l
    (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup F.X m) (d : ℤ) CL(F,hF,(d : ℤ)))
  rw [qrrFlowGRRCharacterTotal_lof, Subsingleton.elim ((dmStackChernCharacter F hF).1 E r hr l _ _) 0,
    map_zero, map_zero, qrrFlowGRRPull_lof, dmFlatPullbackClosedFundamentalClassWithoutDim,
    closedSubstack_top_inverseImage_eq, qrrFlowGRRCharacterTotal_lof] at t
  have t' := congrArg (DirectSum.component ℚ ℤ (fun m => rationalChowGroup R.X m)
    ((d : ℤ) + (k : ℤ) - (l : ℤ))) t
  rw [DirectSum.component.lof_self, map_zero] at t'
  exact t'.symm

/-- Let `γ : T → R` be a regular closed immersion of codimension `d` into a stack of dimension
`d + k` and `q : R → F` flat of relative dimension `k`. The Chern character of the pullback of a
bundle along `q ∘ γ` kills the fundamental class of `T` in degrees above `d`. -/
theorem qrrFlowGRRCharacter_graph_eq_zero {T R F : StackOver B₀} (hT : IsSeparatedDMFiniteType T)
    (hR : IsSeparatedDMFiniteType R) (hF : IsSeparatedDMFiniteType F) (γ : StackOver.Hom T R)
    (d : ℕ) (hγ : IsStackRegularClosedImmersionOfCodimension d γ.left)
    (q : StackOver.Hom R F) (flat : IsFlatMorphismDMStacks q.left) (k : ℕ)
    (pure : IsPureRelativeDimensionDMStacks q.left k)
    (hdim : ∀ x : GeometricPoint R.X, HasDimensionAt R x ((d : ℤ) + (k : ℤ)))
    (E : StackFiniteLocallyFreeModule F.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (G : StackFiniteLocallyFreeModule T.X) (hG : ∀ x t, (G.pullback x).rank t = r)
    (e : Nonempty (stackFiniteLocallyFree_toEtale G ≅ stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback (γ.left.vcomp q.left) E))) (l : ℕ) (hl : d < l) :
    qrrFlowGRRCharacterTotal hT G r hG l
      (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup T.X m) (k : ℤ) CL(T,hT,(k : ℤ))) = 0 := by
  let one : StackOver.Hom R R := 𝟙 R.toOver
  let P := StackOver.twoFibreProduct one γ
  let fst : StackOver.Hom P R := StackOver.twoFibreProductFst one γ
  let snd : StackOver.Hom P T := StackOver.twoFibreProductSnd one γ
  have hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hT hR hR γ one
  have sq : IsTwoCartesian snd.left fst.left γ.left one.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian one.left γ.left)
  have hsnd : snd.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom sq (StackInGroupoids.Hom.isFiberwiseEquiv_id R.X)
  obtain ⟨-, sflat, spure⟩ := equiv_isProper_flat_pureDimensionZero hP hT snd hsnd
  have hrq := stackFiniteLocallyFree_pullback_rank q.left E r hr
  have hrP := stackFiniteLocallyFree_pullback_rank fst.left
    (stackFiniteLocallyFree_pullback q.left E) r hrq
  -- the character kills the fundamental class of the fibre product
  have hPzero : ∀ m : ℤ, m = (d : ℤ) + (k : ℤ) - (d : ℤ) →
      qrrFlowGRRCharacterTotal hP (stackFiniteLocallyFree_pullback fst.left
        (stackFiniteLocallyFree_pullback q.left E)) r hrP l
        (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup P.X m) m CL(P,hP,m)) = 0 := by
    rintro m rfl
    have h := refinedGysin_dmStackChernCharacter hT hR hR γ one d hγ hP
      (stackFiniteLocallyFree_pullback q.left E) r hrq hrP l ((d : ℤ) + (k : ℤ)) (by omega)
      CL(R,hR,(d : ℤ) + (k : ℤ))
    rw [qrrFlowGRRCharacter_flat_eq_zero hR hF q flat k pure E r hr d l hl, map_zero,
      refinedGysin_id_fundamentalClass hT hR γ d hγ _ (by omega) hdim] at h
    rw [qrrFlowGRRCharacterTotal_lof]
    have h' := congrArg (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup P.X m)
      ((d : ℤ) + (k : ℤ) - (l : ℤ) - (d : ℤ))) h
    rw [map_zero] at h'
    exact (directSum_of_rationalChowReindex
      (show (d : ℤ) + (k : ℤ) - (d : ℤ) - (l : ℤ) = (d : ℤ) + (k : ℤ) - (l : ℤ) - (d : ℤ) by omega)
      _).symm.trans h'
  -- the bundle on the fibre product
  have hbundle : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback snd.left
      (stackFiniteLocallyFree_pullback (γ.left.vcomp q.left) E)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback fst.left
        (stackFiniteLocallyFree_pullback q.left E))) := by
    obtain ⟨c⟩ := sq.twoCell
    have c' : Nonempty (@Iso (P.X.toSchPseudofunctor ⟶ R.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (snd.left.vcomp γ.left) fst.left) := by
      let a : P.X.toSchPseudofunctor ⟶ R.X.toSchPseudofunctor := fst.left
      let b : P.X.toSchPseudofunctor ⟶ R.X.toSchPseudofunctor := snd.left.vcomp γ.left
      let c₁ : b ≅ a ≫ 𝟙 R.X.toSchPseudofunctor := c
      exact ⟨c₁ ≪≫ ρ_ a⟩
    obtain ⟨a⟩ := qrrFlowGRRBundle_comp hP.1 hT.1 hF.1 snd.left (γ.left.vcomp q.left)
      (fst.left.vcomp q.left) (qrrFlowGRRCell_right c' q.left) E
    obtain ⟨b⟩ := qrrFlowGRRBundle_comp hP.1 hR.1 hF.1 fst.left q.left (fst.left.vcomp q.left)
      ⟨Iso.refl _⟩ E
    exact ⟨a ≪≫ b.symm⟩
  rw [qrrFlowGRRCharacterTotal_congr hT G _ r hG
    (stackFiniteLocallyFree_pullback_rank (γ.left.vcomp q.left) E r hr) e l, qrrFlowGRRCharacterTotal_lof]
  have t := qrrFlowGRRCharacterTotal_pull hP hT snd sflat 0 spure
    (stackFiniteLocallyFree_pullback (γ.left.vcomp q.left) E) r
    (stackFiniteLocallyFree_pullback_rank (γ.left.vcomp q.left) E r hr) l
    (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup T.X m) (k : ℤ) CL(T,hT,(k : ℤ)))
  rw [qrrFlowGRRPull_lof, dmFlatPullbackClosedFundamentalClassWithoutDim,
    closedSubstack_top_inverseImage_eq,
    qrrFlowGRRCharacterTotal_congr hP _ _ r _ hrP hbundle l, hPzero _ (by push_cast; omega),
    qrrFlowGRRCharacterTotal_lof, qrrFlowGRRPull_lof] at t
  have t' := congrArg (DirectSum.component ℚ ℤ (fun m => rationalChowGroup P.X m)
    ((k : ℤ) - (l : ℤ) + ((0 : ℕ) : ℤ))) t
  rw [DirectSum.component.lof_self, map_zero] at t'
  rw [(rationalChowFlatPullback_bijective_of_isFiberwiseEquiv hP hT snd hsnd sflat spure _).1
    (t'.trans (map_zero _).symm), map_zero]

end HodgeAtoms
