module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Part (b) of projective bundle geometry: inverses images of integral closed substacks and
flat pullback with multiplicity one. -/
@[blueprint "projective_bundle_geometry_b"]
theorem projectiveBundleGeometryB
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let B := Spec (CommRingCat.of K)
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∀ (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (hpFlat : IsFlatMorphismDMStacks p.left) (hpRelDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1)),
        (∀ W : IntegralClosedSubstack Y,
          ∃ Z : IntegralClosedSubstack P,
            Z.W.objects.prop = (inverseImage p.left W.W.objects).prop ∧
            IsInverseImageComponent p W Z ∧
            Z.dimension = W.dimension + WithBot.some ((ρ - 1 : ℕ) : ℕ∞) ∧
            (∃ (hWdm : IsDeligneMumford W.W.toStack),
              let WOver : StackOver B := W.W.toStackOver Y
              let FW := stackFiniteLocallyFree_pullback (W.W.inclusionOver Y).left F
              let hFW : ∀ (x : WOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
                  (FW.pullback x).rank t = ρ :=
                fun x t => hF ((Pseudofunctor.CoGrothendieck.map (W.W.inclusionOver Y).left).obj x) t
              let PW := stackProjectiveBundle WOver hWdm (stackFiniteLocallyFree_toEtale FW)
                (stackFiniteLocallyFree_toEtale_hasRank hWdm FW ρ hFW)
              let tautW := stackTautologicalLineSubbundle WOver hWdm FW hFW
              let ZOver : StackOver B := Z.W.toStackOver P
              ∃ (e : StackOver.Hom PW.1 ZOver)
                (hWsq : (e.left ≫ (Z.W.inclusionOver P).left) ≫ p.left =
                  PW.2.left ≫ (W.W.inclusionOver Y).left),
                StackInGroupoids.Hom.IsFiberwiseEquiv e.left ∧
                ∃ hLine : (stackFiniteLocallyFree_pullback
                    (e.left ≫ (Z.W.inclusionOver P).left) taut.line).carrier ≅
                    tautW.line.carrier,
                  hLine.inv ≫
                    stackFiniteLocallyFree_pullbackMap
                      (e.left ≫ (Z.W.inclusionOver P).left) taut.inclusion ≫
                    (stackFiniteLocallyFree_pullbackCompIso
                      (e.left ≫ (Z.W.inclusionOver P).left) p.left F).hom ≫
                    eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hWsq) ≫
                    (stackFiniteLocallyFree_pullbackCompIso
                      PW.2.left (W.W.inclusionOver Y).left F).inv =
                  tautW.inclusion) ∧
            HasFlatPullbackLength p W Z 1 ∧
            ∀ (m : ℤ) (hW : W.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m),
              ∃ (hZ : Z.dimension = WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞))
                (hmr : 0 ≤ m + ((ρ - 1 : ℕ) : ℤ)),
                flatPullbackCycleMap hP hY p hpFlat (ρ - 1) hpRelDim
                  (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim) m
                  (Finsupp.single ⟨W, hW, hm⟩ 1) =
                    Finsupp.single ⟨Z, hZ, hmr⟩ 1) := by
  intro B F_et hF_et P p taut hP hpFlat hpRelDim W
  obtain ⟨Z, hprop, hcomp, hdim, hlen⟩ :=
    projectiveBundleGeometryB_inverseImage Y hY hρ F hF W
  refine ⟨Z, hprop, hcomp, hdim, ?_, hlen, ?_⟩
  · exact projectiveBundleGeometryB_taut Y hY hρ F hF W Z hprop hcomp
  · intro m hW hm
    have hZ : Z.dimension =
        WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞) := by
      have hnat : (m + ((ρ - 1 : ℕ) : ℤ)).toNat = m.toNat + (ρ - 1) := by
        rw [Int.toNat_add hm (Int.natCast_nonneg _), Int.toNat_natCast]
      rw [hdim, hW, hnat]
      simp
    have hmr : 0 ≤ m + ((ρ - 1 : ℕ) : ℤ) :=
      add_nonneg hm (Int.natCast_nonneg _)
    refine ⟨hZ, hmr, ?_⟩
    have huniq (C : IntegralClosedSubstack P) (hC : IsInverseImageComponent p W C) :
        C = Z := by
      have hleProp := (isContainedInInverseImage_iff p.left W.W C.W).mp hC.1
      rw [← hprop] at hleProp
      have hle : C.W ≤ Z.W :=
        ClosedSubstack.le_iff.mpr fun T x hx => hleProp T x hx
      exact integralClosedSubstack_eq_of_W_eq (le_antisymm hle (hC.2 Z hcomp.1 hle))
    classical
    haveI := inverse_image_components_finite hP hY p hpFlat W
    haveI : Fintype {C : IntegralClosedSubstack P // IsInverseImageComponent p W C} :=
      Fintype.ofFinite _
    rw [flatPullbackCycleMap_apply]
    simp only [Finsupp.linearCombination_single, one_smul]
    rw [flatPullbackBasisCycle_apply, Finset.sum_eq_single ⟨Z, hcomp⟩]
    · congr 1
      exact_mod_cast inverse_image_length_unique p W Z (Classical.choose_spec _) hlen
    · intro C _ hne
      exact (hne (Subtype.ext (huniq C.1 C.2))).elim
    · simp

end HodgeAtoms.Stack
