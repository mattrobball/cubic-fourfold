module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_bundle
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
public import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_line
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.match_factors
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

variable (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))

/-- A psi power commutes with transport of the class along an equality of
degrees. -/
theorem matchInitialPsiPowerReindex (i : Fin n) (e : ℕ) {a b : ℤ} (h : a = b)
    (γ : rationalChowGroup (stableMapDMRealization F n β).X a) :
    stableMapPsiPower F n β i e b (rationalChowReindex h γ) =
      rationalChowReindex (congrArg (fun t => t - (e : ℤ)) h)
        (stableMapPsiPower F n β i e a γ) := by
  have hM := (stableMapDMRealization_dm F n β).1
  rw [LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β hM i e b) (rationalChowReindex h γ),
    LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β hM i e a) γ]
  exact firstChernChowOperationIter_reindex _ _ _ e h
    (congrArg (fun t => t - (e : ℤ)) h) γ

/-- The zeroth psi power is the identity, inside the summand inclusion. -/
theorem matchInitialPsiPowerZeroLoF (i : Fin n) (m : ℤ)
    (γ : rationalChowGroup (stableMapDMRealization F n β).X m) :
    DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        (m - ((0 : ℕ) : ℤ)) (stableMapPsiPower F n β i 0 m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        m γ := by
  have hM := (stableMapDMRealization_dm F n β).1
  rw [LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β hM i 0 m) γ,
    firstChernChowOperationIter_zero _ _ _ m (show m = m - ((0 : ℕ) : ℤ) from (sub_zero m).symm) γ]
  convert lof_rationalChowReindex (show m = m - ((0 : ℕ) : ℤ) from (sub_zero m).symm) γ using 1
  exact congrArg _ (cast_eq_rationalChowReindex _ _)

/-- The `(e+1)`-st psi power, inside the summand inclusion, is the first psi
power after the `e`-th. -/
theorem matchInitialPsiPowerSuccLoF (i : Fin n) (e : ℕ) (m : ℤ)
    (γ : rationalChowGroup (stableMapDMRealization F n β).X m) :
    DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        (m - (((e + 1 : ℕ)) : ℤ)) (stableMapPsiPower F n β i (e + 1) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        ((m - (e : ℤ)) - 1)
        (stableMapPsiPower F n β i 1 (m - (e : ℤ)) (stableMapPsiPower F n β i e m γ)) := by
  have hM := (stableMapDMRealization_dm F n β).1
  have hZ : IsDeligneMumford (stableMapDMRealization F n β).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (stableMapDMRealization F n β) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (stableMapDMRealization F n β) :=
    ⟨hM, (stableMapDMRealization_properties.{0} F n β).2.2.2.2.1,
      (stableMapDMRealization_properties.{0} F n β).2.2.1⟩
  have hadd := firstChernChowOperationIter_add (stableMapDMRealization F n β) hZ
    (stableMapPsiPowerCotangentModule F n β hM
      (chosenStableMapMarkedCotangentPresentation F n β hM) i) 1 e m γ
  rw [LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β hM i (e + 1) m) γ,
    LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β hM i 1 (m - (e : ℤ)))
      (stableMapPsiPower F n β i e m γ),
    LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β hM i e m) γ, hadd]
  exact (lof_rationalChowReindex
    (show m - (((e + 1 : ℕ)) : ℤ) = m - (e : ℤ) - 1 by omega) _).symm

/-- The zeroth total psi power is the identity on homogeneous classes. -/
theorem matchInitialPsiTotalZeroLoF (i : Fin n) (m : ℤ)
    (γ : rationalChowGroup (stableMapDMRealization F n β).X m) :
    stableMapPsiPowerTotal F n β i 0
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
          m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        m γ := by
  rw [stableMapPsiPowerTotal_lof]
  exact matchInitialPsiPowerZeroLoF F n β i m γ

/-- The `(e+1)`-st total psi power is the first total psi power after the
`e`-th, on homogeneous classes. -/
theorem matchInitialPsiTotalSuccLoF (i : Fin n) (e : ℕ) (m : ℤ)
    (γ : rationalChowGroup (stableMapDMRealization F n β).X m) :
    stableMapPsiPowerTotal F n β i (e + 1)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
          m γ) =
      stableMapPsiPowerTotal F n β i 1
        (stableMapPsiPowerTotal F n β i e
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
            m γ)) := by
  rw [stableMapPsiPowerTotal_lof F n β i (e + 1) m γ,
    stableMapPsiPowerTotal_lof F n β i e m γ,
    stableMapPsiPowerTotal_lof F n β i 1 (m - (e : ℤ)) (stableMapPsiPower F n β i e m γ)]
  exact matchInitialPsiPowerSuccLoF F n β i e m γ

/-- A psi step on a singly supported degree family is the first psi power,
transported to the target degree. -/
theorem matchInitialStepSingleCast (j : Fin n) {a d : ℤ} (h : d = a - 1)
    (z : rationalChowGroup (stableMapDMRealization F n β).X a) :
    stableMapPsiPowerStep F n β j (Pi.single a z) d =
      rationalChowReindex (show a - ((1 : ℕ) : ℤ) = d by omega)
        (stableMapPsiPower F n β j 1 a z) := by
  subst h
  have hPi : ∀ {a b : ℤ} (h : b = a)
      (z : rationalChowGroup (stableMapDMRealization F n β).X a),
      (Pi.single a z) b =
        rationalChowReindex (X := (stableMapDMRealization F n β).X) h.symm z := by
    intro a b h z
    subst h
    rw [Pi.single_eq_same]
    exact (rationalChowReindex_rfl z).symm
  rw [stableMapPsiPowerStep_apply, hPi (show (a - 1) + 1 = a by ring) z,
    matchInitialPsiPowerReindex F n β j 1 (show a = (a - 1) + 1 by ring) z]
  convert (rationalChowReindex_trans_apply
    (congrArg (fun t => t - ((1 : ℕ) : ℤ)) (show a = (a - 1) + 1 by ring))
    (show ((a - 1) + 1) - ((1 : ℕ) : ℤ) = a - 1 by omega)
    (stableMapPsiPower F n β j 1 a z)) using 1
  · exact cast_eq_rationalChowReindex _ _

/-- The total virtual class is the inclusion of its component in the
descendant cycle dimension at exponent zero. -/
theorem matchInitialVirtualLoF :
    (virtualFundamentalClass F n β).classes =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        (descendantCycleDim F n (fun _ => 0) β)
        (virtualFundamentalClass F n β (descendantCycleDim F n (fun _ => 0) β)) := by
  haveI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose F.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose_spec
  have hgw : gwVirtualDimension F n β = descendantCycleDim F n (fun _ => 0) β := by
    rw [descendantCycleDim_eq]
    dsimp only
    rw [gwVirtualDimension_eq F
      (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose n β]
    simp
  rw [qrrFlowVirtualClass_lof F n β]
  dsimp only
  rw [hgw, DirectSum.lof_apply]

/-- The cotangent line at a surviving left mark, relabelled by the given
labelling of the glued marks. -/
theorem matchInitialLineLeft {s : ℕ} (I : Finset (Fin s)) (δ δ₂ : H₂(F))
    {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card + 2)) ≃ Fin (s + 1)}
    {lab : Fin I.card → Fin (s + 1)}
    (he : ∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = lab t)
    {Q : StackOver (Spec (.of ℂ))}
    {f : StackOver.Hom Q (stableMapDMRealization F (I.card + 1) δ)}
    {g : StackOver.Hom Q (stableMapDMRealization F (Iᶜ.card + 2) δ₂)}
    {p : StackOver.Hom Q (stableMapDMRealization F (s + 1) (δ + δ₂))}
    (G : OneNodeCutGluing F (Fin.last I.card) 0 e f g p)
    (hQ : IsDeligneMumford Q.X)
    (hX : IsDeligneMumford (stableMapDMRealization F (I.card + 1) δ).X)
    (hM : IsDeligneMumford (stableMapDMRealization F (s + 1) (δ + δ₂)).X)
    (t : Fin I.card) :
    Nonempty (rationalSectionPullbackTarget p.left hQ hM
        (stableMapPsiPowerCotangentModule F (s + 1) (δ + δ₂) hM
          (chosenStableMapMarkedCotangentPresentation F (s + 1) (δ + δ₂) hM) (lab t)) ≅
      rationalSectionPullbackTarget f.left hQ hX
        (stableMapPsiPowerCotangentModule F (I.card + 1) δ hX
          (chosenStableMapMarkedCotangentPresentation F (I.card + 1) δ hX) t.castSucc)) := by
  have h := G.line_left hQ hX hM ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩
  rw [he t] at h
  exact h

/-- The cotangent line at a surviving right mark, relabelled by the given
labelling of the glued marks. -/
theorem matchInitialLineRight {s : ℕ} (I : Finset (Fin s)) (δ δ₂ : H₂(F))
    {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card + 2)) ≃ Fin (s + 1)}
    {lab : Fin (Iᶜ.card + 1) → Fin (s + 1)}
    (he : ∀ t : Fin (Iᶜ.card + 1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = lab t)
    {Q : StackOver (Spec (.of ℂ))}
    {f : StackOver.Hom Q (stableMapDMRealization F (I.card + 1) δ)}
    {g : StackOver.Hom Q (stableMapDMRealization F (Iᶜ.card + 2) δ₂)}
    {p : StackOver.Hom Q (stableMapDMRealization F (s + 1) (δ + δ₂))}
    (G : OneNodeCutGluing F (Fin.last I.card) 0 e f g p)
    (hQ : IsDeligneMumford Q.X)
    (hX : IsDeligneMumford (stableMapDMRealization F (Iᶜ.card + 2) δ₂).X)
    (hM : IsDeligneMumford (stableMapDMRealization F (s + 1) (δ + δ₂)).X)
    (t : Fin (Iᶜ.card + 1)) :
    Nonempty (rationalSectionPullbackTarget p.left hQ hM
        (stableMapPsiPowerCotangentModule F (s + 1) (δ + δ₂) hM
          (chosenStableMapMarkedCotangentPresentation F (s + 1) (δ + δ₂) hM) (lab t)) ≅
      rationalSectionPullbackTarget g.left hQ hX
        (stableMapPsiPowerCotangentModule F (Iᶜ.card + 2) δ₂ hX
          (chosenStableMapMarkedCotangentPresentation F (Iᶜ.card + 2) δ₂ hX) t.succ)) := by
  have h := G.line_right hQ hX hM ⟨t.succ, Fin.succ_ne_zero t⟩
  rw [he t] at h
  exact h

/-- A total psi power at a surviving left mark slides through the matched
pairing on homogeneous inputs. -/
theorem matchInitialSlideLeftPower {s : ℕ} (I : Finset (Fin s)) (δ δ₂ : H₂(F))
    {Wst Tst Pst : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType Wst) (hT : IsSeparatedDMFiniteType Tst)
    (hP : IsSeparatedDMFiniteType Pst) (ι : StackOver.Hom Wst Tst)
    (test : StackOver.Hom Pst Tst) (N : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension N ι.left)
    (hX : IsSeparatedDMFiniteType (stableMapDMRealization F (I.card + 1) δ))
    (hX' : IsSeparatedDMFiniteType (stableMapDMRealization F (Iᶜ.card + 2) δ₂))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization F (s + 1) (δ + δ₂)))
    (x : StackOver.Hom Pst (stableMapDMRealization F (I.card + 1) δ))
    (y : StackOver.Hom Pst (stableMapDMRealization F (Iᶜ.card + 2) δ₂))
    (prod : IsTwoCartesian x.left y.left (stableMapDMRealization F (I.card + 1) δ).toBase
      (stableMapDMRealization F (Iᶜ.card + 2) δ₂).toBase)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct test ι))
    (f : StackOver.Hom (StackOver.twoFibreProduct test ι)
      (stableMapDMRealization F (I.card + 1) δ))
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst test ι).left.vcomp x.left) f.left))
    (p : StackOver.Hom (StackOver.twoFibreProduct test ι)
      (stableMapDMRealization F (s + 1) (δ + δ₂)))
    (hp : IsProperMorphismDMStacks hQ hM p)
    (K : CH[stableMapDMRealization F (I.card + 1) δ] →ₗ[ℚ]
      CH[stableMapDMRealization F (Iᶜ.card + 2) δ₂] →ₗ[ℚ]
      CH[stableMapDMRealization F (s + 1) (δ + δ₂)])
    (hK : ∀ (u v : ℤ) (α : rationalChowGroup (stableMapDMRealization F (I.card + 1) δ).X u)
        (η : rationalChowGroup (stableMapDMRealization F (Iᶜ.card + 2) δ₂).X v),
      K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η) =
        DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp
          (refinedGysin hW hT hP ι test N reg (u + v)
            ((bigJFixed_chow_product hX hX' hP x y prod u v).exists.choose α η))))
    (t : Fin I.card) (j : Fin (s + 1))
    (hline : Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
        (stableMapPsiPowerCotangentModule F (s + 1) (δ + δ₂) hM.1
          (chosenStableMapMarkedCotangentPresentation F (s + 1) (δ + δ₂) hM.1) j) ≅
      rationalSectionPullbackTarget f.left hQ.1 hX.1
        (stableMapPsiPowerCotangentModule F (I.card + 1) δ hX.1
          (chosenStableMapMarkedCotangentPresentation F (I.card + 1) δ hX.1) t.castSucc)))
    (e : ℕ) (u v : ℤ) (α : rationalChowGroup (stableMapDMRealization F (I.card + 1) δ).X u)
    (η : rationalChowGroup (stableMapDMRealization F (Iᶜ.card + 2) δ₂).X v) :
    stableMapPsiPowerTotal F (s + 1) (δ + δ₂) j e
        (K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η)) =
      K (stableMapPsiPowerTotal F (I.card + 1) δ t.castSucc e
        (DirectSum.lof ℚ ℤ _ u α)) (DirectSum.lof ℚ ℤ _ v η) := by
  have slide1 : ∀ (u v : ℤ) (α : rationalChowGroup (stableMapDMRealization F (I.card + 1) δ).X u)
      (η : rationalChowGroup (stableMapDMRealization F (Iᶜ.card + 2) δ₂).X v),
      stableMapPsiPowerTotal F (s + 1) (δ + δ₂) j 1
          (K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η)) =
        K (DirectSum.lof ℚ ℤ _ (u - 1)
          (stableMapPsiPower F (I.card + 1) δ t.castSucc 1 u α)) (DirectSum.lof ℚ ℤ _ v η) := by
    intro u v α η
    have htrr : stableMapPsiPowerStep F (s + 1) (δ + δ₂) j
        (Pi.single (u + v - (N : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
          (refinedGysin hW hT hP ι test N reg (u + v)
            ((bigJFixed_chow_product hX hX' hP x y prod u v).exists.choose α η)))) =
      Pi.single ((u - 1) + v - (N : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
        (refinedGysin hW hT hP ι test N reg _
          ((bigJFixed_chow_product hX hX' hP x y prod (u - 1) v).exists.choose
            (stableMapPsiPower F (I.card + 1) δ t.castSucc 1 u α) η))) :=
      trrMatch_left F (s + 1) (δ + δ₂) hW hT hP ι test N reg hQ hM p hp j (I.card + 1) δ
        hX hX' x y prod f cell t.castSucc hline u v α η
    have hcomp := congrFun htrr ((u - 1) + v - (N : ℤ))
    rw [matchInitialStepSingleCast F (s + 1) (δ + δ₂) j
      (show ((u - 1) + v - (N : ℤ)) = (u + v - (N : ℤ)) - 1 by ring) _,
      Pi.single_eq_same] at hcomp
    rw [hK u v α η,
      hK (u - 1) v (stableMapPsiPower F (I.card + 1) δ t.castSucc 1 u α) η,
      stableMapPsiPowerTotal_lof, ← hcomp, lof_rationalChowReindex]
  induction e generalizing u α with
  | zero =>
    rw [hK u v α η, matchInitialPsiTotalZeroLoF, matchInitialPsiTotalZeroLoF, hK u v α η]
  | succ e ih =>
    rw [hK u v α η, matchInitialPsiTotalSuccLoF F (s + 1) (δ + δ₂) j e, ← hK u v α η, ih,
      stableMapPsiPowerTotal_lof F (I.card + 1) δ t.castSucc e u α,
      slide1 (u - (e : ℤ)) v (stableMapPsiPower F (I.card + 1) δ t.castSucc e u α) η,
      matchInitialPsiTotalSuccLoF F (I.card + 1) δ t.castSucc e u α,
      stableMapPsiPowerTotal_lof F (I.card + 1) δ t.castSucc e u α,
      stableMapPsiPowerTotal_lof F (I.card + 1) δ t.castSucc 1 (u - (e : ℤ))
        (stableMapPsiPower F (I.card + 1) δ t.castSucc e u α)]
    rfl

/-- A total psi power at a surviving right mark slides through the matched
pairing on homogeneous inputs. -/
theorem matchInitialSlideRightPower {s : ℕ} (I : Finset (Fin s)) (δ δ₂ : H₂(F))
    {Wst Tst Pst : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType Wst) (hT : IsSeparatedDMFiniteType Tst)
    (hP : IsSeparatedDMFiniteType Pst) (ι : StackOver.Hom Wst Tst)
    (test : StackOver.Hom Pst Tst) (N : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension N ι.left)
    (hX : IsSeparatedDMFiniteType (stableMapDMRealization F (I.card + 1) δ))
    (hX' : IsSeparatedDMFiniteType (stableMapDMRealization F (Iᶜ.card + 2) δ₂))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization F (s + 1) (δ + δ₂)))
    (x : StackOver.Hom Pst (stableMapDMRealization F (I.card + 1) δ))
    (y : StackOver.Hom Pst (stableMapDMRealization F (Iᶜ.card + 2) δ₂))
    (prod : IsTwoCartesian x.left y.left (stableMapDMRealization F (I.card + 1) δ).toBase
      (stableMapDMRealization F (Iᶜ.card + 2) δ₂).toBase)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct test ι))
    (g : StackOver.Hom (StackOver.twoFibreProduct test ι)
      (stableMapDMRealization F (Iᶜ.card + 2) δ₂))
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst test ι).left.vcomp y.left) g.left))
    (p : StackOver.Hom (StackOver.twoFibreProduct test ι)
      (stableMapDMRealization F (s + 1) (δ + δ₂)))
    (hp : IsProperMorphismDMStacks hQ hM p)
    (K : CH[stableMapDMRealization F (I.card + 1) δ] →ₗ[ℚ]
      CH[stableMapDMRealization F (Iᶜ.card + 2) δ₂] →ₗ[ℚ]
      CH[stableMapDMRealization F (s + 1) (δ + δ₂)])
    (hK : ∀ (u v : ℤ) (α : rationalChowGroup (stableMapDMRealization F (I.card + 1) δ).X u)
        (η : rationalChowGroup (stableMapDMRealization F (Iᶜ.card + 2) δ₂).X v),
      K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η) =
        DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp
          (refinedGysin hW hT hP ι test N reg (u + v)
            ((bigJFixed_chow_product hX hX' hP x y prod u v).exists.choose α η))))
    (t : Fin (Iᶜ.card + 1)) (j : Fin (s + 1))
    (hline : Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
        (stableMapPsiPowerCotangentModule F (s + 1) (δ + δ₂) hM.1
          (chosenStableMapMarkedCotangentPresentation F (s + 1) (δ + δ₂) hM.1) j) ≅
      rationalSectionPullbackTarget g.left hQ.1 hX'.1
        (stableMapPsiPowerCotangentModule F (Iᶜ.card + 2) δ₂ hX'.1
          (chosenStableMapMarkedCotangentPresentation F (Iᶜ.card + 2) δ₂ hX'.1) t.succ)))
    (e : ℕ) (u v : ℤ) (α : rationalChowGroup (stableMapDMRealization F (I.card + 1) δ).X u)
    (η : rationalChowGroup (stableMapDMRealization F (Iᶜ.card + 2) δ₂).X v) :
    stableMapPsiPowerTotal F (s + 1) (δ + δ₂) j e
        (K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η)) =
      K (DirectSum.lof ℚ ℤ _ u α) (stableMapPsiPowerTotal F (Iᶜ.card + 2) δ₂ t.succ e
        (DirectSum.lof ℚ ℤ _ v η)) := by
  have slide1 : ∀ (u v : ℤ) (α : rationalChowGroup (stableMapDMRealization F (I.card + 1) δ).X u)
      (η : rationalChowGroup (stableMapDMRealization F (Iᶜ.card + 2) δ₂).X v),
      stableMapPsiPowerTotal F (s + 1) (δ + δ₂) j 1
          (K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η)) =
        K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ (v - 1)
          (stableMapPsiPower F (Iᶜ.card + 2) δ₂ t.succ 1 v η)) := by
    intro u v α η
    have htrr : stableMapPsiPowerStep F (s + 1) (δ + δ₂) j
        (Pi.single (u + v - (N : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
          (refinedGysin hW hT hP ι test N reg (u + v)
            ((bigJFixed_chow_product hX hX' hP x y prod u v).exists.choose α η)))) =
      Pi.single (u + (v - 1) - (N : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
        (refinedGysin hW hT hP ι test N reg _
          ((bigJFixed_chow_product hX hX' hP x y prod u (v - 1)).exists.choose α
            (stableMapPsiPower F (Iᶜ.card + 2) δ₂ t.succ 1 v η)))) :=
      trrMatch_right F (s + 1) (δ + δ₂) hW hT hP ι test N reg hQ hM p hp j (Iᶜ.card + 2) δ₂
        hX hX' x y prod g cell t.succ hline u v α η
    have hcomp := congrFun htrr (u + (v - 1) - (N : ℤ))
    rw [matchInitialStepSingleCast F (s + 1) (δ + δ₂) j
      (show (u + (v - 1) - (N : ℤ)) = (u + v - (N : ℤ)) - 1 by ring) _,
      Pi.single_eq_same] at hcomp
    rw [hK u v α η,
      hK u (v - 1) α (stableMapPsiPower F (Iᶜ.card + 2) δ₂ t.succ 1 v η),
      stableMapPsiPowerTotal_lof, ← hcomp, lof_rationalChowReindex]
  induction e generalizing u α with
  | zero =>
    rw [hK u v α η, matchInitialPsiTotalZeroLoF, matchInitialPsiTotalZeroLoF, hK u v α η]
  | succ e ih =>
    rw [hK u v α η, matchInitialPsiTotalSuccLoF F (s + 1) (δ + δ₂) j e, ← hK u v α η, ih,
      stableMapPsiPowerTotal_lof F (Iᶜ.card + 2) δ₂ t.succ e v η,
      slide1 u (v - (e : ℤ)) α (stableMapPsiPower F (Iᶜ.card + 2) δ₂ t.succ e v η),
      matchInitialPsiTotalSuccLoF F (Iᶜ.card + 2) δ₂ t.succ e v η,
      stableMapPsiPowerTotal_lof F (Iᶜ.card + 2) δ₂ t.succ e v η,
      stableMapPsiPowerTotal_lof F (Iᶜ.card + 2) δ₂ t.succ 1 (v - (e : ℤ))
        (stableMapPsiPower F (Iᶜ.card + 2) δ₂ t.succ e v η)]
    rfl

/-- Extend a homogeneous left slide to all inputs by linearity in both
arguments. -/
theorem matchInitialExtendLeft {X X' M : StackOver (Spec (.of ℂ))} {ι : Type*}
    (K : CH[X] →ₗ[ℚ] CH[X'] →ₗ[ℚ] CH[M]) (PL : ι → ℕ → Module.End ℚ CH[X])
    (PM : ι → ℕ → Module.End ℚ CH[M])
    (h : ∀ (t : ι) (e : ℕ) (u : ℤ) (α : rationalChowGroup X.X u) (v : ℤ)
        (η : rationalChowGroup X'.X v),
      PM t e (K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η)) =
        K (PL t e (DirectSum.lof ℚ ℤ _ u α)) (DirectSum.lof ℚ ℤ _ v η))
    (t : ι) (e : ℕ) (a : CH[X]) (b : CH[X']) :
    PM t e (K a b) = K (PL t e a) b := by
  have key : ∀ (u : ℤ) (α : rationalChowGroup X.X u) (b' : CH[X']),
      PM t e (K (DirectSum.lof ℚ ℤ _ u α) b') = K (PL t e (DirectSum.lof ℚ ℤ _ u α)) b' := by
    intro u α b'
    have hmap : (PM t e).comp (K (DirectSum.lof ℚ ℤ _ u α)) =
        K (PL t e (DirectSum.lof ℚ ℤ _ u α)) := by
      apply DirectSum.linearMap_ext
      intro v
      apply LinearMap.ext
      intro η
      simp only [LinearMap.comp_apply]
      exact h t e u α v η
    exact LinearMap.congr_fun hmap b'
  have hmap2 : (PM t e).comp (K.flip b) = (K.flip b).comp (PL t e) := by
    apply DirectSum.linearMap_ext
    intro u
    apply LinearMap.ext
    intro α
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    exact key u α b
  exact LinearMap.congr_fun hmap2 a

/-- Extend a homogeneous right slide to all inputs by linearity in both
arguments. -/
theorem matchInitialExtendRight {X X' M : StackOver (Spec (.of ℂ))} {ι : Type*}
    (K : CH[X] →ₗ[ℚ] CH[X'] →ₗ[ℚ] CH[M]) (PR : ι → ℕ → Module.End ℚ CH[X'])
    (PM : ι → ℕ → Module.End ℚ CH[M])
    (h : ∀ (t : ι) (e : ℕ) (u : ℤ) (α : rationalChowGroup X.X u) (v : ℤ)
        (η : rationalChowGroup X'.X v),
      PM t e (K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η)) =
        K (DirectSum.lof ℚ ℤ _ u α) (PR t e (DirectSum.lof ℚ ℤ _ v η)))
    (t : ι) (e : ℕ) (a : CH[X]) (b : CH[X']) :
    PM t e (K a b) = K a (PR t e b) := by
  have key : ∀ (v : ℤ) (η : rationalChowGroup X'.X v) (a' : CH[X]),
      PM t e (K a' (DirectSum.lof ℚ ℤ _ v η)) = K a' (PR t e (DirectSum.lof ℚ ℤ _ v η)) := by
    intro v η a'
    have hmap : (PM t e).comp (K.flip (DirectSum.lof ℚ ℤ _ v η)) =
        K.flip (PR t e (DirectSum.lof ℚ ℤ _ v η)) := by
      apply DirectSum.linearMap_ext
      intro u
      apply LinearMap.ext
      intro α
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      exact h t e u α v η
    exact LinearMap.congr_fun hmap a'
  have hmap2 : (PM t e).comp (K a) = (K a).comp (PR t e) := by
    apply DirectSum.linearMap_ext
    intro v
    apply LinearMap.ext
    intro η
    simp only [LinearMap.comp_apply]
    exact key v η a
  exact LinearMap.congr_fun hmap2 b

/-- A list of left slides passes through the first argument of the pairing. -/
theorem matchInitialProdLeft {X X' M : StackOver (Spec (.of ℂ))} {ι : Type*}
    (K : CH[X] →ₗ[ℚ] CH[X'] →ₗ[ℚ] CH[M]) (PL : ι → ℕ → Module.End ℚ CH[X])
    (PM : ι → ℕ → Module.End ℚ CH[M]) (w : ι → ℕ)
    (h : ∀ (t : ι) (e : ℕ) (a : CH[X]) (b : CH[X']), PM t e (K a b) = K (PL t e a) b)
    (l : List ι) (x : CH[X]) (b : CH[X']) :
    K (((l.map fun t => PL t (w t)).prod) x) b =
      ((l.map fun t => PM t (w t)).prod) (K x b) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [← h, ih]

/-- A list of right slides passes through the second argument of the pairing. -/
theorem matchInitialProdRight {X X' M : StackOver (Spec (.of ℂ))} {ι : Type*}
    (K : CH[X] →ₗ[ℚ] CH[X'] →ₗ[ℚ] CH[M]) (PR : ι → ℕ → Module.End ℚ CH[X'])
    (PM : ι → ℕ → Module.End ℚ CH[M]) (w : ι → ℕ)
    (h : ∀ (t : ι) (e : ℕ) (a : CH[X]) (b : CH[X']), PM t e (K a b) = K a (PR t e b))
    (l : List ι) (a : CH[X]) (y : CH[X']) :
    K a (((l.map fun t => PR t (w t)).prod) y) =
      ((l.map fun t => PM t (w t)).prod) (K a y) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [← h, ih]

end HodgeAtoms
