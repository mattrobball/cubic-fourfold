module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.chow_pushforward_square_iso
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_proper_prism
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_chart_zero_fibre
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_cover_over_map
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_cover_push_surjective
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_unit_push
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.rational_chow_hom_ext
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.scheme_proper_stack_map
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs

/-! # The supported Cartier intersection commutes with proper push-forward -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The stack over `B` of a scheme over `B`. -/
local notation "stackOf" Z => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- The stack map of a composite of scheme maps. -/
private theorem schemeStackMap_comp_vcomp {U V W : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) :
    schemeStackMap (a ≫ b) = (schemeStackMap a).vcomp (schemeStackMap b) :=
  strongTrans_eq_of_pt (P := yoneda.obj W) fun _ _ => rfl

/-- If `v ≫ p` and `u ≫ f` are isomorphic and `p ≫ t` is the stack map of `τ`, then the function
`u ≫ f ≫ t` is `v ≫ τ`. -/
private theorem parameter_eq_of_square {S T A : Scheme.{u}} {D D' : StackInGroupoids.{u}}
    (v : S ⟶ T) (p : StackInGroupoids.Hom (schemeStack T) D)
    (u : StackInGroupoids.Hom (schemeStack S) D') (f : StackInGroupoids.Hom D' D)
    (t : StackInGroupoids.Hom D (schemeStack A))
    (h : Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap v).vcomp p) (u.vcomp f)))
    (τ : T ⟶ A) (hτ : p.vcomp t = schemeStackMap τ) (τ' : S ⟶ A)
    (hτ' : u.vcomp (f.vcomp t) = schemeStackMap τ') : τ' = v ≫ τ := by
  obtain ⟨e⟩ := h
  let v' : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    schemeStackMap v
  let p' : (schemeStack T).toSchPseudofunctor ⟶ D.toSchPseudofunctor := p
  let u' : (schemeStack S).toSchPseudofunctor ⟶ D'.toSchPseudofunctor := u
  let f' : D'.toSchPseudofunctor ⟶ D.toSchPseudofunctor := f
  let t' : D.toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor := t
  have e₁ : u' ≫ f' ≫ t' ≅ v' ≫ p' ≫ t' :=
    (α_ u' f' t').symm ≪≫ Bicategory.whiskerRightIso e.symm t' ≪≫ α_ v' p' t'
  have h₁ : u' ≫ f' ≫ t' = schemeStackMap τ' := hτ'
  have h₂ : v' ≫ p' ≫ t' = schemeStackMap (v ≫ τ) :=
    (congrArg (fun k : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor =>
      v' ≫ k) hτ).trans (schemeStackMap_comp_vcomp v τ).symm
  exact eq_of_schemeStackMap_iso (eqToIso h₁.symm ≪≫ e₁ ≪≫ eqToIso h₂)

/-- **The supported Cartier intersection commutes with proper push-forward.** Let `t` be a flat
function on `D` with zero fibre `C`, let `f : D' → D` be proper, let `C'` be the zero fibre of
`t' = t ∘ f`, and let `f₀ : C' → C` be the induced map. Then the intersections `δ` and `δ'` with
`C` and `C'` satisfy `δ ∘ f_* = f₀_* ∘ δ'`. -/
theorem principalCartierChowIntersection_properPushforward
    {K : Type u} [Field K] {D D' : StackOver (Spec (CommRingCat.of K))}
    (hD : IsSeparatedDMFiniteType D) (hD' : IsSeparatedDMFiniteType D')
    (C : ClosedSubstack D.X) (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (hCproper : IsProperMorphismDMStacks hC hD (C.inclusionOver D))
    (C' : ClosedSubstack D'.X) (hC' : IsSeparatedDMFiniteType (C'.toStackOver D'))
    (hC'proper : IsProperMorphismDMStacks hC' hD' (C'.inclusionOver D'))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (.of K))))
    (hflat : IsFlatMorphismDMStacks t)
    (hzero : ∃ z : StackInGroupoids.Hom C.toStack (schemeStack (Spec (.of K))),
      IsTwoCartesian z (C.inclusionOver D).left
        (schemeStackMap (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ => 0)) t)
    (t' : StackInGroupoids.Hom D'.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (.of K))))
    (hflat' : IsFlatMorphismDMStacks t')
    (hzero' : ∃ z : StackInGroupoids.Hom C'.toStack (schemeStack (Spec (.of K))),
      IsTwoCartesian z (C'.inclusionOver D').left
        (schemeStackMap (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ => 0)) t')
    (f : StackOver.Hom D' D) (hf : IsProperMorphismDMStacks hD' hD f)
    (ht : t' = f.left.vcomp t)
    (f₀ : StackOver.Hom (C'.toStackOver D') (C.toStackOver D))
    (hf₀ : IsProperMorphismDMStacks hC' hC f₀)
    (hcart₀ : IsTwoCartesian f₀.left (C'.inclusionOver D').left
      (C.inclusionOver D).left f.left)
    (a : ℤ)
    (δ : rationalChowGroup D.X (a + 1) →ₗ[ℚ] rationalChowGroup C.toStack a)
    (hδ : δ.comp (chowProperPushforward K (a + 1) hC hD (C.inclusionOver D) hCproper) = 0 ∧
      ∀ V : IntegralSubstack.IntegralClosedSubstack D,
        V.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) → 0 ≤ a + 1 →
          let cl := closedSubstackFundamentalChowClass D hD V.W (a + 1)
          (V.W ≤ C → δ cl = 0) ∧
          (¬ V.W ≤ C →
            ∃ F : ClosedSubstack C.toStack,
            ∃ g : StackInGroupoids.Hom F.toStack V.W.toStack,
              IsTwoCartesian g (F.inclusionOver (C.toStackOver D)).left
                (V.W.inclusionOver D).left (C.inclusionOver D).left ∧
              δ cl = closedSubstackFundamentalChowClass (C.toStackOver D) hC F a))
    (δ' : rationalChowGroup D'.X (a + 1) →ₗ[ℚ] rationalChowGroup C'.toStack a)
    (hδ' : δ'.comp (chowProperPushforward K (a + 1) hC' hD'
        (C'.inclusionOver D') hC'proper) = 0 ∧
      ∀ V : IntegralSubstack.IntegralClosedSubstack D',
        V.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) → 0 ≤ a + 1 →
          let cl := closedSubstackFundamentalChowClass D' hD' V.W (a + 1)
          (V.W ≤ C' → δ' cl = 0) ∧
          (¬ V.W ≤ C' →
            ∃ F : ClosedSubstack C'.toStack,
            ∃ g : StackInGroupoids.Hom F.toStack V.W.toStack,
              IsTwoCartesian g (F.inclusionOver (C'.toStackOver D')).left
                (V.W.inclusionOver D').left (C'.inclusionOver D').left ∧
              δ' cl = closedSubstackFundamentalChowClass (C'.toStackOver D') hC' F a)) :
    δ.comp (chowProperPushforward K (a + 1) hD' hD f hf) =
      (chowProperPushforward K a hC' hC f₀ hf₀).comp δ' := by
  classical
  obtain ⟨z, hz⟩ := hzero
  obtain ⟨z', hz'⟩ := hzero'
  obtain ⟨T, S, p, u, v, hpc, huc, hv, hcell⟩ :=
    exists_finiteSurjectiveCovers_over_proper hD hD' f hf
  have : IsSeparated T.hom := hpc.2.2.2.1
  have hTft : LocallyOfFiniteType T.hom := hpc.2.2.2.2.1
  have : QuasiCompact T.hom := hpc.2.2.2.2.2.1
  have : IsSeparated S.hom := huc.2.2.2.1
  have hSft : LocallyOfFiniteType S.hom := huc.2.2.2.2.1
  have : QuasiCompact S.hom := huc.2.2.2.2.2.1
  have hTn : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have hSn : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  have hT : IsSeparatedDMFiniteType (stackOf T) := schemeStackOver_dm_ft T
  have hS : IsSeparatedDMFiniteType (stackOf S) := schemeStackOver_dm_ft S
  have hpf := finiteSurjectiveCover_representable hpc
  have huf := finiteSurjectiveCover_representable huc
  have hp := finiteSurjectiveCover_isProper hpc hT hD
  have hu := finiteSurjectiveCover_isProper huc hS hD'
  obtain ⟨vS, hvS, hvSp⟩ := exists_properStackMap_of_isProper v hS hT
  obtain ⟨τ, hτ, hI, q, hq, hqp, hcart⟩ := exists_finiteChart_zeroFibre C hC t z hz T.hom p hpf
  obtain ⟨τ', hτ', hI', q', hq', hqp', hcart'⟩ :=
    exists_finiteChart_zeroFibre C' hC' t' z' hz' S.hom u huf
  obtain rfl : τ' = v.left ≫ τ :=
    parameter_eq_of_square v.left p.left u.left f.left t hcell τ hτ τ' (ht ▸ hτ')
  obtain ⟨w, hw, hwι, hgys⟩ := exists_zeroScheme_map_gysin v τ a
  obtain ⟨wS, hwS, hwSp⟩ := exists_properStackMap_of_isProper w hI' hI
  -- the two ways around from the zero scheme on `S` to `C` agree
  have hprism : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (q'.left.vcomp f₀.left) (wS.left.vcomp q.left)) := by
    rw [hwS]
    refine nonempty_iso_of_prism (fun ⟨b⟩ => closedSubstack_inclusionOver_fullyFaithful D C b)
      hcart₀.twoCell ⟨eqToIso hqp'⟩ hcell ⟨eqToIso ?_⟩ ⟨eqToIso hqp⟩
    exact (schemeStackMap_comp_vcomp _ _).symm.trans
      ((congrArg schemeStackMap hwι.symm).trans (schemeStackMap_comp_vcomp _ _))
  -- the statement on classes pushed forward from `S`
  have key : (δ.comp (chowProperPushforward K (a + 1) hD' hD f hf)).comp
        (chowProperPushforward K (a + 1) hS hD' u hu) =
      ((chowProperPushforward K a hC' hC f₀ hf₀).comp δ').comp
        (chowProperPushforward K (a + 1) hS hD' u hu) := by
    refine rationalChow_hom_ext_public fun c => ?_
    let gS := (v.left ≫ τ).appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
    let IS := Stacks.Divisors.zeroScheme S.left
      (Stacks.AlgebraicGeometry.Scheme.unitModule S.left) gS
    let gT := τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
    let IT := Stacks.Divisors.zeroScheme T.left
      (Stacks.AlgebraicGeometry.Scheme.unitModule T.left) gT
    let XS : Over (Spec (.of K)) := Over.mk (IS.subschemeι ≫ S.hom)
    let XT : Over (Spec (.of K)) := Over.mk (IT.subschemeι ≫ T.hom)
    have hXS : LocallyOfFiniteType XS.hom :=
      inferInstanceAs (LocallyOfFiniteType (IS.subschemeι ≫ S.hom))
    have hXT : LocallyOfFiniteType XT.hom :=
      inferInstanceAs (LocallyOfFiniteType (IT.subschemeι ≫ T.hom))
    have : IsLocallyNoetherian XS.left := LocallyOfFiniteType.isLocallyNoetherian XS.hom
    have : IsLocallyNoetherian XT.left := LocallyOfFiniteType.isLocallyNoetherian XT.hom
    let : T.left.Over (Spec (.of K)) := ⟨T.hom⟩
    let : S.left.Over (Spec (.of K)) := ⟨S.hom⟩
    let : XT.left.Over (Spec (.of K)) := ⟨XT.hom⟩
    let : XS.left.Over (Spec (.of K)) := ⟨XS.hom⟩
    let : v.left.IsOver (Spec (.of K)) := ⟨Over.w v⟩
    let : w.left.IsOver (Spec (.of K)) := ⟨Over.w w⟩
    let : LocallyOfFiniteType (T.left ↘ Spec (.of K)) := hTft
    let : LocallyOfFiniteType (S.left ↘ Spec (.of K)) := hSft
    let : LocallyOfFiniteType (XT.left ↘ Spec (.of K)) := hXT
    let : LocallyOfFiniteType (XS.left ↘ Spec (.of K)) := hXS
    let b := (exists_addEquiv_chowGroup_schemeStack K S.left (a + 1)).choose c
    let γ := (tauCeti_chowEquiv XS.hom a).symm
      (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) S.hom a
        (Stacks.AlgebraicGeometry.Scheme.unitModule S.left) gS (tauCeti_chowEquiv S.hom (a + 1) b))
    have hγ : tauCeti_chowEquiv XS.hom a γ =
        Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) S.hom a
          (Stacks.AlgebraicGeometry.Scheme.unitModule S.left) gS
          (tauCeti_chowEquiv S.hom (a + 1) b) := AddEquiv.apply_symm_apply _ _
    let x : rationalChowGroup (schemeStack S.left) (a + 1) := (1 : ℚ) ⊗ₜ[ℤ] c
    let y : rationalChowGroup (schemeStack XS.left) a :=
      (1 : ℚ) ⊗ₜ[ℤ] (exists_addEquiv_chowGroup_schemeStack K XS.left a).choose.symm γ
    have hx : LinearMap.lTensor ℚ (exists_addEquiv_chowGroup_schemeStack K S.left
        (a + 1)).choose.toAddMonoidHom.toIntLinearMap x = (1 : ℚ) ⊗ₜ[ℤ] b :=
      LinearMap.lTensor_tmul _ _ _ _
    have hy : LinearMap.lTensor ℚ (exists_addEquiv_chowGroup_schemeStack K XS.left
        a).choose.toAddMonoidHom.toIntLinearMap y = (1 : ℚ) ⊗ₜ[ℤ] γ :=
      (LinearMap.lTensor_tmul _ _ _ _).trans
        (congrArg (fun k => (1 : ℚ) ⊗ₜ[ℤ] k) (AddEquiv.apply_symm_apply _ _))
    have hx' : LinearMap.lTensor ℚ (exists_addEquiv_chowGroup_schemeStack K T.left
        (a + 1)).choose.toAddMonoidHom.toIntLinearMap
          (chowProperPushforward K (a + 1) hS hT vS hvSp x) =
        (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map K v.left b :=
      (schemeStack_chowProperPushforward K S T v (a + 1) hS hT vS hvS hvSp x).trans
        ((congrArg _ hx).trans (LinearMap.lTensor_tmul _ _ _ _))
    have hy' : LinearMap.lTensor ℚ (exists_addEquiv_chowGroup_schemeStack K XT.left
        a).choose.toAddMonoidHom.toIntLinearMap
          (chowProperPushforward K a hI' hI wS hwSp y) =
        (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map K w.left γ :=
      (schemeStack_chowProperPushforward K XS XT w a hI' hI wS hwS hwSp y).trans
        ((congrArg _ hy).trans (LinearMap.lTensor_tmul _ _ _ _))
    have h₁ : δ (chowProperPushforward K (a + 1) hT hD p hp
          (chowProperPushforward K (a + 1) hS hT vS hvSp x)) =
        chowProperPushforward K a hI hC q hq (chowProperPushforward K a hI' hI wS hwSp y) :=
      principalCartierChowIntersection_chart hD C hC hCproper t hflat z hz a δ hδ T hT p hp hpf τ hτ
        hI q hq hcart _ _ (hgys b γ hγ) _ _ hx' hy'
    have h₂ : δ' (chowProperPushforward K (a + 1) hS hD' u hu x) =
        chowProperPushforward K a hI' hC' q' hq' y :=
      principalCartierChowIntersection_chart hD' C' hC' hC'proper t' hflat' z' hz' a δ' hδ' S hS u hu
        huf (v.left ≫ τ) hτ' hI' q' hq' hcart' b γ hγ x y hx hy
    have e₁ : (chowProperPushforward K (a + 1) hD' hD f hf).comp
          (chowProperPushforward K (a + 1) hS hD' u hu) =
        (chowProperPushforward K (a + 1) hT hD p hp).comp
          (chowProperPushforward K (a + 1) hS hT vS hvSp) := by
      refine chowProperPushforward_square_of_iso hS hD' hT hD u f vS p hu hf hvSp hp ?_ (a + 1)
      rw [hvS]
      exact hcell.map Iso.symm
    have e₂ : (chowProperPushforward K a hC' hC f₀ hf₀).comp
          (chowProperPushforward K a hI' hC' q' hq') =
        (chowProperPushforward K a hI hC q hq).comp
          (chowProperPushforward K a hI' hI wS hwSp) :=
      chowProperPushforward_square_of_iso hI' hC' hI hC q' f₀ wS q hq' hf₀ hwSp hq hprism a
    exact (congrArg δ (LinearMap.congr_fun e₁ x)).trans (h₁.trans
      ((LinearMap.congr_fun e₂ y).symm.trans
        (congrArg (chowProperPushforward K a hC' hC f₀ hf₀) h₂.symm)))
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ :=
    chowProperPushforward_surjective_of_finiteSurjectiveCover hD' S u huc hS hu (a + 1) y
  exact LinearMap.congr_fun key x

end HodgeAtoms.Stack
