module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.stacks_cap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern.scheme_point_pullback
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_chart_zero_fibre
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.rational_chow_hom_ext
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_scheme
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.rational_chow_finsupp_ext
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_cover_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_representable_comp
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-! # The supported Cartier intersection commutes with the first Chern class -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open HodgeAtoms.Stack.IntegralSubstack
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward commutes with transport along an equality of degrees. -/
theorem rationalChowReindex_properPushforward {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    {m n : ℤ} (h : m = n) (x : rationalChowGroup X.X m) :
    rationalChowReindex h (chowProperPushforward K m hX hY p hp x) =
      chowProperPushforward K n hX hY p hp (rationalChowReindex h x) := by
  subst h
  rfl

/-- A linear map out of a rational Chow group is determined by the integral classes. -/
private theorem rationalChow_hom_ext {X : StackInGroupoids.{u}} {m : ℤ} {A : Type*} [AddCommGroup A]
    [Module ℚ A] {F G : rationalChowGroup X m →ₗ[ℚ] A}
    (h : ∀ c : ChowGroup X m, F ((1 : ℚ) ⊗ₜ[ℤ] c) = G ((1 : ℚ) ⊗ₜ[ℤ] c)) : F = G :=
  rationalChow_hom_ext_public h

/-- Let `δ` be the intersection with the zero fibre `C` of a flat function on `D`, and `B` a rank-one
module on `D`. Then `δ (c₁(B) ∩ x) = c₁(B|_C) ∩ δ x`. -/
theorem principalCartierChowIntersection_firstChern
    {K : Type u} [Field K] {D : StackOver (Spec (CommRingCat.of K))}
    (hD : IsSeparatedDMFiniteType D) (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (hproper : IsProperMorphismDMStacks hC hD (C.inclusionOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (.of K))))
    (hflat : IsFlatMorphismDMStacks t)
    (z : StackInGroupoids.Hom C.toStack (schemeStack (Spec (.of K))))
    (hz : IsTwoCartesian z (C.inclusionOver D).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ => 0)) t)
    (δ : ∀ a : ℤ, rationalChowGroup D.X (a + 1) →ₗ[ℚ] rationalChowGroup C.toStack a)
    (hδ : ∀ a : ℤ, (δ a).comp (chowProperPushforward K (a + 1) hC hD (C.inclusionOver D) hproper) = 0 ∧
      ∀ V : IntegralSubstack.IntegralClosedSubstack D,
        V.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) → 0 ≤ a + 1 →
          let cl := closedSubstackFundamentalChowClass D hD V.W (a + 1)
          (V.W ≤ C → δ a cl = 0) ∧
          (¬ V.W ≤ C →
            ∃ F : ClosedSubstack C.toStack,
            ∃ f : StackInGroupoids.Hom F.toStack V.W.toStack,
              IsTwoCartesian f (F.inclusionOver (C.toStackOver D)).left
                (V.W.inclusionOver D).left (C.inclusionOver D).left ∧
              δ a cl = closedSubstackFundamentalChowClass (C.toStackOver D) hC F a))
    (B : StackFiniteLocallyFreeModule D.X)
    (hB : ∀ (x : D.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (B.pullback x).rank s = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf D.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (C.toStackOver D).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (C.inclusionOver D).left B))]
    (b : ℤ) (x : rationalChowGroup D.X (b + 1 + 1)) :
    δ b (rationalChowReindex (by omega : b + 1 + 1 - 1 = b + 1)
        (firstChernChowOperation D hD (stackFiniteLocallyFree_toEtale B) (b + 1 + 1) x)) =
      rationalChowReindex (by omega : b + 1 - 1 = b)
        (firstChernChowOperation (C.toStackOver D) hC
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (C.inclusionOver D).left B))
          (b + 1) (δ (b + 1) x)) := by
  classical
  let L := (δ b).comp ((rationalChowReindex (X := D.X) (by omega : b + 1 + 1 - 1 = b + 1)).comp
    (firstChernChowOperation D hD (stackFiniteLocallyFree_toEtale B) (b + 1 + 1)))
  let R := ((rationalChowReindex (X := C.toStack) (by omega : b + 1 - 1 = b)).comp
    (firstChernChowOperation (C.toStackOver D) hC
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (C.inclusionOver D).left B))
      (b + 1))).comp (δ (b + 1))
  suffices hLR : L = R from LinearMap.congr_fun hLR x
  -- The statement on classes pushed forward from a finite scheme chart.
  have chart : ∀ (Z : Over (Spec (CommRingCat.of K))) [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
      [QuasiCompact Z.hom]
      (hX : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) D)
      (hp : IsProperMorphismDMStacks hX hD p)
      (_ : IsRepresentableWith
        (fun {Y : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Y ⟶ yoneda.obj T) =>
          ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q))) p.left),
      L.comp (chowProperPushforward K (b + 1 + 1) hX hD p hp) =
        R.comp (chowProperPushforward K (b + 1 + 1) hX hD p hp) := by
    intro Z _ hZft _ hX p hp hfin
    have hNoeth : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
    obtain ⟨τ, hτ, hI, q, hq, hqp, hcart⟩ := exists_finiteChart_zeroFibre C hC t z hz Z.hom p hfin
    refine rationalChow_hom_ext fun c => ?_
    let g := τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
    let I := Stacks.Divisors.zeroScheme Z.left (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g
    have hINoeth : IsLocallyNoetherian I.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ Z.hom)
    letI : Z.left.Over (Spec (CommRingCat.of K)) := ⟨Z.hom⟩
    letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of K)) := hZft
    letI : LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
    let ZI : Over (Spec (CommRingCat.of K)) := Over.mk (I.subschemeι ≫ Z.hom)
    have : IsLocallyNoetherian ZI.left := hINoeth
    have : LocallyOfFiniteType ZI.hom := inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
    -- The line bundle on the chart and on its zero scheme.
    let BZ : StackFiniteLocallyFreeModule
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X :=
      stackFiniteLocallyFree_pullback p.left B
    let BC : StackFiniteLocallyFreeModule (C.toStackOver D).X :=
      stackFiniteLocallyFree_pullback (C.inclusionOver D).left B
    let BI : StackFiniteLocallyFreeModule
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (I.subschemeι ≫ Z.hom)))).X :=
      stackFiniteLocallyFree_pullback q.left BC
    have hBZ1 : ∀ (x : (StackOver.ofAlgSpace (Over.mk
        (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (s : x.base),
        (BZ.pullback x).rank s = 1 := fun x s =>
      hB ((Pseudofunctor.CoGrothendieck.map p.left).obj x) s
    have hBI1 : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map
        (I.subschemeι ≫ Z.hom)))).X.toSchPseudofunctor.CoGrothendieck) (s : x.base),
        (BI.pullback x).rank s = 1 := fun x s =>
      hB ((Pseudofunctor.CoGrothendieck.map (C.inclusionOver D).left).obj
        ((Pseudofunctor.CoGrothendieck.map q.left).obj x)) s
    have hBZ : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale BZ) :=
      etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale BZ)
        (stackFiniteLocallyFree_toEtale_hasRank hX.1 BZ 1 hBZ1)
    have hBI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map (I.subschemeι ≫ Z.hom)))).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale BI) :=
      etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale BI)
        (stackFiniteLocallyFree_toEtale_hasRank hI.1 BI 1 hBI1)
    let N := (BZ.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj
    have hN : SheafOfModules.isInvertible Z.left N :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).2
        fun s => hBZ1 ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩ s
    let NI := (Scheme.Modules.pullback I.subschemeι).obj N
    have hNI : SheafOfModules.isInvertible I.subscheme NI := inferInstance
    have hNs := HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible N hN
    obtain ⟨e⟩ := stackFiniteLocallyFree_schemePoint_pullback (C.inclusionOver D).left p.left q.left
      I.subschemeι hqp B
    -- Cycles representing the class and its Gysin pullback.
    obtain ⟨β, hβ⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective
      ((exists_addEquiv_chowGroup_schemeStack K Z.left (b + 1 + 1)).choose c)
    obtain ⟨γ, hγ⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective
      ((tauCeti_chowEquiv (I.subschemeι ≫ Z.hom) (b + 1)).symm
        (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) Z.hom (b + 1)
          (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g
          (tauCeti_chowEquiv Z.hom (b + 1 + 1) (TauCeti.AlgebraicGeometry.Chow.cycleClass β))))
    have hγ' : tauCeti_chowEquiv (I.subschemeι ≫ Z.hom) (b + 1)
          (TauCeti.AlgebraicGeometry.Chow.cycleClass γ) =
        Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) Z.hom (b + 1)
          (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g
          (tauCeti_chowEquiv Z.hom (b + 1 + 1) (TauCeti.AlgebraicGeometry.Chow.cycleClass β)) := by
      rw [hγ, AddEquiv.apply_symm_apply]
    let y₁ : rationalChowGroup
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (I.subschemeι ≫ Z.hom)))).X (b + 1) :=
      (1 : ℚ) ⊗ₜ[ℤ] (exists_addEquiv_chowGroup_schemeStack K I.subscheme (b + 1)).choose.symm
        (TauCeti.AlgebraicGeometry.Chow.cycleClass γ)
    have hx : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K Z.left
          (b + 1 + 1)).choose.toAddMonoidHom.toIntLinearMap ((1 : ℚ) ⊗ₜ[ℤ] c) =
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β :=
      (LinearMap.lTensor_tmul _ _ _ _).trans (congrArg (fun v => (1 : ℚ) ⊗ₜ[ℤ] v) hβ.symm)
    have hy : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K I.subscheme
          (b + 1)).choose.toAddMonoidHom.toIntLinearMap y₁ =
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass γ :=
      (LinearMap.lTensor_tmul _ _ _ _).trans
        (congrArg (fun v => (1 : ℚ) ⊗ₜ[ℤ] v) (AddEquiv.apply_symm_apply _ _))
    have hx₀ := firstChernChowOperation_schemeStack Z hX BZ hBZ1 (hL := hBZ) N (Iso.refl _)
      (b + 1) β _ hx
    have hy₀ := firstChernChowOperation_schemeStack ZI hI BI hBI1 (hL := hBI) NI e.symm b γ _ hy
    have h₁ := principalCartierChowIntersection_chart hD C hC hproper t hflat z hz (b + 1) (δ (b + 1))
      (hδ (b + 1)) Z hX p hp hfin τ hτ hI q hq hcart _ _ hγ' _ _ hx hy
    have h₀ := principalCartierChowIntersection_chart hD C hC hproper t hflat z hz b (δ b) (hδ b)
      Z hX p hp hfin τ hτ hI q hq hcart _ _
      (HodgeAtoms.Chow.gysinChowOfInvertible_cyclesChernCap K Z.hom g N b β γ hγ') _ _ hx₀ hy₀
    have hpx := firstChernChowOperation_pushforward_toEtale hX hD p hp B (hB' := hBZ) (b + 1 + 1) ((1 : ℚ) ⊗ₜ[ℤ] c)
    have hqy := firstChernChowOperation_pushforward_toEtale hI hC q hq BC (hB' := hBI) (b + 1) y₁
    have e₁ : b + 1 + 1 - 1 = b + 1 := by omega
    have e₂ : b + 1 - 1 = b := by omega
    change δ b (rationalChowReindex e₁ (firstChernChowOperation D hD
        (stackFiniteLocallyFree_toEtale B) (b + 1 + 1)
        (chowProperPushforward K (b + 1 + 1) hX hD p hp ((1 : ℚ) ⊗ₜ[ℤ] c)))) =
      rationalChowReindex e₂ (firstChernChowOperation (C.toStackOver D) hC
        (stackFiniteLocallyFree_toEtale BC) (b + 1)
        (δ (b + 1) (chowProperPushforward K (b + 1 + 1) hX hD p hp ((1 : ℚ) ⊗ₜ[ℤ] c))))
    refine (congrArg (fun v => δ b (rationalChowReindex e₁ v)) hpx).trans ?_
    refine (congrArg (δ b) (rationalChowReindex_properPushforward hX hD p hp e₁ _)).trans ?_
    refine h₀.trans ?_
    refine (rationalChowReindex_properPushforward hI hC q hq e₂ _).symm.trans ?_
    refine (congrArg (rationalChowReindex e₂) hqy).symm.trans ?_
    exact congrArg (fun v => rationalChowReindex e₂ (firstChernChowOperation (C.toStackOver D) hC
      (stackFiniteLocallyFree_toEtale BC) (b + 1) v)) h₁.symm
  -- Every generator is a rational multiple of such a class.
  apply rationalChowFinsupp_ext (rationalEquivalenceSubspace K D hD (b + 1 + 1))
    (rationalChowQuotientComparison D hD (b + 1 + 1)).exists.choose
  intro W
  obtain ⟨Z, -, hX, p, hcov, v, hv, hfac, WZ, -, hWZ, r, hr, hgen⟩ :=
    segreZero_gen_cover_degree D hD (b + 1 + 1) W.2.2 W
  have : IsSeparated Z.hom := hcov.2.2.2.1
  have : LocallyOfFiniteType Z.hom := hcov.2.2.2.2.1
  have : QuasiCompact Z.hom := hcov.2.2.2.2.2.1
  have hfin : IsRepresentableWith
      (fun {Y : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Y ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q))) v.left := by
    rw [hfac]
    exact IsRepresentableWith.finite_comp p.left (W.1.W.inclusionOver D).left
      ⟨hcov.2.2.2.2.2.2.1.1, hcov.2.2.2.2.2.2.1.2.1, fun T s =>
        let ⟨R', hR'⟩ := hcov.2.2.2.2.2.2.1.2.2 T s
        ⟨R', hR'.2⟩⟩ (ClosedSubstack.inclusionOver_finite D W.1.W)
  have h := LinearMap.congr_fun (chart Z hX v hv hfin)
    ((rationalChowQuotientComparison _ hX (b + 1 + 1)).exists.choose
      (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZ, W.2.2⟩ (1 : ℚ))))
  exact smul_right_injective _ hr.ne'
    ((L.map_smul r _).symm.trans ((congrArg L hgen).symm.trans
      (h.trans ((congrArg R hgen).trans (R.map_smul r _)))))

end HodgeAtoms.Stack
