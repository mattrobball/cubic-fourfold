module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_space_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.divisorial_order_eq_scheme_ord_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_contracted_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.field_stack_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import TauCeti.RingTheory.OrderOfVanishing

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a discrete valuation ring `A` containing a field `K`, every nonzero element of
`FractionRing A` that is algebraic over `K` has order zero (`ordFrac = 1`). -/
theorem ordFrac_eq_one_of_isAlgebraic {K : Type u} [Field K]
    (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (α : K →+* A) (x : FractionRing A) (hx0 : x ≠ 0)
    (hAlg : @IsAlgebraic K (FractionRing A) _ _
      (RingHom.toAlgebra ((algebraMap A (FractionRing A)).comp α)) x) :
    Ring.ordFrac A x = 1 := by
  let : Algebra K (FractionRing A) :=
    RingHom.toAlgebra ((algebraMap A (FractionRing A)).comp α)
  let v : Valuation (FractionRing A) (WithZero (Multiplicative ℤ)) :=
    (IsDiscreteValuationRing.maximalIdeal A).valuation (FractionRing A)
  have hval_coeff : ∀ c : K, v (algebraMap K (FractionRing A) c) ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have hu : IsUnit (α c) := (Ne.isUnit hc).map α
      have h1 : Ring.ordFrac A (algebraMap A (FractionRing A) (α c)) = 1 :=
        Ring.ordFrac_of_isUnit hu
      rw [Ring.ordFrac_eq_valuation_inv] at h1
      have hv1 : v (algebraMap K (FractionRing A) c) = 1 := by
        change v (algebraMap A (FractionRing A) (α c)) = 1
        exact inv_eq_one.mp h1
      exact hv1.le
  have hle_of_int : ∀ y : FractionRing A, IsIntegral K y → v y ≤ 1 := by
    intro y hy
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hpmon, hpval⟩ := hy
    have hdeg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmon hd0
      rw [hp1, Polynomial.eval₂_one] at hpval
      exact one_ne_zero hpval
    have hlead : y ^ p.natDegree =
        -∑ i ∈ Finset.range p.natDegree,
          algebraMap K (FractionRing A) (p.coeff i) * y ^ i := by
      have hsum : p.eval₂ (algebraMap K (FractionRing A)) y =
          ∑ i ∈ Finset.range p.natDegree,
            algebraMap K (FractionRing A) (p.coeff i) * y ^ i + y ^ p.natDegree := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpmon.coeff_natDegree,
          map_one, one_mul]
      rw [hpval] at hsum
      exact eq_neg_of_add_eq_zero_right hsum.symm
    have hterm_lt : ∀ i ∈ Finset.range p.natDegree,
        v (algebraMap K (FractionRing A) (p.coeff i) * y ^ i) < v y ^ p.natDegree := by
      intro i hi
      have hlt : i < p.natDegree := Finset.mem_range.mp hi
      rw [map_mul, map_pow]
      calc v (algebraMap K (FractionRing A) (p.coeff i)) * v y ^ i
          ≤ 1 * v y ^ i := by gcongr; exact hval_coeff _
        _ = v y ^ i := one_mul _
        _ < v y ^ p.natDegree := pow_lt_pow_right₀ hgt hlt
    have hsum_le : v (-∑ i ∈ Finset.range p.natDegree,
        algebraMap K (FractionRing A) (p.coeff i) * y ^ i) < v y ^ p.natDegree := by
      rw [Valuation.map_neg]
      have hpos : 0 < v y ^ p.natDegree := pow_pos (lt_trans zero_lt_one hgt) _
      refine Finset.induction_on (Finset.range p.natDegree) ?_ ?_ hterm_lt
      · intro _; simpa using hpos
      · intro a s _ ih hs
        rw [Finset.sum_insert ‹a ∉ s›]
        exact (Valuation.map_add v _ _).trans_lt (max_lt
          (hs a (Finset.mem_insert_self a s))
          (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
    have heq : v y ^ p.natDegree = v (-∑ i ∈ Finset.range p.natDegree,
        algebraMap K (FractionRing A) (p.coeff i) * y ^ i) := by
      rw [← hlead, map_pow]
    exact hsum_le.ne heq.symm
  have hx_int : IsIntegral K x := hAlg.isIntegral
  have hxi_int : IsIntegral K x⁻¹ := hAlg.inv.isIntegral
  have h1 : v x ≤ 1 := hle_of_int x hx_int
  have h2 : v x⁻¹ ≤ 1 := hle_of_int x⁻¹ hxi_int
  have hv_eq : v x = 1 := by
    apply le_antisymm h1
    have hmul : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    calc (1 : WithZero (Multiplicative ℤ)) = v x * v x⁻¹ := hmul.symm
      _ ≤ v x * 1 := by gcongr
      _ = v x := mul_one _
  rw [Ring.ordFrac_eq_valuation_inv]
  exact inv_eq_one.mpr hv_eq

/-- In a locally Noetherian integral scheme `U` whose stalk at `u` is a DVR containing a
field `K`, every nonzero element of `U.functionField` that is algebraic over `K` has
`Scheme.ord = 0` at `u`. -/
theorem schemeOrd_eq_zero_of_isAlgebraic {K : Type u} [Field K]
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (u : U) [IsDiscreteValuationRing (U.presheaf.stalk u)]
    (α : K →+* U.presheaf.stalk u)
    (x : U.functionField) (hx0 : x ≠ 0)
    (hAlg : @IsAlgebraic K U.functionField _ _
      (RingHom.toAlgebra ((algebraMap (U.presheaf.stalk u) U.functionField).comp α)) x) :
    Scheme.ord x u = 0 := by
  by_cases hu : Order.coheight u = 1
  · let A := U.presheaf.stalk u
    let e : FractionRing A ≃ₐ[A] U.functionField := FractionRing.algEquiv A U.functionField
    have hAlg' : @IsAlgebraic K (FractionRing A) _ _
        (RingHom.toAlgebra ((algebraMap A (FractionRing A)).comp α)) (e.symm x) := by
      let : Algebra K U.functionField :=
        RingHom.toAlgebra ((algebraMap A U.functionField).comp α)
      let : Algebra K (FractionRing A) :=
        RingHom.toAlgebra ((algebraMap A (FractionRing A)).comp α)
      let f : U.functionField →ₐ[K] FractionRing A :=
        { toRingHom := e.symm.toRingHom
          commutes' := fun c => by
            change e.symm (algebraMap A U.functionField (α c)) =
              algebraMap A (FractionRing A) (α c)
            exact e.symm.commutes (α c) }
      obtain ⟨p, hp0, hp⟩ := hAlg
      exact ⟨p, hp0, by rw [show e.symm x = f x from rfl, Polynomial.aeval_algHom_apply f x p, hp, map_zero]⟩
    have hord : Ring.ordFrac A (e.symm x) = 1 :=
      ordFrac_eq_one_of_isAlgebraic A α (e.symm x) (by simpa using hx0) hAlg'
    have : Ring.KrullDimLE 1 A := AlgebraicGeometry.krullDimLE_of_coheight_le hu.le
    have hmap : Ring.ordFrac A x = Ring.ordFrac A (e.symm x) := by
      have h := TauCeti.Ring.ordFrac_map_of_ringEquiv (RingEquiv.refl A) e.symm.toRingHom
        (fun a => e.symm.commutes a) x
      exact h.symm
    have hhom : U.ordHom u hu x = 1 := by
      change Ring.ordFrac A x = 1
      rw [hmap, hord]
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hu, hhom]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hu x

/-- A `SubstackFunctionFieldPullback` along a morphism over `Spec K` commutes with the
canonical `K`-structure maps of the selected coarse dense affine opens. -/
theorem substackFunctionFieldPullback_comp_base
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (φff : substackFunctionField Y W →+* substackFunctionField X Z)
    (hPull : SubstackFunctionFieldPullback Y X W Z fZ φff) :
    let AW := selectedCoarseDenseAffineOpen Y W
    let AZ := selectedCoarseDenseAffineOpen X Z
    let sW : AW.2.2.1 ⟶ Spec (CommRingCat.of K) :=
      yoneda.preimage (AW.2.2.2.1 ≫ AW.1.hom.hom)
    let sZ : AZ.2.2.1 ⟶ Spec (CommRingCat.of K) :=
      yoneda.preimage (AZ.2.2.2.1 ≫ AZ.1.hom.hom)
    letI : IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
    letI : IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
    letI : Nonempty AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.1
    letI : Nonempty AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.1
    ∀ c : K,
      φff ((AW.2.2.1.germToFunctionField ⊤)
        (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
      (AZ.2.2.1.germToFunctionField ⊤)
        (sZ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) := by
  classical
  intro AW AZ sW sZ
  have : IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
  have : IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
  have : Nonempty AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.1
  have : Nonempty AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.1
  rw [substackFunctionFieldPullback_def] at hPull
  obtain ⟨c_coarse, U, i, j, _, hChart, _, _, hIntU, hDomI, hDomJ, hEq⟩ := hPull
  have : IsIntegral U := hIntU
  have : IsDominant i := hDomI
  have : IsDominant j := hDomJ
  have hs : i ≫ sZ = j ≫ sW := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    have hsZ : yoneda.map sZ = AZ.2.2.2.1 ≫ AZ.1.hom.hom := yoneda.map_preimage _
    have hsW : yoneda.map sW = AW.2.2.2.1 ≫ AW.1.hom.hom := yoneda.map_preimage _
    have hc : c_coarse.left.hom ≫ AW.1.hom.hom = AZ.1.hom.hom :=
      congrArg (fun m => m.hom) c_coarse.w
    rw [hsZ, hsW, ← hc]
    have h := congrArg (fun t => t ≫ AW.1.hom.hom) hChart
    rw [Category.assoc, Category.assoc] at h
    exact h
  intro c
  apply (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom.injective
  have hEq' : (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom
      (φff ((AW.2.2.1.germToFunctionField ⊤)
        (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)))) =
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap j).hom
      ((AW.2.2.1.germToFunctionField ⊤)
        (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) :=
    hEq _
  rw [hEq']
  have h1' : (j.functionFieldMap).hom ((AW.2.2.1.germToFunctionField ⊤).hom
      (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
    (U.germToFunctionField ⊤).hom
      ((j ≫ sW).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) :=
    congrArg (fun m => m.hom (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)))
      (Scheme.Hom.germToFunctionField_functionFieldMap j ⊤)
  have h2' : (i.functionFieldMap).hom ((AZ.2.2.1.germToFunctionField ⊤).hom
      (sZ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
    (U.germToFunctionField ⊤).hom
      ((i ≫ sZ).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) :=
    congrArg (fun m => m.hom (sZ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)))
      (Scheme.Hom.germToFunctionField_functionFieldMap i ⊤)
  rw [h1', h2', hs]

/-- For a normalization datum `a` of an integral closed substack `W` over `Spec K`, the
function-field isomorphism `a.fieldIso` commutes with the canonical `K`-structure maps of
the selected coarse dense affine opens. -/
theorem normalizationFieldIso_comp_base
    (K : Type u) [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X) (a : normalizationDatum X W) :
    let AW := selectedCoarseDenseAffineOpen X W
    let AS := selectedCoarseDenseAffineOpen a.source a.sourceWhole
    let sW : AW.2.2.1 ⟶ Spec (CommRingCat.of K) :=
      yoneda.preimage (AW.2.2.2.1 ≫ AW.1.hom.hom)
    let sS : AS.2.2.1 ⟶ Spec (CommRingCat.of K) :=
      yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom)
    let : IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let : IsIntegral AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
    let : Nonempty AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.1
    let : Nonempty AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.1
    ∀ c : K,
      a.fieldIso ((AW.2.2.1.germToFunctionField ⊤)
        (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
      (AS.2.2.1.germToFunctionField ⊤)
        (sS.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) := by
  classical
  intro AW AS sW sS
  have : IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
  have : IsIntegral AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
  have : Nonempty AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.1
  have : Nonempty AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.1
  have hfp := a.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hfp
  obtain ⟨_, _, _, _, U, T, h_a, i, g, hT, hiDom, hgDom, tProd, _, _, tOpen, tS, _, _,
    ⟨mOpen⟩, ⟨mS⟩, ⟨mG⟩, ⟨mI⟩, hEq⟩ := hfp
  have : IsIntegral T := hT
  have : IsDominant i := hiDom
  have : IsDominant g := hgDom
  have hs : i ≫ sS = g ≫ sW := by
    let objT := LocallyDiscrete.mk (Opposite.op T)
    let idT : (schemeStack T).toSchPseudofunctor.obj objT := ⟨⟨𝟙 T⟩⟩
    have hstr_eq : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
        {x y : Z.X.toSchPseudofunctor.obj objT} (e : x ⟶ y), Z.str x = Z.str y :=
      fun e => StacksBridge.str_eq_of_hom _ e
    have hstr_hom : ∀ {Z₁ Z₂ : StackOver (Spec (CommRingCat.of K))}
        (h : StackOver.Hom Z₁ Z₂) (x : Z₁.X.toSchPseudofunctor.obj objT),
        Z₂.str ((h.left.app objT).toFunctor.obj x) = Z₁.str x := fun h x => by
      exact congrArg (fun m => pt (yoneda.obj (Spec (CommRingCat.of K)))
        ((m.app objT).toFunctor.obj x)) h.w
    have hstr_of_mod : ∀ {M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)))}
        {V : Scheme.{u}} (q : yoneda.obj V ⟶ M.left.obj) (j : T ⟶ V)
        (α : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor)
        (m : α.Modification (ofPresheafHom (yoneda.map j ≫ q))),
        (StackOver.ofAlgSpace M).str ((α.app objT).toFunctor.obj idT) =
          j ≫ yoneda.preimage (q ≫ M.hom.hom) := by
      intro M V q j α m
      have hpt : pt M.left.obj ((α.app objT).toFunctor.obj idT) =
          pt M.left.obj (((ofPresheafHom (yoneda.map j ≫ q)).app objT).toFunctor.obj idT) :=
        CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ((m.app objT).toNatTrans.app idT)
      have hpt' := congrArg (M.hom.hom.app (Opposite.op T)) hpt
      have hrhs : M.hom.hom.app (Opposite.op T)
            (pt M.left.obj (((ofPresheafHom (yoneda.map j ≫ q)).app objT).toFunctor.obj idT)) =
          j ≫ yoneda.preimage (q ≫ M.hom.hom) := by
        change (yoneda.map j ≫ q ≫ M.hom.hom).app (Opposite.op T) (𝟙 T) = _
        have h1 : yoneda.map (j ≫ yoneda.preimage (q ≫ M.hom.hom)) =
            yoneda.map j ≫ q ≫ M.hom.hom := by
          rw [Functor.map_comp, yoneda.map_preimage]
          rfl
        have h1' := congrArg (fun f => f.app (Opposite.op T) (𝟙 T)) h1
        exact h1'.symm.trans (by
          change 𝟙 T ≫ j ≫ yoneda.preimage (q ≫ M.hom.hom) = _
          exact Category.id_comp _)
      exact hpt'.trans hrhs
    let xOpen := (tOpen.app objT).toFunctor.obj idT
    let xS := (tS.app objT).toFunctor.obj idT
    let xP := ((tProd.app objT).toFunctor.obj
      (((ofPresheafHom (yoneda.map h_a)).app objT).toFunctor.obj idT))
    have hI : i ≫ sS = (a.sourceWhole.W.toStackOver a.source).str xS := by
      rw [← hstr_hom AS.2.1 xS]
      exact (hstr_of_mod AS.2.2.2.1 i (tS.vcomp AS.2.1.left) mI).symm
    have hG : g ≫ sW = (W.W.toStackOver X).str ((a.birationalOpenMap.left.app objT).toFunctor.obj xOpen) := by
      rw [← hstr_hom AW.2.1 ((a.birationalOpenMap.left.app objT).toFunctor.obj xOpen)]
      exact (hstr_of_mod AW.2.2.2.1 g (tOpen.vcomp (a.birationalOpenMap.left.vcomp AW.2.1.left)) mG).symm
    calc i ≫ sS
        = (a.sourceWhole.W.toStackOver a.source).str xS := hI
      _ = a.source.str (((ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left.app objT).toFunctor.obj xS) :=
          (hstr_hom (ClosedSubstack.inclusionOver a.source a.sourceWhole.W) xS).symm
      _ = a.source.str xP.1 := hstr_eq ((mS.app objT).toNatTrans.app idT)
      _ = (W.W.toStackOver X).str ((a.nu.left.app objT).toFunctor.obj xP.1) := (hstr_hom a.nu xP.1).symm
      _ = (W.W.toStackOver X).str ((a.birationalOpenMap.left.app objT).toFunctor.obj xP.2) :=
          hstr_eq xP.3.hom
      _ = a.birationalOpen.str xP.2 := hstr_hom a.birationalOpenMap xP.2
      _ = a.birationalOpen.str xOpen := hstr_eq ((mOpen.app objT).toNatTrans.app idT)
      _ = (W.W.toStackOver X).str ((a.birationalOpenMap.left.app objT).toFunctor.obj xOpen) :=
          (hstr_hom a.birationalOpenMap xOpen).symm
      _ = g ≫ sW := hG.symm
  intro _ _ _ _ c
  apply RingHom.injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom
  have hEq' : (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom
      (a.fieldIso ((AW.2.2.1.germToFunctionField ⊤)
        (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)))) =
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom
      ((AW.2.2.1.germToFunctionField ⊤)
        (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) :=
    hEq _
  rw [hEq']
  have h1' : (g.functionFieldMap).hom ((AW.2.2.1.germToFunctionField ⊤).hom
      (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
    (T.germToFunctionField ⊤).hom
      ((g ≫ sW).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) :=
    congrArg (fun m => m.hom (sW.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)))
      (Scheme.Hom.germToFunctionField_functionFieldMap g ⊤)
  have h2' : (i.functionFieldMap).hom ((AS.2.2.1.germToFunctionField ⊤).hom
      (sS.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
    (T.germToFunctionField ⊤).hom
      ((i ≫ sS).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) :=
    congrArg (fun m => m.hom (sS.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)))
      (Scheme.Hom.germToFunctionField_functionFieldMap i ⊤)
  rw [h1', h2', hs]

/-- Equality of `firstChernNormalizedDivisor` along an equality of rational sections. -/
theorem firstChernNormalizedDivisor_congr_section
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (Z : IntegralClosedSubstack X)
    (hZDM : IsDeligneMumford Z.W.toStack)
    (M : SheafOfModules.{u + 1} (structureSheaf Z.W.toStack.toSchPseudofunctor))
    (hM₁ hM₂ : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Z.W.toStack.toSchPseudofunctor) M)
    {s₁ s₂ : rationalSection Z.W.toStack M}
    (hs₁ : s₁ ≠ zeroRationalSection Z.W.toStack M)
    (hs₂ : s₂ ≠ zeroRationalSection Z.W.toStack M)
    (h : s₁ = s₂)
    (N : normalizationDatum X Z) (d : ℤ)
    (E : {E : IntegralClosedSubstack N.source //
      E.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) :
    firstChernNormalizedDivisor X Z hZDM M hM₁ s₁ hs₁ N d E =
      firstChernNormalizedDivisor X Z hZDM M hM₂ s₂ hs₂ N d E := by
  subst h; rfl

/-- In a 0-dimensional integral closed substack over a field `K`, every point is generic. -/
theorem isGenericPoint_of_dim_zero
    (K : Type u) [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y)
    (hW0 : W.dimension = ((0 : ℕ) : WithBot ℕ∞))
    (y : dmFiniteTypeProperStacks.points W.W.toStack) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) y Set.univ := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hIrr : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    W.irreducible
  have hdim : topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) =
      ((0 : ℕ) : WithBot ℕ∞) := by
    rw [integralClosedSubstack_points_dimension Y W, hW0]
  have hWprop := closedSubstack_inherits_stack_properties Y W
  obtain ⟨η, hη⟩ := field_stack_generic_point (W.W.toStackOver Y) hWprop hIrr
  have hcl_y : closure ({y} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) =
      closure ({η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) := by
    have hη' : closure ({η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) = Set.univ := hη
    apply le_antisymm
    · rw [hη']; exact Set.subset_univ _
    · by_contra hnot
      have hne : closure ({y} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) ≠
          closure ({η} : Set (dmFiniteTypeProperStacks.points W.W.toStack)) := fun heq =>
        hnot heq.symm.le
      have hlt : (⟨closure ({y} : Set _), isIrreducible_singleton.closure, isClosed_closure⟩ :
            TopologicalSpace.IrreducibleCloseds (dmFiniteTypeProperStacks.points W.W.toStack)) <
          ⟨closure ({η} : Set _), isIrreducible_singleton.closure, isClosed_closure⟩ :=
        lt_of_le_of_ne (by
          change closure {y} ⊆ closure {η}
          rw [hη']; exact Set.subset_univ _) (fun h => hne (congrArg SetLike.coe h))
      have h1 : (1 : WithBot ℕ∞) ≤
          topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) :=
        Order.one_le_krullDim_iff.mpr ⟨_, _, hlt⟩
      rw [hdim] at h1
      norm_num at h1
  have hy_eq : y = η := rationalCycleBasisT0 (W.W.toStackOver Y) hWprop η y hcl_y
  exact hy_eq ▸ hη

/-- When `W` has dimension `0`, every normalized section-divisor coefficient of a
pulled-back nonzero rational section vanishes. -/
theorem oz_eq_zero_of_dim_zero
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (Z : IntegralClosedSubstack X) (W : IntegralClosedSubstack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (hZDM : IsDeligneMumford Z.W.toStack) (hWDM : IsDeligneMumford W.W.toStack)
    (hW0 : W.dimension = ((0 : ℕ) : WithBot ℕ∞))
    (φ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (f : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) f)
    (hpoints : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (f ⁻¹' A))
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (hsPull : (rationalSectionPullback φ hZDM hWDM F f hf hpoints hdense s :
      rationalSection Z.W.toStack (rationalSectionPullbackTarget φ hZDM hWDM F)) ≠
      zeroRationalSection Z.W.toStack (rationalSectionPullbackTarget φ hZDM hWDM F))
    (NZ : normalizationDatum X Z) (d : ℤ)
    (E : {E : IntegralClosedSubstack NZ.source //
      E.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) :
    firstChernNormalizedDivisor X Z hZDM (rationalSectionPullbackTarget φ hZDM hWDM F)
      (isInvertible_rationalSectionPullbackTarget φ hZDM hWDM F hF)
      (rationalSectionPullback φ hZDM hWDM F f hf hpoints hdense s) hsPull NZ d E = 0 :=
  normalizedDivisor_coeff_zero_over_generic Z W F hF hZDM hWDM
    φ f hf hpoints hdense s hs hsPull NZ d E
    (fun _ _ _ _ => isGenericPoint_of_dim_zero K W hW0 _)

/-- For an integral closed substack `W` of dimension `0` over a field `K`, every element of
its function field is algebraic over `K` (with respect to the canonical `K`-structure map
from the selected coarse dense affine open). -/
theorem substackFunctionField_isAlgebraic_of_dim_zero
    (K : Type u) [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (hW0 : W.dimension = ((0 : ℕ) : WithBot ℕ∞))
    [IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1] :
    ∃ ι : K →+* substackFunctionField X W,
      (∀ c : K, ι c =
        ((selectedCoarseDenseAffineOpen X W).2.2.1.germToFunctionField ⊤)
          ((yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
              (selectedCoarseDenseAffineOpen X W).1.hom.hom)).appTop.hom
            (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c))) ∧
      ∀ x : substackFunctionField X W, @IsAlgebraic K _ _ _ ι.toAlgebra x := by
  let sV : (selectedCoarseDenseAffineOpen X W).2.2.1 ⟶ Spec (CommRingCat.of K) :=
    yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
      (selectedCoarseDenseAffineOpen X W).1.hom.hom)
  let : (selectedCoarseDenseAffineOpen X W).2.2.1.Over (Spec (CommRingCat.of K)) := ⟨sV⟩
  have : LocallyOfFiniteType sV := coarseDenseAffine_locallyOfFiniteType X W
  have : LocallyOfFiniteType
      ((selectedCoarseDenseAffineOpen X W).2.2.1 ↘ Spec (CommRingCat.of K)) :=
    coarseDenseAffine_locallyOfFiniteType X W
  have : Nonempty (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.1
  let ι : K →+* substackFunctionField X W :=
    Scheme.baseRingToFunctionField K (selectedCoarseDenseAffineOpen X W).2.2.1
  refine ⟨ι, ?_, ?_⟩
  · intro c
    show Scheme.baseRingToFunctionField K (selectedCoarseDenseAffineOpen X W).2.2.1 c = _
    rw [Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  · have hdimV : topologicalKrullDim (selectedCoarseDenseAffineOpen X W).2.2.1 =
        ((0 : ℕ) : WithBot ℕ∞) := by
      rw [selectedCoarseDenseAffineOpen_dimension_eq_points X W,
        selectedCoarseSpace_dimension X W, hW0]
    have hfin : Algebra.trdeg K (selectedCoarseDenseAffineOpen X W).2.2.1.functionField <
        Cardinal.aleph0 :=
      trdeg_lt_aleph0 K _
    have hTau := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
      (X := (selectedCoarseDenseAffineOpen X W).2.2.1)
    have htrdeg : Algebra.trdeg K (selectedCoarseDenseAffineOpen X W).2.2.1.functionField = 0 := by
      rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin]
      have hcast : ((Algebra.trdeg K
          (selectedCoarseDenseAffineOpen X W).2.2.1.functionField).toNat : WithBot ℕ∞) =
          ((0 : ℕ) : WithBot ℕ∞) := by
        rw [← hTau]
        exact hdimV
      have hnat : (Algebra.trdeg K
          (selectedCoarseDenseAffineOpen X W).2.2.1.functionField).toNat = 0 := by
        exact_mod_cast hcast
      simp [hnat]
    have hAlg : Algebra.IsAlgebraic K (selectedCoarseDenseAffineOpen X W).2.2.1.functionField :=
      trdeg_eq_zero_iff.mp htrdeg
    intro x
    exact hAlg.isAlgebraic x

/-- When `W` is an integral closed substack of dimension `0` over `Spec K`, the divisorial
order of the pullback of any unit of `κ(W)` along any `SubstackFunctionFieldPullback` into an
inverse-image component vanishes along every divisor of its normalization. -/
theorem divisorialOrder_pullback_eq_zero_of_dim_zero
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y)
    (hW0 : W.dimension = ((0 : ℕ) : WithBot ℕ∞))
    (Z : IntegralClosedSubstack X)
    (n : ℕ)
    (hd : Z.dimension = if 0 ≤ (-1 : ℤ) + (n : ℤ) + 1 then (((-1 : ℤ) + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (NZ : normalizationDatum X Z)
    (E : IntegralClosedSubstack NZ.source)
    (hE : E.dimension = if 0 ≤ (-1 : ℤ) + (n : ℤ) then (((-1 : ℤ) + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (hEnonneg : 0 ≤ (-1 : ℤ) + (n : ℤ))
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (φff : substackFunctionField Y W →+* substackFunctionField X Z)
    (hPull : SubstackFunctionFieldPullback Y X W Z fZ φff)
    (u : (substackFunctionField Y W)ˣ) :
    divisorialOrder K X Z ((-1 : ℤ) + (n : ℤ)) hd NZ E hE
      (Additive.ofMul (Units.map φff.toMonoidHom u)) = 0 := by
  classical
  obtain ⟨c⟩ := sectionOrderChartEtale_exists X Z NZ E
  let : IsIntegral c.U := c.hIntegral
  let : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  have hNormal : IsNormalScheme c.U := NZ.normal_etale_chart c.U c.p c.hp
  have hkm : ((-1 : ℤ) + (n : ℤ) + 1) - 1 = (-1 : ℤ) + (n : ℤ) := by omega
  have hW_eq : Z.dimension =
      if 0 ≤ (((-1 : ℤ) + (n : ℤ) + 1) - 1) + 1 then
        (((((-1 : ℤ) + (n : ℤ) + 1) - 1) + 1).toNat : WithBot ℕ∞)
      else ⊥ := by simpa [hkm] using hd
  have hE_eq : E.dimension =
      if 0 ≤ ((-1 : ℤ) + (n : ℤ) + 1) - 1 then
        ((((-1 : ℤ) + (n : ℤ) + 1) - 1).toNat : WithBot ℕ∞)
      else ⊥ := by simpa only [hkm] using hE
  obtain ⟨ρ, -, hρ_ord, hρ_compat⟩ :=
    divisorialOrder_eq_schemeOrd_chart_compatible X Z ((-1 : ℤ) + (n : ℤ) + 1) (by omega)
      hW_eq NZ E hE_eq c.U c.p c.hp c.u c.hGeneric
  have hord_eq : divisorialOrder K X Z ((-1 : ℤ) + (n : ℤ)) hd NZ E hE
      (Additive.ofMul (Units.map φff.toMonoidHom u)) =
      Scheme.ord (ρ (φff (u : substackFunctionField Y W))) c.u := by
    have hord_gen : ∀ (d : ℤ)
        (hd1 : Z.dimension = if 0 ≤ d + 1 then ((d + 1).toNat : WithBot ℕ∞) else ⊥)
        (hE1 : E.dimension = if 0 ≤ d then (d.toNat : WithBot ℕ∞) else ⊥),
        d = ((-1 : ℤ) + (n : ℤ) + 1) - 1 →
        divisorialOrder K X Z d hd1 NZ E hE1
          (Additive.ofMul (Units.map φff.toMonoidHom u)) =
          Scheme.ord (ρ (φff (u : substackFunctionField Y W))) c.u := by
      intro d hd1 hE1 hm
      subst hm
      exact hρ_ord (Units.map φff.toMonoidHom u)
    exact hord_gen _ hd hE (add_sub_cancel_right _ 1).symm
  rw [hord_eq]
  by_cases hu : Order.coheight c.u = 1
  · let A := c.U.presheaf.stalk c.u
    have : IsDomain A := hNormal.isDomain_stalk c.u
    have : IsIntegrallyClosed A := hNormal.isIntegrallyClosed_stalk c.u
    have hdimA : ringKrullDim A = 1 := by
      rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := c.U) c.u, hu]
      rfl
    have : Ring.KrullDimLE 1 A := ⟨hdimA.le⟩
    have : IsDiscreteValuationRing A := IsDiscreteValuationRing.of_ringKrullDim_eq_one hdimA
    have : IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties Y W).2.2
    have : IsIntegral (selectedCoarseDenseAffineOpen X Z).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X Z).2.2
    have : IsIntegral (selectedCoarseDenseAffineOpen NZ.source NZ.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties NZ.source NZ.sourceWhole).2.2
    have : Nonempty (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties Y W).2.1
    have : Nonempty (selectedCoarseDenseAffineOpen X Z).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X Z).2.1
    have : Nonempty (selectedCoarseDenseAffineOpen NZ.source NZ.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties NZ.source NZ.sourceWhole).2.1
    obtain ⟨ιW, hιW, hAlgW⟩ := substackFunctionField_isAlgebraic_of_dim_zero K W hW0
    have hφ_base := substackFunctionFieldPullback_comp_base K W Z fZ φff hPull
    have hν_base := normalizationFieldIso_comp_base K Z NZ
    let AS := selectedCoarseDenseAffineOpen NZ.source NZ.sourceWhole
    let sS : AS.2.2.1 ⟶ Spec (CommRingCat.of K) :=
      yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom)
    let fU : c.U ⟶ Spec (CommRingCat.of K) :=
      NZ.source.str ((c.p.app (LocallyDiscrete.mk (Opposite.op c.U))).toFunctor.obj ⟨⟨𝟙 c.U⟩⟩)
    let α : K →+* A :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ fU.appTop ≫ c.U.presheaf.germ ⊤ c.u trivial).hom
    obtain ⟨ρU, pWU, eU, -, ⟨m1⟩, ⟨m2⟩, hρU, hρ_eq⟩ := hρ_compat
    have hcomp_base : ∀ c0 : K,
        ρ (φff (ιW c0)) = algebraMap A c.U.functionField (α c0) := by
      intro c0
      rw [hιW c0, hφ_base c0, hρ_eq]
      change (FractionRing.algEquiv A c.U.functionField)
        (ρU (NZ.fieldIso _)) = _
      rw [hν_base c0, hρU]
      let η : Spec (.of (FractionRing A)) ⟶ c.U :=
        Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ c.U.fromSpecStalk c.u
      have heU_base : eU ≫ sS = η ≫ fU := by
        let objS := LocallyDiscrete.mk (Opposite.op (Spec (.of (FractionRing A))))
        let idS : (schemeStack (Spec (.of (FractionRing A)))).toSchPseudofunctor.obj objS :=
          ⟨⟨𝟙 (Spec (.of (FractionRing A)))⟩⟩
        have hstr_eq : ∀ {S0 : StackOver (Spec (CommRingCat.of K))}
            {x y : S0.X.toSchPseudofunctor.obj objS} (e : x ⟶ y), S0.str x = S0.str y :=
          fun e => StacksBridge.str_eq_of_hom _ e
        have hstr_hom : ∀ {S1 S2 : StackOver (Spec (CommRingCat.of K))}
            (h : StackOver.Hom S1 S2) (x : S1.X.toSchPseudofunctor.obj objS),
            S2.str ((h.left.app objS).toFunctor.obj x) = S1.str x := fun {S1 S2} h x => by
          have hw : h.left ≫ S2.toOver.hom = S1.toOver.hom := h.w
          exact congrArg (fun m => pt (yoneda.obj (Spec (CommRingCat.of K)))
            ((m.app objS).toFunctor.obj x)) hw
        have hpt := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
          ((m2.app objS).toNatTrans.app idS)
        have hpt' := congrArg (AS.1.hom.hom.app (Opposite.op (Spec (.of (FractionRing A))))) hpt
        have hrhs : AS.1.hom.hom.app (Opposite.op (Spec (.of (FractionRing A))))
            (pt AS.1.left.obj (((ofPresheafHom (yoneda.map eU ≫ AS.2.2.2.1)).app objS).toFunctor.obj idS)) =
            eU ≫ sS := by
          have h1 : yoneda.map (eU ≫ sS) = yoneda.map eU ≫ AS.2.2.2.1 ≫ AS.1.hom.hom := by
            rw [Functor.map_comp, yoneda.map_preimage]
            rfl
          have h1' := congrArg (fun f => f.app (Opposite.op (Spec (.of (FractionRing A)))) (𝟙 _)) h1
          exact h1'.symm.trans (by
            change 𝟙 _ ≫ eU ≫ sS = _
            exact Category.id_comp _)
        have hlhs : AS.1.hom.hom.app (Opposite.op (Spec (.of (FractionRing A))))
            (pt AS.1.left.obj (((ofPresheafHom (yoneda.map η)).vcomp (pWU.vcomp AS.2.1.left)
              |>.app objS).toFunctor.obj idS)) =
            η ≫ fU := by
          let xW := (pWU.app objS).toFunctor.obj
            (((ofPresheafHom (yoneda.map η)).app objS).toFunctor.obj idS)
          change (StackOver.ofAlgSpace AS.1).str ((AS.2.1.left.app objS).toFunctor.obj xW) = η ≫ fU
          calc (StackOver.ofAlgSpace AS.1).str ((AS.2.1.left.app objS).toFunctor.obj xW)
              = (NZ.sourceWhole.W.toStackOver NZ.source).str xW := hstr_hom AS.2.1 xW
            _ = NZ.source.str (((ClosedSubstack.inclusionOver NZ.source NZ.sourceWhole.W).left.app objS).toFunctor.obj xW) :=
                (hstr_hom (ClosedSubstack.inclusionOver NZ.source NZ.sourceWhole.W) xW).symm
            _ = NZ.source.str ((c.p.app objS).toFunctor.obj
                  (((ofPresheafHom (yoneda.map η)).app objS).toFunctor.obj idS)) :=
                hstr_eq ((m1.app objS).toNatTrans.app
                  (((ofPresheafHom (yoneda.map η)).app objS).toFunctor.obj idS))
            _ = η ≫ fU := by
                have hnat := (c.p.naturality (Quiver.Hom.toLoc η.op)).hom.toNatTrans.app
                  ⟨⟨𝟙 c.U⟩⟩
                have h1 := hstr_eq hnat
                have hstr_nat : ∀ (x : NZ.source.X.toSchPseudofunctor.obj (LocallyDiscrete.mk (Opposite.op c.U))),
                    NZ.source.str ((NZ.source.X.toSchPseudofunctor.map η.op.toLoc).toFunctor.obj x) =
                      η ≫ NZ.source.str x := fun x => by
                  have hn := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
                    ((NZ.source.toOver.hom.naturality (Quiver.Hom.toLoc η.op)).hom.toNatTrans.app x)
                  exact hn
                exact h1.trans (hstr_nat _)
        exact hrhs.symm.trans (hpt'.symm.trans hlhs)
      have hSpec_app : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S),
          (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = φ := by
        intro R S φ
        have hnat := Scheme.ΓSpecIso_inv_naturality φ
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h1 : (Scheme.ΓSpecIso (.of (FractionRing A))).hom.hom
          (eU.appTop.hom (sS.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c0))) =
          algebraMap A (FractionRing A) (α c0) := by
        have heq_app : eU.appTop (sS.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c0)) =
            η.appTop (fU.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c0)) := by
          exact congrArg (fun m => m.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c0))
            heU_base
        rw [heq_app]
        have hη : η.appTop = (c.U.fromSpecStalk c.u).appTop ≫
            (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))).appTop := rfl
        rw [hη]
        have hstalk : (c.U.fromSpecStalk c.u).appTop =
            c.U.presheaf.germ ⊤ c.u trivial ≫ (Scheme.ΓSpecIso A).inv := by
          rw [Scheme.Hom.appTop, Scheme.fromSpecStalk_app (X := c.U) (U := ⊤) (x := c.u) trivial]
          simp only [Scheme.Hom.preimage_top]
          rfl
        rw [hstalk]
        have hspec := congrArg (fun m => m.hom (α c0))
          (hSpec_app (CommRingCat.ofHom (algebraMap A (FractionRing A))))
        exact hspec
      rw [h1]
      exact (FractionRing.algEquiv A c.U.functionField).commutes (α c0)
    have hAlg_u : @IsAlgebraic K c.U.functionField _ _
        (RingHom.toAlgebra ((algebraMap A c.U.functionField).comp α))
        (ρ (φff (u : substackFunctionField Y W))) := by
      let : Algebra K (substackFunctionField Y W) := ιW.toAlgebra
      let : Algebra K c.U.functionField :=
        RingHom.toAlgebra ((algebraMap A c.U.functionField).comp α)
      let f : substackFunctionField Y W →ₐ[K] c.U.functionField :=
        { toRingHom := ρ.comp φff
          commutes' := hcomp_base }
      obtain ⟨p, hp0, hp⟩ := hAlgW (u : substackFunctionField Y W)
      exact ⟨p, hp0, by
        rw [show ρ (φff (u : substackFunctionField Y W)) = f (u : substackFunctionField Y W) from rfl,
          Polynomial.aeval_algHom_apply f _ p, hp, map_zero]⟩
    exact schemeOrd_eq_zero_of_isAlgebraic c.U c.u α _
      ((Units.map (ρ.comp φff).toMonoidHom u).ne_zero) hAlg_u
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hu _


end HodgeAtoms.Stack
