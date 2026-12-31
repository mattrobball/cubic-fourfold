module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace TopologicalSpace.Opens Opposite

namespace HodgeAtoms

/-- For a nonzero global section `t` of an invertible sheaf `M` on a smooth connected projective
complex variety whose section divisor is supported on the closure of a single codimension-one
point `E₀`, evaluating the algebraic local coordinates of `t` defines a continuous section of
`generalAnalyticLineBundle X M`, nonzero outside `i(V(ℂ))`, with the expected local chart
coordinates. -/
@[blueprint "prime_section_analytic_section"]
theorem prime_section_analytic_section
    (k : ℕ) (X : Over (Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (t : Γ(M.obj, ⊤)) (ht : t ≠ 0)
    (E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left)
    (hother : ∀ E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left, E' ≠ E₀ →
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E' = 0)
    (V : Over (Spec ↧ℂ)) (i : V ⟶ X) [IsClosedImmersion i.left]
    (hsupport : Set.range i.left = closure ({(E₀ : X.left)} : Set X.left)) :
    let L := generalAnalyticLineBundle X M
    let triv := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
    ∃ (s : ∀ x, L.Fiber x) (hs : Continuous fun x => Bundle.TotalSpace.mk' ℂ x (s x)),
      (∀ x ∉ Set.range (Point.map i), s x ≠ 0) ∧
      ∀ (α : triv.I) (x : ComplexPoint X), x ∈ L.baseSet α →
        (L.localTriv α ⟨x, s x⟩).2 =
          Point.evaluate (triv.X α)
            (Scheme.Modules.trivializationCoordinate M.obj (triv.iso α) (𝟙 (triv.X α))
              (M.obj.presheaf.map (homOfLE le_top).op t)) x := by
  classical
  intro L triv
  let coord (α : triv.I) : Γ(X.left, triv.X α) :=
    Scheme.Modules.trivializationCoordinate M.obj (triv.iso α) (𝟙 (triv.X α))
      (M.obj.presheaf.map (homOfLE le_top).op t)
  let s : ∀ x : ComplexPoint X, L.Fiber x := fun x =>
    (Point.evaluate (R := ℂ) (triv.X (L.indexAt x)) (coord (L.indexAt x)) x : ℂ)
  have hbase_eq : ∀ α : triv.I, L.baseSet α = Point.overOpen (triv.X α) :=
    fun α => generalAnalyticLineBundle_baseSet X M α
  have hcoord : ∀ (α : triv.I) (x : ComplexPoint X), x ∈ L.baseSet α →
      (L.localTriv α ⟨x, s x⟩).2 = Point.evaluate (triv.X α) (coord α) x := by
    intro α x hxα
    let β := L.indexAt x
    have hxβ : x ∈ Point.overOpen (triv.X β) := (hbase_eq β) ▸ L.mem_baseSet_at x
    have hxα' : x ∈ Point.overOpen (triv.X α) := (hbase_eq α) ▸ hxα
    let W : X.left.Opens := triv.X β ⊓ triv.X α
    have hxW : x ∈ Point.overOpen W := ⟨hxβ, hxα'⟩
    let gβα : Γ(X.left, W)ˣ :=
      (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M.obj
        (triv.iso β) (triv.iso α) (infLELeft (triv.X β) (triv.X α))
        (infLERight (triv.X β) (triv.X α))).exists.choose
    have hgβα :
        M.obj.presheaf.map (infLELeft (triv.X β) (triv.X α)).op
            (Scheme.Modules.trivializationGenerator M.obj (triv.iso β)) =
          (gβα : Γ(X.left, W)) •
            M.obj.presheaf.map (infLERight (triv.X β) (triv.X α)).op
              (Scheme.Modules.trivializationGenerator M.obj (triv.iso α)) :=
      (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M.obj
        (triv.iso β) (triv.iso α) (infLELeft (triv.X β) (triv.X α))
        (infLERight (triv.X β) (triv.X α))).exists.choose_spec
    have hLcoord : L.coordChange β α x =
        Point.evaluate W (gβα : Γ(X.left, W)) x • ContinuousLinearMap.id ℂ ℂ := by
      rw [show L = generalAnalyticLineBundle X M from rfl, generalAnalyticLineBundle_eq]
      rfl
    have hW_eq :
        X.left.presheaf.map (infLERight (triv.X β) (triv.X α)).op (coord α) =
          X.left.presheaf.map (infLELeft (triv.X β) (triv.X α)).op (coord β) * (gβα : Γ(X.left, W)) := by
      let tW : Γ(M.obj, W) := M.obj.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op t
      have htW_α :
          X.left.presheaf.map (infLERight (triv.X β) (triv.X α)).op (coord α) =
            Scheme.Modules.trivializationCoordinate M.obj (triv.iso α)
              (infLERight (triv.X β) (triv.X α)) tW := by
        rw [← Scheme.Modules.trivializationCoordinate_map]
        congr 1
        rw [← Functor.map_comp_apply, ← op_comp]
        rfl
      have htW_β :
          X.left.presheaf.map (infLELeft (triv.X β) (triv.X α)).op (coord β) =
            Scheme.Modules.trivializationCoordinate M.obj (triv.iso β)
              (infLELeft (triv.X β) (triv.X α)) tW := by
        rw [← Scheme.Modules.trivializationCoordinate_map]
        congr 1
        rw [← Functor.map_comp_apply, ← op_comp]
        rfl
      rw [htW_α, htW_β]
      have htW_gen : tW =
          (Scheme.Modules.trivializationCoordinate M.obj (triv.iso β)
              (infLELeft (triv.X β) (triv.X α)) tW * (gβα : Γ(X.left, W))) •
            M.obj.presheaf.map (infLERight (triv.X β) (triv.X α)).op
              (Scheme.Modules.trivializationGenerator M.obj (triv.iso α)) := by
        calc tW = Scheme.Modules.trivializationCoordinate M.obj (triv.iso β)
                (infLELeft (triv.X β) (triv.X α)) tW •
              M.obj.presheaf.map (infLELeft (triv.X β) (triv.X α)).op
                (Scheme.Modules.trivializationGenerator M.obj (triv.iso β)) :=
              Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
                M.obj (triv.iso β) (infLELeft (triv.X β) (triv.X α)) tW
          _ = Scheme.Modules.trivializationCoordinate M.obj (triv.iso β)
                (infLELeft (triv.X β) (triv.X α)) tW •
              ((gβα : Γ(X.left, W)) •
                M.obj.presheaf.map (infLERight (triv.X β) (triv.X α)).op
                  (Scheme.Modules.trivializationGenerator M.obj (triv.iso α))) := by
              rw [hgβα]
          _ = _ := (mul_smul _ _ _).symm
      conv_lhs => rw [htW_gen]
      rw [LinearEquiv.map_smul,
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one]
    rw [VectorBundleCore.localTriv_apply]
    dsimp only
    rw [hLcoord]
    change (Point.evaluate W (gβα : Γ(X.left, W)) x • ContinuousLinearMap.id ℂ ℂ)
      (Point.evaluate (triv.X β) (coord β) x) = Point.evaluate (triv.X α) (coord α) x
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [Point.evaluate_res (infLERight (triv.X β) (triv.X α)).le (coord α) x hxW]
    change Point.evaluate W (gβα : Γ(X.left, W)) x * Point.evaluate (triv.X β) (coord β) x =
      Point.evaluate W (X.left.presheaf.map (infLERight (triv.X β) (triv.X α)).op (coord α)) x
    have hmul_eval : Point.evaluate W
        ((X.left.presheaf.map (infLELeft (triv.X β) (triv.X α)).op) (coord β) * (gβα : Γ(X.left, W))) x =
        Point.evaluate W ((X.left.presheaf.map (infLELeft (triv.X β) (triv.X α)).op) (coord β)) x *
          Point.evaluate W (gβα : Γ(X.left, W)) x := by
      have hxW' : x.underlying ∈ W := hxW
      rw [← Point.evaluationHom_apply W ⟨x, hxW'⟩, ← Point.evaluationHom_apply W ⟨x, hxW'⟩,
        ← Point.evaluationHom_apply W ⟨x, hxW'⟩]
      exact map_mul (Point.evaluationHom W ⟨x, hxW'⟩).hom _ _
    rw [hW_eq, hmul_eval, mul_comm]
    congr 1
    exact Point.evaluate_res (infLELeft (triv.X β) (triv.X α)).le (coord β) x hxW
  have hs : Continuous fun x => Bundle.TotalSpace.mk' ℂ x (s x) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let α := L.indexAt x₀
    have hx₀ : x₀ ∈ L.baseSet α := L.mem_baseSet_at x₀
    have hx₀' : x₀ ∈ Point.overOpen (triv.X α) := (hbase_eq α) ▸ hx₀
    have heval_cont : ContinuousOn
        (fun x : ComplexPoint X => Point.evaluate (triv.X α) (coord α) x)
        (Point.overOpen (triv.X α)) := by
      rw [continuousOn_iff']
      intro O hO
      refine ⟨Point.overOpen (triv.X α) ∩
        (fun x : ComplexPoint X => Point.evaluate (triv.X α) (coord α) x) ⁻¹' O,
        Point.isOpen_overOpen_inter_preimage (triv.X α) (coord α) O hO, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      tauto
    have htriv_cont : ContinuousAt
        (fun x : ComplexPoint X => (x, Point.evaluate (triv.X α) (coord α) x)) x₀ :=
      continuousAt_id.prodMk (heval_cont.continuousAt ((Point.isOpen_overOpen (triv.X α)).mem_nhds hx₀'))
    have hsymm_cont : ContinuousAt (L.localTriv α).toOpenPartialHomeomorph.symm
        (x₀, Point.evaluate (triv.X α) (coord α) x₀) :=
      (L.localTriv α).toOpenPartialHomeomorph.continuousAt_symm (by
        rw [Bundle.Trivialization.target_eq]
        exact ⟨hx₀, Set.mem_univ _⟩)
    refine (hsymm_cont.comp (f := fun x : ComplexPoint X =>
        (x, Point.evaluate (triv.X α) (coord α) x)) htriv_cont).congr ?_
    filter_upwards [(L.isOpen_baseSet α).mem_nhds hx₀] with x hx
    have hsrc : Bundle.TotalSpace.mk' ℂ x (s x) ∈ (L.localTriv α).source :=
      (L.mem_localTriv_source α _).mpr hx
    have hval : (L.localTriv α).toOpenPartialHomeomorph (Bundle.TotalSpace.mk' ℂ x (s x)) =
        (x, Point.evaluate (triv.X α) (coord α) x) :=
      Prod.ext rfl (hcoord α x hx)
    dsimp only [Function.comp_apply]
    exact (congrArg (L.localTriv α).toOpenPartialHomeomorph.symm hval.symm).trans
      ((L.localTriv α).toOpenPartialHomeomorph.left_inv hsrc)
  have hS : ∀ x ∉ Set.range (Point.map i), s x ≠ 0 := by
    intro x hx hsx
    apply hx
    rw [ComplexPoint.range_map_of_closedImmersion i, Set.mem_ofPred_eq, hsupport]
    let : AlgebraicGeometry.IsNoetherian X.left := AlgebraicGeometry.isNoetherian_of_isProjective X
    let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
    let : ∀ y : X.left, IsRegularLocalRing (X.left.presheaf.stalk y) :=
      fun y => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom y
    let α := L.indexAt x
    have hxα_over : x ∈ Point.overOpen (triv.X α) := (hbase_eq α) ▸ L.mem_baseSet_at x
    have hxα : x.underlying ∈ triv.X α := hxα_over
    have : Nonempty (triv.X α) := ⟨⟨x.underlying, hxα⟩⟩
    obtain ⟨_, ⟨W', hW'aff, rfl⟩, hxW', hW'le⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open hxα (triv.X α).isOpen
    have hW'aff' : IsAffineOpen W' := hW'aff
    have : Nonempty W' := ⟨⟨x.underlying, hxW'⟩⟩
    let a : Γ(X.left, W') := X.left.presheaf.map (homOfLE hW'le).op (coord α)
    have ha_ne : a ≠ 0 := by
      intro ha0
      have htW' : M.obj.presheaf.map (homOfLE (show W' ≤ ⊤ from le_top)).op t = 0 := by
        have h1 : M.obj.presheaf.map (homOfLE (show W' ≤ ⊤ from le_top)).op t =
            M.obj.presheaf.map (homOfLE hW'le).op
              (M.obj.presheaf.map (homOfLE le_top).op t) :=
          M.obj.presheaf.map_comp_apply (homOfLE le_top).op (homOfLE hW'le).op t
        rw [h1,
          Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
            M.obj (triv.iso α) (𝟙 (triv.X α)) (M.obj.presheaf.map (homOfLE le_top).op t)]
        erw [Scheme.Modules.map_smul]
        change a • _ = 0
        rw [ha0, zero_smul]
      have hrat0 : Scheme.Modules.rationalFunction M.obj (triv.iso α)
          ((triv.X α).isOpen.dense ⟨x.underlying, hxα⟩) ⊤ t = 0 := by
        have hcomp := Scheme.Modules.rationalFunction_map M.obj (triv.iso α)
          ((triv.X α).isOpen.dense ⟨x.underlying, hxα⟩) (homOfLE (show W' ≤ ⊤ from le_top)) t
        rw [← hcomp, htW', map_zero]
      exact ht ((Scheme.Modules.rationalFunction_eq_zero_iff M.obj (triv.iso α)
        ((triv.X α).isOpen.dense ⟨x.underlying, hxα⟩) ⊤ t).mp hrat0)
    have hxW'_over : x ∈ Point.overOpen W' := hxW'
    have hev_a : Point.evaluate W' a x = 0 :=
      (Point.evaluate_res hW'le (coord α) x hxW'_over).symm.trans hsx
    have hx_not_basic : x.underlying ∉ X.left.basicOpen a := by
      intro hmem
      have hne := (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
        (X := X) (U := W') a x hxW'_over).mp hmem
      exact hne hev_a
    -- Use `hW'aff'.isoSpec` to find a minimal prime over `a` contained in `x.underlying`.
    let eSpec := hW'aff'.isoSpec
    let px : PrimeSpectrum Γ(X.left, W') := hW'aff'.primeIdealOf ⟨x.underlying, hxW'⟩
    have ha_mem_px : a ∈ px.asIdeal := by
      by_contra hnot
      exact hx_not_basic ((hW'aff'.mem_basicOpen_iff_notMem_primeIdealOf ⟨x.underlying, hxW'⟩ a).mpr hnot)
    have : IsNoetherianRing Γ(X.left, W') :=
      AlgebraicGeometry.IsLocallyNoetherian.component_noetherian ⟨W', hW'aff'⟩
    have : IsDomain Γ(X.left, W') :=
      (X.left.germToFunctionField_injective W').isDomain _
    have ha_nzd : a ∈ nonZeroDivisors Γ(X.left, W') :=
      mem_nonZeroDivisors_of_ne_zero ha_ne
    obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem px.asIdeal).mpr ha_mem_px)
    let ySpec : TauCeti.AlgebraicGeometry.CodimensionOnePoint (Spec Γ(X.left, W')) :=
      TauCeti.AlgebraicGeometry.CodimensionOnePoint.ofMemMinimalPrimes ha_nzd hPmin
    let jW' : Spec Γ(X.left, W') ⟶ X.left := eSpec.inv ≫ Scheme.Opens.ι W'
    let E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left :=
      TauCeti.AlgebraicGeometry.CodimensionOnePoint.mapOfIsOpenImmersion jW' ySpec
    have hE'_val : (E' : X.left) = jW' ySpec.val :=
      TauCeti.AlgebraicGeometry.CodimensionOnePoint.coe_mapOfIsOpenImmersion jW' ySpec
    have hE'_W' : (E' : X.left) ∈ W' := by
      rw [hE'_val]
      exact (eSpec.inv ySpec.val).2
    have hE'α : (E' : X.left) ∈ triv.X α := hW'le hE'_W'
    have hE'_spec : (E' : X.left) ⤳ x.underlying := by
      have hspecSpec : (ySpec : Spec Γ(X.left, W')) ⤳ px :=
        (PrimeSpectrum.le_iff_specializes ySpec.val px).mp (by
          show ySpec.val.asIdeal ≤ px.asIdeal
          rw [TauCeti.AlgebraicGeometry.CodimensionOnePoint.asIdeal_ofMemMinimalPrimes ha_nzd hPmin]
          exact hPle)
      have hmap := hspecSpec.map jW'.continuous
      have hpx_img : jW' px = x.underlying := by
        change Scheme.Opens.ι W' (eSpec.inv (eSpec.hom ⟨x.underlying, hxW'⟩)) = x.underlying
        have hinv : eSpec.inv (eSpec.hom ⟨x.underlying, hxW'⟩) = ⟨x.underlying, hxW'⟩ :=
          eSpec.schemeIsoToHomeo.symm_apply_apply ⟨x.underlying, hxW'⟩
        rw [hinv]
        rfl
      rw [hE'_val, ← hpx_img]
      exact hmap
    have hE'_ord : X.left.ord (X.left.germToFunctionField (triv.X α) (coord α)) E' ≠ 0 := by
      have hgerm_eq : X.left.germToFunctionField (triv.X α) (coord α) =
          algebraMap (X.left.presheaf.stalk (E' : X.left)) X.left.functionField
            (X.left.presheaf.germ W' (E' : X.left) hE'_W' a) := by
        rw [X.left.algebraMap_germ_eq_germToFunctionField hE'_W' a]
        change X.left.germToFunctionField (triv.X α) (coord α) =
          X.left.germToFunctionField W' (X.left.presheaf.map (homOfLE hW'le).op (coord α))
        rw [← X.left.algebraMap_germ_eq_germToFunctionField hE'α (coord α),
          ← X.left.algebraMap_germ_eq_germToFunctionField hE'_W' _]
        exact congrArg (algebraMap (X.left.presheaf.stalk (E' : X.left)) X.left.functionField)
          (X.left.presheaf.germ_res_apply (homOfLE hW'le) (E' : X.left) hE'_W' (coord α)).symm
      rw [hgerm_eq]
      have ha_germ_ne : X.left.presheaf.germ W' (E' : X.left) hE'_W' a ≠ 0 := by
        intro h0
        have hf0 : X.left.germToFunctionField W' a = 0 := by
          rw [← X.left.algebraMap_germ_eq_germToFunctionField hE'_W' a, h0, map_zero]
        exact ha_ne (X.left.germToFunctionField_injective W' (by rw [hf0, map_zero]))
      intro hord0
      have hnotmem := (TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff
        E'.property specializes_rfl ha_germ_ne).mp hord0
      apply hnotmem
      rw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hmemBasic : (E' : X.left) ∈ X.left.basicOpen a :=
        (X.left.mem_basicOpen' a ⟨(E' : X.left), hE'_W'⟩).mpr hu
      have hnotMemP := (hW'aff'.mem_basicOpen_iff_notMem_primeIdealOf ⟨(E' : X.left), hE'_W'⟩ a).mp hmemBasic
      have hprime_eq : hW'aff'.primeIdealOf ⟨(E' : X.left), hE'_W'⟩ = ySpec.val := by
        have hsub : (⟨(E' : X.left), hE'_W'⟩ : (W' : Scheme)) = eSpec.inv ySpec.val :=
          Subtype.ext hE'_val
        rw [hsub]
        change eSpec.hom (eSpec.inv ySpec.val) = ySpec.val
        exact congrFun (congrArg (fun f : Spec Γ(X.left, W') ⟶ Spec Γ(X.left, W') =>
          (f : Spec Γ(X.left, W') → Spec Γ(X.left, W'))) eSpec.inv_hom_id) ySpec.val
      rw [hprime_eq] at hnotMemP
      have ha_mem_y : a ∈ ySpec.val.asIdeal := by
        rw [TauCeti.AlgebraicGeometry.CodimensionOnePoint.asIdeal_ofMemMinimalPrimes ha_nzd hPmin]
        exact hPmin.1.2 (Ideal.mem_span_singleton_self a)
      exact hnotMemP ha_mem_y
    have hcoeff_ne : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E' ≠ 0 := by
      have hcf := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff
        (k := k) M.obj t ht (triv.X α) (triv.iso α) (triv.X α) (triv.iso α) E' hE'α hE'α).1
      rw [hcf]
      exact hE'_ord
    have hE'_eq : E' = E₀ := by
      by_contra hne
      exact hcoeff_ne (hother E' hne)
    rw [← hE'_eq]
    exact specializes_iff_mem_closure.mp hE'_spec
  exact ⟨s, hs, hS, hcoord⟩

end HodgeAtoms
