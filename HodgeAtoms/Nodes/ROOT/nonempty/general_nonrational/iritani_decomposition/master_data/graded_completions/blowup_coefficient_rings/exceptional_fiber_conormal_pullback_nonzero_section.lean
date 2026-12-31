module

public meta import HodgeAtoms.Blueprint.Attr
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
import StacksFrontier.AlgebraicGeometry.Curves.UniformizerDifferential
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericFibreFunctionFieldIso
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Modules.UnitStalk
import StacksFrontier.AlgebraicGeometry.Variety.Tangent.MaximalIdealCotangent
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- A witness in the stalk kernel `J` outside `𝔪J` gives a nonzero global section of the
pullback of the conormal sheaf to a `K`-point: the fibre `J/𝔪J` is nonzero, and the section is
built from a germ representing the witness. -/
@[blueprint "exceptional_fiber_conormal_pullback_nonzero_section"]
theorem exceptionalFiberConormalPullbackNonzeroSection
    {K : Type} [Field K] {Z X : Scheme} (j : Z ⟶ X) [IsClosedImmersion j]
    (z : Spec (CommRingCat.of K) ⟶ Z)
    (hwit : ∃ a : X.presheaf.stalk (j (z (IsLocalRing.closedPoint K))),
      a ∈ RingHom.ker (j.stalkMap (z (IsLocalRing.closedPoint K))).hom ∧
      a ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk (j (z (IsLocalRing.closedPoint K)))) •
        RingHom.ker (j.stalkMap (z (IsLocalRing.closedPoint K))).hom) :
    ∃ s : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback z).obj j.conormal.obj), s ≠ 0 := by
  have hsub : Subsingleton (Spec (CommRingCat.of K)) := by
    constructor
    intro x y
    apply PrimeSpectrum.ext
    have hx : x.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top x.asIdeal with h | h
      · exact h
      · exact absurd h x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top y.asIdeal with h | h
      · exact h
      · exact absurd h y.isPrime.ne_top
    rw [hx, hy]
  set pt : (Spec (CommRingCat.of K)) := IsLocalRing.closedPoint K with hpt_def
  set ξ : Z := z pt with hξ_def
  set y : X := j ξ with hy_def
  set w : Spec (CommRingCat.of K) ⟶ X := z ≫ j with hw_def
  have hwy : w pt = y := rfl
  letI : Algebra (X.presheaf.stalk y) ((Spec (CommRingCat.of K)).presheaf.stalk pt) :=
    (w.stalkMap pt).hom.toAlgebra
  obtain ⟨a, haJ, ha𝔪⟩ := hwit
  -- The stalk of the ideal sheaf at `y` maps onto `J`, by definition of both.
  -- Transport the stalk of the inclusion from the unit-module stalk to `𝒪_{X,y}`.
  set L2 : ((Scheme.Hom.ker j).sheaf.presheaf.stalk y) →ₗ[X.presheaf.stalk y]
      (X.presheaf.stalk y) :=
    (Stacks.UnitStalk.unitStalkLinearEquiv X y).symm.toLinearMap ∘ₗ
      (Scheme.Hom.ker j).sheafι.stalkₗ y with hL2_def
  have hL2_germ : ∀ {U : X.Opens} (hU : y ∈ U) (s : Γ((Scheme.Hom.ker j).sheaf, U)),
      L2 (((Scheme.Hom.ker j).sheaf).presheaf.germ U y hU s) =
        X.presheaf.germ U y hU ((Scheme.Hom.ker j).sheafι.app U s) := by
    intro U hU s
    have h1 := Scheme.Modules.Hom.stalkₗ_germ (Scheme.Hom.ker j).sheafι U y hU s
    have hkey : L2 (((Scheme.Hom.ker j).sheaf).presheaf.germ U y hU s) =
        (Stacks.UnitStalk.unitStalkLinearEquiv X y).symm
          (((Stacks.UnitStalk.unitModule X).presheaf.germ U y hU)
            ((Scheme.Hom.ker j).sheafι.app U s)) :=
      congrArg _ h1
    rw [hkey,
      ← Stacks.UnitStalk.unitStalkLinearEquiv_germ X y U hU ((Scheme.Hom.ker j).sheafι.app U s),
      LinearEquiv.symm_apply_apply]
  have hstalk_def : Stacks.AlgebraicGeometry.IdealSheafData.stalk (Scheme.Hom.ker j) y =
      ⨆ (U : X.affineOpens) (hs : y ∈ U.val),
        ((Scheme.Hom.ker j).ideal U).map (X.presheaf.germ U.val y hs).hom := rfl
  have hstalk_eq : Stacks.AlgebraicGeometry.IdealSheafData.stalk (Scheme.Hom.ker j) y =
      RingHom.ker (j.stalkMap ξ).hom :=
    Stacks.AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion j ξ
  have hgen : ∀ (U : X.affineOpens) (hs : y ∈ U.val) (s : Γ(X, U.val)),
      s ∈ (Scheme.Hom.ker j).ideal U →
      X.presheaf.germ U.val y hs s ∈ LinearMap.range L2 := by
    intro U hs s hs_mem
    have hs_sec : s ∈ (Scheme.Hom.ker j).sections U.val := by
      rw [Scheme.IdealSheafData.sections_eq_ideal]
      exact hs_mem
    refine ⟨((Scheme.Hom.ker j).sheaf).presheaf.germ U.val y hs
      ((Scheme.Hom.ker j).sectionMk s hs_sec), ?_⟩
    rw [hL2_germ, Scheme.IdealSheafData.sheafι_app_sectionMk]
  have hstalk_le_range : Stacks.AlgebraicGeometry.IdealSheafData.stalk (Scheme.Hom.ker j) y ≤
      (LinearMap.range L2 : Ideal (X.presheaf.stalk y)) := by
    rw [hstalk_def]
    apply iSup_le
    intro U
    apply iSup_le
    intro hs
    rw [Ideal.map_le_iff_le_comap]
    intro s hs_mem
    exact hgen U hs s hs_mem
  have hrange_le_stalk : ∀ b ∈ LinearMap.range L2,
      b ∈ Stacks.AlgebraicGeometry.IdealSheafData.stalk (Scheme.Hom.ker j) y := by
    rintro b ⟨t0, rfl⟩
    obtain ⟨U, hU, s, hs⟩ := (Scheme.Hom.ker j).sheaf.presheaf.exists_germ_eq t0
    obtain ⟨V, hVaff, hyV, hVsub⟩ := exists_isAffineOpen_mem_and_subset hU
    have hVU : V ≤ U := hVsub
    have hsV_germ : (Scheme.Hom.ker j).sheaf.presheaf.germ V y hyV
        ((Scheme.Hom.ker j).sheaf.presheaf.map (homOfLE hVU).op s) = t0 := by
      rw [TopCat.Presheaf.germ_res_apply]
      exact hs
    have hfV : (Scheme.Hom.ker j).sheafι.app V
        ((Scheme.Hom.ker j).sheaf.presheaf.map (homOfLE hVU).op s) ∈
        (Scheme.Hom.ker j).ideal ⟨V, hVaff⟩ := by
      have hmem := Scheme.IdealSheafData.sheafι_app_mem (Scheme.Hom.ker j) V
        ((Scheme.Hom.ker j).sheaf.presheaf.map (homOfLE hVU).op s)
      have hmem2 : (Scheme.Hom.ker j).sheafι.app V
          ((Scheme.Hom.ker j).sheaf.presheaf.map (homOfLE hVU).op s) ∈
          (Scheme.Hom.ker j).sections (⟨V, hVaff⟩ : X.affineOpens).val := hmem
      rwa [Scheme.IdealSheafData.sections_eq_ideal] at hmem2
    rw [← hsV_germ, hL2_germ]
    have hle : Ideal.map (X.presheaf.germ V y hyV).hom ((Scheme.Hom.ker j).ideal ⟨V, hVaff⟩) ≤
        Stacks.AlgebraicGeometry.IdealSheafData.stalk (Scheme.Hom.ker j) y := by
      rw [hstalk_def]
      exact le_iSup_of_le ⟨V, hVaff⟩ (le_iSup_of_le hyV le_rfl)
    exact hle (Ideal.mem_map_of_mem (X.presheaf.germ V y hyV).hom hfV)
  have hrange_iff : ∀ b : X.presheaf.stalk y,
      b ∈ LinearMap.range L2 ↔ b ∈ RingHom.ker (j.stalkMap ξ).hom := by
    intro b
    constructor
    · intro hb
      rw [← hstalk_eq]
      exact hrange_le_stalk b hb
    · intro hb
      apply hstalk_le_range
      rw [hstalk_eq]
      exact hb
  obtain ⟨t, ht⟩ : ∃ t, L2 t = a := (hrange_iff a).mpr haJ
  have ht_notin : t ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk y) •
      (⊤ : Submodule (X.presheaf.stalk y) ((Scheme.Hom.ker j).sheaf.presheaf.stalk y)) := by
    intro htmem
    apply ha𝔪
    have key : ∀ z ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) •
        (⊤ : Submodule (X.presheaf.stalk y) ((Scheme.Hom.ker j).sheaf.presheaf.stalk y)),
        L2 z ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) •
          RingHom.ker (j.stalkMap ξ).hom := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun r hr z _ => ?_)
        (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      rw [map_smul]
      exact Submodule.smul_mem_smul hr ((hrange_iff (L2 z)).mp ⟨z, rfl⟩)
    rw [← ht]
    exact key t htmem
  -- Represent `t` by a section over an open neighbourhood of `y`.
  obtain ⟨U, hU, m, hm⟩ := (Scheme.Hom.ker j).sheaf.presheaf.exists_germ_eq t
  -- The pullback section over `w ⁻¹ᵁ U`, which is the whole of `Spec K`.
  have hpre_top : w ⁻¹ᵁ U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hx : x = pt := Subsingleton.elim x pt
    rw [hx]
    show w pt ∈ U
    rw [hwy]
    exact hU
  let sU := ((Scheme.Modules.pullbackPushforwardAdjunction w).unit.app
    (Scheme.Hom.ker j).sheaf).val.app (Opposite.op U) m
  let sTop : Γ(((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf), ⊤) :=
    ((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf.map
      (homOfLE hpre_top.symm.le).op sU
  have hgerm_sTop : ((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf.germ
        ⊤ pt trivial sTop =
      ((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf.germ
        (w ⁻¹ᵁ U) pt hU sU := by
    show ((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf.germ
        ⊤ pt trivial
        (((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf.map
          (homOfLE hpre_top.symm.le).op sU) = _
    exact TopCat.Presheaf.germ_res_apply
      (((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf)
      (homOfLE hpre_top.symm.le) pt trivial
      (show Γ(((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf), w ⁻¹ᵁ U) from sU)
  -- Its tensor fibre is `1 ⊗ t`, nonzero by the local algebra computation.
  have htensor_ne : (1 : (Spec (CommRingCat.of K)).presheaf.stalk pt) ⊗ₜ[X.presheaf.stalk y] t ≠ 0 := by
    intro h0
    set φK : (X.presheaf.stalk y) →+* K :=
      (Stacks.AlgebraicGeometry.specFieldStalkIso pt).inv.hom.comp (w.stalkMap pt).hom with hφK_def
    letI : Algebra (X.presheaf.stalk y) K := φK.toAlgebra
    have hKvanish : ∀ r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y),
        algebraMap (X.presheaf.stalk y) K r = 0 := by
      intro r hr
      haveI : IsLocalHom (w.stalkMap pt).hom := Stacks.AlgebraicGeometry.stalkMapIsLocalHom w pt
      have h1 : ¬IsUnit ((w.stalkMap pt).hom r) := map_nonunit (w.stalkMap pt).hom r hr
      have h2 : ¬IsUnit (φK r) := by
        intro hu
        apply h1
        have heq : (Stacks.AlgebraicGeometry.specFieldStalkIso pt).hom.hom (φK r) = (w.stalkMap pt).hom r := by
          have h := CategoryTheory.ConcreteCategory.congr_hom
            (Stacks.AlgebraicGeometry.specFieldStalkIso pt).inv_hom_id ((w.stalkMap pt).hom r)
          simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
          exact h
        rw [← heq]
        exact hu.map _
      show φK r = 0
      by_contra hx
      exact h2 (isUnit_iff_ne_zero.mpr hx)
    have hKtensor : (1 : K) ⊗ₜ[X.presheaf.stalk y] t ≠ 0 := by
      obtain ⟨ψ, hψ⟩ := Stacks.TensorProduct.exists_linearMap_residue_ne_zero ht_notin
      letI : Field ((X.presheaf.stalk y) ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk y)) :=
        Ideal.Quotient.field _
      let φbar : ((X.presheaf.stalk y) ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk y)) →+* K :=
        Ideal.Quotient.lift _ (algebraMap (X.presheaf.stalk y) K) hKvanish
      have hinj : Function.Injective φbar := RingHom.injective φbar
      have hφbar_mk : ∀ r : (X.presheaf.stalk y),
          φbar (Ideal.Quotient.mk _ r) = algebraMap (X.presheaf.stalk y) K r :=
        fun r => Ideal.Quotient.lift_mk _ (algebraMap (X.presheaf.stalk y) K) hKvanish
      let ψ' : ((Scheme.Hom.ker j).sheaf.presheaf.stalk y) →ₗ[X.presheaf.stalk y] K :=
        { toFun := fun m => φbar (ψ m)
          map_add' := fun a b => by simp
          map_smul' := by
            intro r m
            simp only [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
              RingHom.id_apply, map_mul, hφbar_mk] }
      let Φ : K ⊗[X.presheaf.stalk y] ((Scheme.Hom.ker j).sheaf.presheaf.stalk y) →ₗ[X.presheaf.stalk y] K :=
        TensorProduct.lift ((LinearMap.mul (X.presheaf.stalk y) K).compl₁₂ LinearMap.id ψ')
      intro hzero
      have h1 : Φ ((1 : K) ⊗ₜ[X.presheaf.stalk y] t) = 0 := by rw [hzero]; exact map_zero _
      rw [TensorProduct.lift.tmul] at h1
      simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.mul_apply'] at h1
      have h2 : ψ' t = 0 := by simpa using h1
      have h3 : φbar (ψ t) = 0 := h2
      exact hψ (hinj (by rw [h3, map_zero]))
    let eLK : ((Spec (CommRingCat.of K)).presheaf.stalk pt) →ₗ[X.presheaf.stalk y] K :=
      { toFun := fun s => (Stacks.AlgebraicGeometry.specFieldStalkIso pt).inv.hom s
        map_add' := fun a b => map_add _ _ _
        map_smul' := by
          intro r s
          show (Stacks.AlgebraicGeometry.specFieldStalkIso pt).inv.hom ((w.stalkMap pt).hom r * s) =
            (Stacks.AlgebraicGeometry.specFieldStalkIso pt).inv.hom ((w.stalkMap pt).hom r) *
              (Stacks.AlgebraicGeometry.specFieldStalkIso pt).inv.hom s
          rw [map_mul] }
    have heLK1 : eLK 1 = 1 := by
      show (Stacks.AlgebraicGeometry.specFieldStalkIso pt).inv.hom 1 = 1
      exact map_one _
    have hmap := congrArg (TensorProduct.map eLK LinearMap.id) h0
    rw [TensorProduct.map_tmul, heLK1, LinearMap.id_apply, map_zero] at hmap
    exact hKtensor hmap
  have hgerm_eq : Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv w (Scheme.Hom.ker j).sheaf pt
      (((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf.germ
        ⊤ pt trivial sTop) =
      (1 : (Spec (CommRingCat.of K)).presheaf.stalk pt) ⊗ₜ[X.presheaf.stalk y] t := by
    rw [hgerm_sTop]
    have h := Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv_germ w (Scheme.Hom.ker j).sheaf pt U hU m
    have hm' : (ConcreteCategory.hom
        (TopCat.Presheaf.germ (Scheme.Hom.ker j).sheaf.val.presheaf U (w pt) hU)) m = t := hm
    rw [hm'] at h
    exact h
  have hsTop_ne : sTop ≠ 0 := by
    intro h0
    apply htensor_ne
    have hg0 : ((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf).presheaf.germ
        ⊤ pt trivial sTop = 0 := by
      rw [h0]
      exact map_zero _
    rw [← hgerm_eq, hg0]
    exact map_zero _
  -- Transport along the conormal identification and pullback composition.
  have hiso : (Scheme.Modules.pullback z).obj j.conormal.obj ≅
      (Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf :=
    ((Scheme.Modules.pullback z).mapIso j.conormalObjIsoPullbackKer).trans
      ((Scheme.Modules.pullbackComp z j).app _)
  let s1 : moduleSpecΓFunctor.obj
      ((Scheme.Modules.pullback w).obj (Scheme.Hom.ker j).sheaf) := sTop
  have hs1_ne : s1 ≠ 0 := hsTop_ne
  refine ⟨ConcreteCategory.hom (moduleSpecΓFunctor.mapIso hiso).inv s1, ?_⟩
  intro h0
  apply hs1_ne
  have hinj := (ConcreteCategory.bijective_of_isIso
    (moduleSpecΓFunctor.mapIso hiso).inv).injective
  apply hinj
  simp only [map_zero]
  exact h0

end HodgeAtoms.BlowupCoefficientRings
