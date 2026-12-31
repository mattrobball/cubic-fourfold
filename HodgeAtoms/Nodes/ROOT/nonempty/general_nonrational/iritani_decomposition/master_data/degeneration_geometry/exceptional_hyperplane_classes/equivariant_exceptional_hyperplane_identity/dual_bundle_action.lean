module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom

public section

open Bundle CategoryTheory Topology
open scoped Bundle

namespace HodgeAtoms

/-- The Hom dual line bundle of a `ℂˣ`-equivariant complex line bundle, with the topology
induced from Mathlib's Hom bundle, carries a FiberBundle and VectorBundle structure with model
fibre `ℂ` (charts transported from the Hom charts by evaluation at `1`), and the displayed
inverse-precomposition action satisfies the identity, multiplication and continuity laws and
preserves evaluation. -/
@[blueprint "HodgeAtoms.equivariantDualBundleAction"]
theorem equivariantDualBundleAction
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    let D := fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y
    -- Keep the topology of Mathlib's Hom bundle when using ℂ as the model fiber.
    letI : TopologicalSpace (TotalSpace ℂ D) :=
      TopologicalSpace.induced
        (fun p : TotalSpace ℂ D => (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D)) inferInstance
    let ρD (t : ℂˣ) (y : Y) : D y →L[ℂ] D (t • y) :=
      let inverseOnFiber : L (t • y) →L[ℂ] L y :=
        congrArg (fun z => L (t • y) →L[ℂ] L z) (inv_smul_smul t y) ▸ ρ t⁻¹ (t • y)
      inverseOnFiber.precomp (G := ℂ)
    ∃ dualFiberBundle : FiberBundle ℂ D,
    letI := dualFiberBundle
    ∃ dualVectorBundle : VectorBundle ℂ ℂ D,
    letI := dualVectorBundle
    ∃ (hD₁ : ∀ (y : Y) (v : D y),
        (⟨(1 : ℂˣ) • y, ρD 1 y v⟩ : TotalSpace ℂ D) = ⟨y, v⟩)
      (hDₘ : ∀ (s t : ℂˣ) (y : Y) (v : D y),
        (⟨(s * t) • y, ρD (s * t) y v⟩ : TotalSpace ℂ D) =
          ⟨s • t • y, ρD s (t • y) (ρD t y v)⟩)
      (hDcont : Continuous (fun p : ℂˣ × TotalSpace ℂ D =>
        (⟨p.1 • p.2.1, ρD p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ D))),
      (∀ (t : ℂˣ) (y : Y) (φ : D y) (v : L y), ρD t y φ (ρ t y v) = φ v) := by
  classical
  set D : Y → Type := fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y with hDdef
  set ι : TotalSpace ℂ D → TotalSpace (ℂ →L[ℂ] ℂ) D := fun p => ⟨p.1, p.2⟩ with hιdef
  letI : TopologicalSpace (TotalSpace ℂ D) := TopologicalSpace.induced ι inferInstance
  set invF : ∀ (t : ℂˣ) (y : Y), L (t • y) →L[ℂ] L y := fun t y =>
    cast (congrArg (fun z => L (t • y) →L[ℂ] L z) (inv_smul_smul t y))
      (ρ t⁻¹ (t • y)) with hinvFdef
  set ρD : ∀ (t : ℂˣ) (y : Y), D y →L[ℂ] D (t • y) := fun t y =>
    (invF t y).precomp (G := ℂ) with hρDdef
  have hproj_cont : Continuous (Bundle.TotalSpace.proj : TotalSpace ℂ D → Y) := by
    have hιcont : Continuous (ι : TotalSpace ℂ D → TotalSpace (ℂ →L[ℂ] ℂ) D) :=
      continuous_induced_dom
    exact (FiberBundle.continuous_proj (F := ℂ →L[ℂ] ℂ) (E := D)).comp hιcont
  have hsnd_heq : ∀ {x y' : TotalSpace ℂ L}, x = y' → HEq x.snd y'.snd := by
    intro x y' hxy
    subst hxy
    exact HEq.rfl
  have hcong_rho : ∀ {z₁ z₂ : Y} (hzz : z₁ = z₂) (r : ℂˣ) (u : L z₁) (u' : L z₂),
      HEq u u' → HEq (ρ r z₁ u) (ρ r z₂ u') := by
    intro z₁ z₂ hzz r u u' huu
    subst hzz
    rw [eq_of_heq huu]
  have hcast_apply : ∀ {a b : Y} (h : a = b) (t : ℂˣ) (y : Y)
      (φ : L (t • y) →L[ℂ] L a) (w : L (t • y)),
      HEq ((cast (congrArg (fun z => L (t • y) →L[ℂ] L z) h) φ) w) (φ w) := by
    intro a b h t y φ w
    subst h
    exact HEq.rfl
  have hinv_heq : ∀ (t : ℂˣ) (y : Y) (w : L (t • y)),
      HEq (invF t y w) (ρ t⁻¹ (t • y) w) := by
    intro t y w
    rw [hinvFdef]
    exact hcast_apply (inv_smul_smul t y) t y (ρ t⁻¹ (t • y)) w
  have hinv_rho : ∀ (t : ℂˣ) (y : Y) (v : L y), invF t y (ρ t y v) = v := by
    intro t y v
    apply eq_of_heq
    refine (hinv_heq t y (ρ t y v)).trans ?_
    have h := hₘ t⁻¹ t y v
    rw [inv_mul_cancel] at h
    exact (hsnd_heq h).symm.trans (hsnd_heq (h₁ y v))
  have hρD_apply : ∀ (t : ℂˣ) (y : Y) (φ : D y) (w : L (t • y)),
      ρD t y φ w = φ (invF t y w) := by
    intro t y φ w
    rw [hρDdef]
    rfl
  have heval : ∀ (t : ℂˣ) (y : Y) (φ : D y) (v : L y), ρD t y φ (ρ t y v) = φ v := by
    intro t y φ v
    rw [hρD_apply, hinv_rho]
  have hclm_heq_ext : ∀ {a b : Y} (hab : a = b) (φ : D a) (ψ : D b),
      (∀ (v : L a) (w : L b), HEq v w → HEq (φ v) (ψ w)) → HEq φ ψ := by
    intro a b hab φ ψ h
    subst hab
    have heq : φ = ψ :=
      ContinuousLinearMap.ext fun v => eq_of_heq (h v v HEq.rfl)
    rw [heq]
  have hD₁ : ∀ (y : Y) (φ : D y),
      (⟨(1 : ℂˣ) • y, ρD 1 y φ⟩ : TotalSpace ℂ D) = ⟨y, φ⟩ := by
    intro y φ
    refine TotalSpace.ext_iff.2 ⟨one_smul ℂˣ y, ?_⟩
    refine (hclm_heq_ext (one_smul ℂˣ y).symm φ (ρD 1 y φ) ?_).symm
    intro v w hvw
    have h1 : invF 1 y w = v := by
      apply eq_of_heq
      refine (hinv_heq 1 y w).trans ?_
      refine (hcong_rho (one_smul ℂˣ y) 1⁻¹ w v hvw.symm).trans ?_
      rw [inv_one]
      exact hsnd_heq (h₁ y v)
    show HEq (φ v) (ρD 1 y φ w)
    rw [hρD_apply, h1]
  have hDₘ : ∀ (s t : ℂˣ) (y : Y) (φ : D y),
      (⟨(s * t) • y, ρD (s * t) y φ⟩ : TotalSpace ℂ D) =
        ⟨s • t • y, ρD s (t • y) (ρD t y φ)⟩ := by
    intro s t y φ
    refine TotalSpace.ext_iff.2 ⟨mul_smul s t y, ?_⟩
    refine hclm_heq_ext (mul_smul s t y) (ρD (s * t) y φ) (ρD s (t • y) (ρD t y φ)) ?_
    intro v w hvw
    have h1 : invF (s * t) y v = invF t y (invF s (t • y) w) := by
      apply eq_of_heq
      refine (hinv_heq (s * t) y v).trans ?_
      rw [mul_inv_rev]
      refine (hcong_rho (mul_smul s t y) (t⁻¹ * s⁻¹) v w hvw).trans ?_
      refine (hsnd_heq (hₘ t⁻¹ s⁻¹ (s • t • y) w)).trans ?_
      refine (hcong_rho (inv_smul_smul s (t • y)) t⁻¹
        (ρ s⁻¹ (s • t • y) w) (invF s (t • y) w) (hinv_heq s (t • y) w).symm).trans ?_
      exact (hinv_heq t y (invF s (t • y) w)).symm
    show HEq (ρD (s * t) y φ v) (ρD s (t • y) (ρD t y φ) w)
    rw [hρD_apply, hρD_apply, hρD_apply, h1]
  -- Dual charts.
  set eDual : ∀ y₀ : Y, Trivialization ℂ (π ℂ D) := fun y₀ =>
    let e₀ := trivializationAt ℂ L y₀
    { toFun := fun p => ⟨p.1, p.2 (e₀.symmL ℂ p.1 1)⟩
      invFun := fun p => ⟨p.1, p.2 • e₀.continuousLinearMapAt ℂ p.1⟩
      source := π ℂ D ⁻¹' e₀.baseSet
      target := e₀.baseSet ×ˢ Set.univ
      map_source' := fun p hp => ⟨hp, Set.mem_univ _⟩
      map_target' := fun p hp => hp.1
      left_inv' := by
        intro p hp
        refine TotalSpace.ext_iff.2 ⟨rfl, ?_⟩
        have heq : (p.2 (e₀.symmL ℂ p.1 1)) • e₀.continuousLinearMapAt ℂ p.1 = p.2 :=
          ContinuousLinearMap.ext fun v => by
            have hv1 : e₀.symmL ℂ p.1 (e₀.continuousLinearMapAt ℂ p.1 v) = v :=
              e₀.symmL_continuousLinearMapAt hp v
            have hv2 : e₀.symmL ℂ p.1 (e₀.continuousLinearMapAt ℂ p.1 v) =
                (e₀.continuousLinearMapAt ℂ p.1 v) • e₀.symmL ℂ p.1 1 := by
              rw [← map_smul]
              simp
            have hv : v = (e₀.continuousLinearMapAt ℂ p.1 v) • e₀.symmL ℂ p.1 1 :=
              hv1.symm.trans hv2
            show ((p.2 (e₀.symmL ℂ p.1 1)) • e₀.continuousLinearMapAt ℂ p.1) v = p.2 v
            rw [ContinuousLinearMap.smul_apply]
            conv_rhs => rw [hv]
            rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
        show HEq ((p.2 (e₀.symmL ℂ p.1 1)) • e₀.continuousLinearMapAt ℂ p.1) p.2
        rw [heq]
      right_inv' := by
        intro p hp
        refine Prod.ext rfl ?_
        show (p.2 • e₀.continuousLinearMapAt ℂ p.1) (e₀.symmL ℂ p.1 1) = p.2
        rw [ContinuousLinearMap.smul_apply, e₀.continuousLinearMapAt_symmL hp.1 1, smul_eq_mul,
          mul_one]
      open_source := e₀.open_baseSet.preimage hproj_cont
      open_target := e₀.open_baseSet.prod isOpen_univ
      continuousOn_toFun := by
        have h1 : ContinuousOn
            (fun p : TotalSpace ℂ D => (⟨p.1, e₀.symmL ℂ p.1 1⟩ : TotalSpace ℂ L))
            (π ℂ D ⁻¹' e₀.baseSet) := by
          refine ContinuousOn.congr
            (f := (fun z : Y × ℂ => TotalSpace.mk' ℂ z.1 (e₀.symm z.1 z.2)) ∘
              (fun p : TotalSpace ℂ D => (p.1, (1 : ℂ)))) ?_ (fun p hp => ?_)
          · exact e₀.continuousOn_symm.comp
              (ContinuousOn.prodMk hproj_cont.continuousOn continuousOn_const)
              (fun p hp => ⟨hp, Set.mem_univ 1⟩)
          · exact congrArg (fun v => (⟨p.1, v⟩ : TotalSpace ℂ L)) (e₀.symmL_apply hp 1)
        have h2 : ContinuousOn
            (fun p : TotalSpace ℂ D =>
              (⟨p.1, p.2 (e₀.symmL ℂ p.1 1)⟩ : TotalSpace ℂ (Bundle.Trivial Y ℂ)))
            (π ℂ D ⁻¹' e₀.baseSet) :=
          ContinuousOn.clm_bundle_apply continuous_induced_dom.continuousOn h1
        have h3 := (continuous_snd.comp
          (Bundle.Trivial.homeomorphProd Y ℂ).continuous).comp_continuousOn h2
        refine ContinuousOn.prodMk hproj_cont.continuousOn ?_
        exact h3
      continuousOn_invFun := by
        have hτ : ∀ (b : Y) (c : ℂ),
            ((trivializationAt ℂ (Bundle.Trivial Y ℂ) y₀).symmL ℂ b) c = c := by
          intro b c
          have hb : b ∈ (trivializationAt ℂ (Bundle.Trivial Y ℂ) y₀).baseSet :=
            Set.mem_univ b
          rw [Trivialization.symmL_apply _ hb c]
          exact Bundle.Trivial.trivialization_symm_apply Y ℂ b c
        have hcont : ContinuousOn
            (fun p : Y × ℂ =>
              (⟨p.1, p.2 • e₀.continuousLinearMapAt ℂ p.1⟩ :
                TotalSpace (ℂ →L[ℂ] ℂ) D))
            (e₀.baseSet ×ˢ Set.univ) := by
          refine ContinuousOn.congr
            (f := (fun z : Y × (ℂ →L[ℂ] ℂ) =>
              TotalSpace.mk' (ℂ →L[ℂ] ℂ) z.1
                ((trivializationAt (ℂ →L[ℂ] ℂ) D y₀).symm z.1 z.2)) ∘
              (fun p : Y × ℂ => (p.1, p.2 • ContinuousLinearMap.id ℂ ℂ))) ?_
            (fun p hp => ?_)
          · refine (trivializationAt (ℂ →L[ℂ] ℂ) D y₀).continuousOn_symm.comp
              (ContinuousOn.prodMk continuousOn_fst
                (ContinuousOn.smul continuousOn_snd continuousOn_const)) ?_
            intro p hp
            rw [hom_trivializationAt_baseSet]
            exact ⟨⟨hp.1, Set.mem_univ p.1⟩, Set.mem_univ _⟩
          · refine TotalSpace.ext_iff.2 ⟨rfl, ?_⟩
            rw [hom_trivializationAt]
            have hcomp : ((trivializationAt ℂ (Bundle.Trivial Y ℂ) y₀).symmL ℂ p.1).comp
                  ((p.2 • ContinuousLinearMap.id ℂ ℂ).comp
                    (e₀.continuousLinearMapAt ℂ p.1)) =
                p.2 • e₀.continuousLinearMapAt ℂ p.1 :=
              ContinuousLinearMap.ext fun v => by
                simp [ContinuousLinearMap.comp_apply, hτ]
            show HEq (p.2 • e₀.continuousLinearMapAt ℂ p.1)
              ((Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℂ)
                (trivializationAt ℂ L y₀)
                (trivializationAt ℂ (Bundle.Trivial Y ℂ) y₀)).symm p.1
                  (p.2 • ContinuousLinearMap.id ℂ ℂ))
            rw [Bundle.Pretrivialization.continuousLinearMap_symm_apply']
            · exact hcomp.symm.heq
            · exact ⟨hp.1, Set.mem_univ p.1⟩
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_induced_rng.mpr ?_
        exact hcont.comp_continuous continuous_subtype_val (fun x => x.2)
      baseSet := e₀.baseSet
      open_baseSet := e₀.open_baseSet
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun p _ => rfl } with heDualdef
  set hfb : FiberBundle ℂ D :=
    { totalSpaceMk_isInducing' := by
        intro b
        have hι : IsInducing (ι : TotalSpace ℂ D → TotalSpace (ℂ →L[ℂ] ℂ) D) :=
          IsInducing.induced ι
        exact hι.of_comp_iff.mp
          (FiberBundle.totalSpaceMk_isInducing (F := ℂ →L[ℂ] ℂ) (E := D) b)
      trivializationAtlas' := Set.range eDual
      trivializationAt' := eDual
      mem_baseSet_trivializationAt' := by
        intro y₀
        have hmem : (⟨y₀, 0⟩ : TotalSpace ℂ D) ∈ (eDual y₀).source := by
          rw [(eDual y₀).source_eq]
          exact mem_baseSet_trivializationAt ℂ L y₀
        exact (eDual y₀).mem_source.mp hmem
      trivialization_mem_atlas' := fun y₀ => ⟨y₀, rfl⟩ } with hhfbdef
  letI := hfb
  have hlin : ∀ y₀ : Y, (eDual y₀).IsLinear ℂ := by
    intro y₀
    refine ⟨fun b _ => ⟨?_, ?_⟩⟩
    · intro φ ψ
      show (φ + ψ) ((trivializationAt ℂ L y₀).symmL ℂ b 1) =
        φ ((trivializationAt ℂ L y₀).symmL ℂ b 1) +
          ψ ((trivializationAt ℂ L y₀).symmL ℂ b 1)
      rw [ContinuousLinearMap.add_apply]
    · intro c φ
      show (c • φ) ((trivializationAt ℂ L y₀).symmL ℂ b 1) =
        c • φ ((trivializationAt ℂ L y₀).symmL ℂ b 1)
      rw [ContinuousLinearMap.smul_apply]
  have hvb : VectorBundle ℂ ℂ D :=
    { trivialization_linear' := by
        intro e he
        have hmem : e ∈ Set.range eDual := he.out
        obtain ⟨y₀, rfl⟩ := hmem
        exact hlin y₀
      continuousOn_coordChange' := by
        intro e₁ e₂ _ _
        have hmem₁ : e₁ ∈ Set.range eDual := (inferInstance : MemTrivializationAtlas e₁).out
        have hmem₂ : e₂ ∈ Set.range eDual := (inferInstance : MemTrivializationAtlas e₂).out
        obtain ⟨y₁, rfl⟩ := hmem₁
        obtain ⟨y₂, rfl⟩ := hmem₂
        haveI := hlin y₁
        haveI := hlin y₂
        have hs : ContinuousOn
            (fun b => (trivializationAt ℂ L y₁).continuousLinearMapAt ℂ b
              ((trivializationAt ℂ L y₂).symmL ℂ b 1))
            ((trivializationAt ℂ L y₁).baseSet ∩ (trivializationAt ℂ L y₂).baseSet) := by
          have hsec : ContinuousOn
              (fun b => (⟨b, (trivializationAt ℂ L y₂).symmL ℂ b 1⟩ : TotalSpace ℂ L))
              ((trivializationAt ℂ L y₁).baseSet ∩ (trivializationAt ℂ L y₂).baseSet) := by
            refine ContinuousOn.congr
              (f := (fun z : Y × ℂ => TotalSpace.mk' ℂ z.1
                ((trivializationAt ℂ L y₂).symm z.1 z.2)) ∘
                (fun b : Y => (b, (1 : ℂ)))) ?_ (fun b hb => ?_)
            · exact (trivializationAt ℂ L y₂).continuousOn_symm.comp
                (ContinuousOn.prodMk continuousOn_id continuousOn_const)
                (fun b hb => ⟨hb.2, Set.mem_univ 1⟩)
            · exact congrArg (fun v => (⟨b, v⟩ : TotalSpace ℂ L))
                ((trivializationAt ℂ L y₂).symmL_apply hb.2 1)
          have hcomp := continuous_snd.comp_continuousOn
            ((trivializationAt ℂ L y₁).continuousOn_toFun.comp hsec
              (fun b hb => (trivializationAt ℂ L y₁).mem_source.mpr hb.1))
          refine ContinuousOn.congr hcomp (fun b hb => ?_)
          exact Trivialization.continuousLinearMapAt_apply_of_mem ℂ
            (trivializationAt ℂ L y₁) hb.1 _
        have hid : ContinuousOn (fun _ : Y => ContinuousLinearMap.id ℂ ℂ)
            ((trivializationAt ℂ L y₁).baseSet ∩ (trivializationAt ℂ L y₂).baseSet) :=
          continuousOn_const
        refine ContinuousOn.congr (hs.smul hid) (fun b hb => ?_)
        apply ContinuousLinearMap.ext
        intro c
        show (eDual y₁).coordChangeL ℂ (eDual y₂) b c =
          (((trivializationAt ℂ L y₁).continuousLinearMapAt ℂ b
            ((trivializationAt ℂ L y₂).symmL ℂ b 1)) • ContinuousLinearMap.id ℂ ℂ) c
        rw [Trivialization.coordChangeL_apply _ _ hb, Trivialization.mk_symm _ hb.1]
        show (c • (trivializationAt ℂ L y₁).continuousLinearMapAt ℂ b)
            ((trivializationAt ℂ L y₂).symmL ℂ b 1) =
          (((trivializationAt ℂ L y₁).continuousLinearMapAt ℂ b
            ((trivializationAt ℂ L y₂).symmL ℂ b 1)) • ContinuousLinearMap.id ℂ ℂ) c
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_comm] }
  have hDcont : Continuous (fun p : ℂˣ × TotalSpace ℂ D =>
      (⟨p.1 • p.2.1, ρD p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ D)) := by
    refine continuous_induced_rng.mpr ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, y₀, φ₀⟩
    haveI : ∀ b : Y, Nonempty (D b) := fun b => ⟨0⟩
    set e' := trivializationAt ℂ L (t₀ • y₀) with he'def
    have hsmul_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ D => p.1 • p.2.1) :=
      continuous_fst.smul (hproj_cont.comp continuous_snd)
    have hτ' : ∀ (z : Y) (c : ℂ),
        ((trivializationAt ℂ (Bundle.Trivial Y ℂ) (t₀ • y₀)).continuousLinearMapAt ℂ z) c =
          c := by
      intro z c
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ (Set.mem_univ z)]
      rfl
    have hcoord : ∀ p : ℂˣ × TotalSpace ℂ D,
        (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀))
            (⟨p.1 • p.2.1, ρD p.1 p.2.1 p.2.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D) =
          (p.1 • p.2.1, ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ
            (ρD p.1 p.2.1 p.2.2 (e'.symmL ℂ (p.1 • p.2.1) 1))) := by
      intro p
      rw [hom_trivializationAt_apply]
      refine Prod.ext rfl (ContinuousLinearMap.ext fun x => ?_)
      show ((trivializationAt ℂ (Bundle.Trivial Y ℂ) (t₀ • y₀)).continuousLinearMapAt ℂ
          (p.1 • p.2.1))
          (ρD p.1 p.2.1 p.2.2 (e'.symmL ℂ (p.1 • p.2.1) x)) =
        (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ
          (ρD p.1 p.2.1 p.2.2 (e'.symmL ℂ (p.1 • p.2.1) 1))) x
      rw [hτ', ContinuousLinearMap.toSpanSingletonLIE_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      have hx : e'.symmL ℂ (p.1 • p.2.1) x = x • e'.symmL ℂ (p.1 • p.2.1) 1 := by
        rw [← map_smul]
        simp
      rw [hx, map_smul]
    have hframe : ContinuousAt
        (fun p : ℂˣ × TotalSpace ℂ D =>
          (⟨p.1 • p.2.1, e'.symmL ℂ (p.1 • p.2.1) 1⟩ : TotalSpace ℂ L)) (t₀, ⟨y₀, φ₀⟩) := by
      have hsymmAt : ContinuousAt
          (fun z : Y × ℂ => TotalSpace.mk' ℂ z.1 (e'.symm z.1 z.2)) (t₀ • y₀, 1) :=
        e'.continuousOn_symm.continuousAt
          ((e'.open_baseSet.prod isOpen_univ).mem_nhds
            ⟨mem_baseSet_trivializationAt ℂ L _, Set.mem_univ 1⟩)
      have hmap : ContinuousAt
          (fun p : ℂˣ × TotalSpace ℂ D => (p.1 • p.2.1, (1 : ℂ))) (t₀, ⟨y₀, φ₀⟩) :=
        hsmul_cont.continuousAt.prodMk continuousAt_const
      refine ContinuousAt.congr
        (ContinuousAt.comp (f := fun p : ℂˣ × TotalSpace ℂ D => (p.1 • p.2.1, (1 : ℂ)))
          hsymmAt hmap) ?_
      refine (hsmul_cont.continuousAt.eventually_mem
        (e'.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ L _))).mono
        fun p hp => ?_
      exact congrArg (fun v => (⟨p.1 • p.2.1, v⟩ : TotalSpace ℂ L))
        (e'.symmL_apply hp 1).symm
    have hv : ContinuousAt
        (fun p : ℂˣ × TotalSpace ℂ D =>
          (⟨p.2.1, invF p.1 p.2.1 (e'.symmL ℂ (p.1 • p.2.1) 1)⟩ : TotalSpace ℂ L))
        (t₀, ⟨y₀, φ₀⟩) := by
      have hinvℂ : Continuous (fun p : ℂˣ × TotalSpace ℂ D => p.1⁻¹) := by
        rw [Units.continuous_iff]
        constructor
        · exact Units.continuous_coe_inv.comp continuous_fst
        · simp only [inv_inv]
          exact Units.continuous_val.comp continuous_fst
      have hmap2 : ContinuousAt
          (fun p : ℂˣ × TotalSpace ℂ D =>
            (p.1⁻¹, (⟨p.1 • p.2.1, e'.symmL ℂ (p.1 • p.2.1) 1⟩ : TotalSpace ℂ L)))
          (t₀, ⟨y₀, φ₀⟩) :=
        hinvℂ.continuousAt.prodMk hframe
      have hG : ContinuousAt
          (fun p : ℂˣ × TotalSpace ℂ D =>
            (⟨p.1⁻¹ • (p.1 • p.2.1),
              ρ p.1⁻¹ (p.1 • p.2.1) (e'.symmL ℂ (p.1 • p.2.1) 1)⟩ : TotalSpace ℂ L))
          (t₀, ⟨y₀, φ₀⟩) :=
        hcont.continuousAt.comp hmap2
      refine ContinuousAt.congr hG (Filter.Eventually.of_forall fun p => ?_)
      exact TotalSpace.ext_iff.2 ⟨inv_smul_smul p.1 p.2.1,
        (hinv_heq p.1 p.2.1 _).symm⟩
    have hval : ContinuousAt
        (fun p : ℂˣ × TotalSpace ℂ D =>
          ρD p.1 p.2.1 p.2.2 (e'.symmL ℂ (p.1 • p.2.1) 1)) (t₀, ⟨y₀, φ₀⟩) := by
      have hϕ : ContinuousAt
          (fun p : ℂˣ × TotalSpace ℂ D =>
            (⟨p.2.1, p.2.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D)) (t₀, ⟨y₀, φ₀⟩) :=
        (continuous_induced_dom.comp continuous_snd).continuousAt
      have happ := hϕ.clm_bundle_apply hv
      have hval2 : ContinuousAt
          (fun p : ℂˣ × TotalSpace ℂ D =>
            p.2.2 (invF p.1 p.2.1 (e'.symmL ℂ (p.1 • p.2.1) 1))) (t₀, ⟨y₀, φ₀⟩) :=
        (continuous_snd.comp (Bundle.Trivial.homeomorphProd Y ℂ).continuous).continuousAt.comp
          happ
      refine ContinuousAt.congr hval2 (Filter.Eventually.of_forall fun p => ?_)
      exact (hρD_apply p.1 p.2.1 p.2.2 _).symm
    have hchart : ContinuousAt
        (fun p : ℂˣ × TotalSpace ℂ D =>
          (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀))
            (⟨p.1 • p.2.1, ρD p.1 p.2.1 p.2.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D))
        (t₀, ⟨y₀, φ₀⟩) := by
      refine ContinuousAt.congr ?_ (Filter.Eventually.of_forall fun p => (hcoord p).symm)
      exact hsmul_cont.continuousAt.prodMk
        ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).toContinuousLinearEquiv.continuous.continuousAt.comp
          hval)
    have hmem : ∀ᶠ (p : ℂˣ × TotalSpace ℂ D) in 𝓝 (t₀, ⟨y₀, φ₀⟩),
        (⟨p.1 • p.2.1, ρD p.1 p.2.1 p.2.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D) ∈
          (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).source := by
      refine (hsmul_cont.continuousAt.eventually_mem
        ((trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).open_baseSet.mem_nhds ?_)).mono
        fun p hp => (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).mem_source.mpr hp
      rw [hom_trivializationAt_baseSet]
      exact ⟨mem_baseSet_trivializationAt ℂ L _, Set.mem_univ _⟩
    have hmemtarget :
        (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)) (⟨t₀ • y₀, ρD t₀ y₀ φ₀⟩ :
          TotalSpace (ℂ →L[ℂ] ℂ) D) ∈
          (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).target := by
      rw [(trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).target_eq, hom_trivializationAt_baseSet]
      exact ⟨⟨mem_baseSet_trivializationAt ℂ L _, Set.mem_univ _⟩, Set.mem_univ _⟩
    have hsymm_cont :=
      (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).continuousOn_symm.continuousAt
        ((trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).open_target.mem_nhds hmemtarget)
    refine ContinuousAt.congr
      (ContinuousAt.comp
        (f := fun p : ℂˣ × TotalSpace ℂ D =>
          (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀))
            (⟨p.1 • p.2.1, ρD p.1 p.2.1 p.2.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D))
        hsymm_cont hchart) ?_
    refine hmem.mono fun p hp => ?_
    refine ((trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).mk_symm
      ((trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).mem_source.mp hp) _).trans ?_
    exact PartialEquiv.left_inv
      (trivializationAt (ℂ →L[ℂ] ℂ) D (t₀ • y₀)).toOpenPartialHomeomorph.toPartialEquiv hp
  refine ⟨hfb, hvb, hD₁, hDₘ, hDcont, heval⟩

end HodgeAtoms
