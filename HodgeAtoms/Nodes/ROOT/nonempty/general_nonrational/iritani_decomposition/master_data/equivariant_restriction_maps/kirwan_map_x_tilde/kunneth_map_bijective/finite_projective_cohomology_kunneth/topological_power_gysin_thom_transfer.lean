module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
import TauCeti.Algebra.Module.Equiv.SpanSingleton

open CategoryTheory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- Relative coefficient change commutes with pullback by a map of pairs, applied to a class:
pulling back along `g` and then changing coefficients along `φ` is changing coefficients
along `φ` and then pulling back along `g` in the target coefficients. -/
theorem singularRelativeCoefficientChange_singularCohomologyMap_apply
    {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k')
    {P P' : TopPair.{0}} (g : P ⟶ P') (d : ℕ)
    (α : P'.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) d) :
    ((singularRelativeCoefficientChange φ P).1.2 d).hom
        (TopPair.singularCohomologyMap g d α) =
      TopPair.singularCohomologyMap (R := ModuleCat.of k' k') (k := k')
        (M := ModuleCat.of k' k') g d
        (((singularRelativeCoefficientChange φ P').1.2 d).hom α) := by
  have hnat := (singularRelativeCoefficientChange_naturality φ g).2 d
  have h := ConcreteCategory.congr_hom hnat α
  simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
  exact h

/-- The image of the integral Thom class of an oriented real vector bundle under change of
coefficients along a ring homomorphism from `ℤ` to a field is a Thom class over that field:
its restriction to every fibre pair is the pullback of the coefficient-changed local
generator, which is nonzero (it pairs to `1` with the changed local orientation) and hence
generates the one-dimensional local cohomology over a field. -/
@[blueprint "isThomClass_singularRelativeCoefficientChange_thomClass"]
theorem isThomClass_singularRelativeCoefficientChange_thomClass
    {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {n : ℕ} (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1)))
    (hd : Module.finrank ℝ F = n + 1)
    {k' : Type} [Field k'] (φ : ℤ →+* k') :
    @TauCeti.IsThomClass (ModuleCat.{0} k') _ _ _ (ModuleCat.of k' k') k' _ _
      (ModuleCat.of k' k') B _ F _ E _ _ _ _ _ _
      ((((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2
          (Module.finrank ℝ F)).hom (hd ▸ o.thomClass hd)) :
        (TauCeti.thomPair F E).singularCohomology (ModuleCat.of k' k') k'
          (ModuleCat.of k' k') (Module.finrank ℝ F)) := by
  haveI : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ hd
  -- The integral classes below live in the preadditive `ℤ`-linear structure, while
  -- coefficient change is stated in `ModuleCat.instLinear`; `e₀` and its cast identify them.
  let e₀ : Linear.preadditiveIntLinear = ModuleCat.instLinear := Subsingleton.elim _ _
  let uU' : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F) :=
    TopPair.singularCohomologyLinearCongr e₀ _ _ _ _ (hd ▸ o.thomClass hd)
  have hcastU : TopPair.singularCohomologyLinearCongr e₀ (TauCeti.thomPair F E) _ _ _
      (hd ▸ o.thomClass hd) = hd ▸ o.thomClass hd := by
    have gen : ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)) (e : L = ModuleCat.instLinear)
        (a : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F))
        (b : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F))
        (h : HEq a b),
        TopPair.singularCohomologyLinearCongr e _ _ _ _ a = b := by
      intro L e a b h
      subst e
      obtain rfl := eq_of_heq h
      simp only [TopPair.singularCohomologyLinearCongr_refl, LinearEquiv.refl_apply]
    exact gen _ _ _ _ HEq.rfl
  have huCeq : ((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2
        (Module.finrank ℝ F)).hom uU' =
      ((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2
        (Module.finrank ℝ F)).hom (hd ▸ o.thomClass hd) :=
    congrArg _ hcastU
  rw [← huCeq]
  let uC : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of k' k') k'
      (ModuleCat.of k' k') (Module.finrank ℝ F) :=
    ((singularRelativeCoefficientChange φ (TauCeti.thomPair F E)).1.2 _).hom uU'
  refine TauCeti.isThomClass_of_forall_span_fiber (d := Module.finrank ℝ F) rfl uC (fun b => ?_)
  let Qc : TopPair.{0} :=
    TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)
  let e := FiberBundle.trivializationAt F E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  haveI : e.IsLinear ℝ := inferInstance
  let ψ : E b ≃L[ℝ] F := e.continuousLinearEquivAt ℝ b hb
  let ωb : Orientation ℝ F (Fin (n + 1)) := (e.mapOrientation (Fin (n + 1)) hb) (o b)
  let γU : Qc.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F) :=
    hd ▸ ωb.localCohomologyClass hd
  let zU : ↥(Qc.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
      (Module.finrank ℝ F)) :=
    hd ▸ (ωb.localOrientation hd).val
  let γU' : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Qc
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F) :=
    TopPair.singularCohomologyLinearCongr e₀ _ _ _ _ γU
  let γC : Qc.singularCohomology (ModuleCat.of k' k') k' (ModuleCat.of k' k')
      (Module.finrank ℝ F) :=
    ((singularRelativeCoefficientChange φ Qc).1.2 _).hom γU'
  have htransport : ∀ {d : ℕ} (h : Module.finrank ℝ F = d)
      (α : Qc.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) d)
      (z : ↥(Qc.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) d)),
      (Qc.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (Module.finrank ℝ F) (h ▸ α)).hom (h ▸ z) =
        (Qc.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ d α).hom z := by
    intro d h α z
    subst h
    rfl
  have hpairU : (Qc.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (Module.finrank ℝ F) γU).hom zU = 1 :=
    (htransport hd (ωb.localCohomologyClass hd) (ωb.localOrientation hd).val).trans
      (Orientation.kronecker_localCohomologyClass ωb hd)
  have hpairC := singularKronecker_singularRelativeCoefficientChange φ Qc
    (Module.finrank ℝ F) γU' zU
  have hγCne : γC ≠ 0 := by
    intro h0
    have hγ : γC = ((singularRelativeCoefficientChange φ Qc).1.2 _).hom γU' := rfl
    rw [← hγ, h0] at hpairC
    simp only [map_zero, LinearMap.zero_apply] at hpairC
    -- The Kronecker pairing in `hpairC` is taken in the `ModuleCat.instLinear` structure
    -- (specialised from generic coefficients), while `hpairU` is in the preadditive
    -- structure; the linear-congr cast identifies the two pairings by the subst trick.
    have kron_congr : ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)) (e : L = ModuleCat.instLinear)
        (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Qc
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F)),
        ((@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) Qc ℤ
          Int.instCommRing.toRing ModuleCat.instLinear (Module.finrank ℝ F))
          (TopPair.singularCohomologyLinearCongr e _ _ _ _ α)).hom zU =
        ((@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) Qc ℤ
          Int.instCommRing.toRing L (Module.finrank ℝ F)) α).hom zU := by
      intro L e α
      subst e
      simp only [TopPair.singularCohomologyLinearCongr_refl, LinearEquiv.refl_apply]
    have hpairU1 : ((@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) Qc ℤ
          Int.instCommRing.toRing Linear.preadditiveIntLinear
          (Module.finrank ℝ F)) γU).hom zU = 1 := hpairU
    have hval : φ (((@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) Qc ℤ
          Int.instCommRing.toRing ModuleCat.instLinear (Module.finrank ℝ F)) γU').hom
        zU).down = 1 := by
      show φ (((@TopPair.singularKronecker (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) Qc ℤ
          Int.instCommRing.toRing ModuleCat.instLinear (Module.finrank ℝ F))
          (TopPair.singularCohomologyLinearCongr e₀ _ _ _ _ γU)).hom zU).down = 1
      rw [kron_congr _ e₀ γU, hpairU1]
      exact map_one φ
    exact zero_ne_one (hpairC.trans hval)
  have hγspan : Submodule.span k' {γC} = ⊤ := by
    let eC := TauCeti.singularCohomologyComplSingletonFinrankEquivSelf
      (ModuleCat.of k' k') (OpenPartialHomeomorph.refl F) (Set.mem_univ (0 : F))
    rw [LinearEquiv.span_singleton_eq_top_iff_isUnit eC, isUnit_iff_ne_zero]
    intro h0
    refine hγCne (eC.injective ?_)
    rw [h0]
    simp only [map_zero]
  have cast_map : ∀ {d : ℕ} (h : Module.finrank ℝ F = d) {P P' : TopPair.{0}}
      (g : P ⟶ P')
      (α : P'.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) d),
      (h ▸ (TopPair.singularCohomologyMap g d α) :
        P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F)) =
        TopPair.singularCohomologyMap g (Module.finrank ℝ F) (h ▸ α) := by
    intro d h P P' g α
    subst h
    rfl
  have e2pre : TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap F E b) (Module.finrank ℝ F) (hd ▸ o.thomClass hd) =
    TopPair.singularCohomologyMap ψ.complZeroPairIso.hom
      (Module.finrank ℝ F) γU := by
    have h := o.singularCohomologyMap_fiberThomPairMap_thomClass hd e hb
    show TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b)
        (Module.finrank ℝ F) (hd ▸ o.thomClass hd) =
      TopPair.singularCohomologyMap ψ.complZeroPairIso.hom
        (Module.finrank ℝ F) (hd ▸ ωb.localCohomologyClass hd)
    rw [← cast_map hd (TauCeti.fiberThomPairMap F E b) (o.thomClass hd), h,
      cast_map hd ψ.complZeroPairIso.hom (ωb.localCohomologyClass hd)]
  refine ⟨γC, hγspan, ?_⟩
  have e1 := singularRelativeCoefficientChange_singularCohomologyMap_apply φ
    (TauCeti.fiberThomPairMap F E b) (Module.finrank ℝ F) uU'
  have e3 := singularRelativeCoefficientChange_singularCohomologyMap_apply φ
    ψ.complZeroPairIso.hom (Module.finrank ℝ F) γU'
  -- The fibre equation in the `ModuleCat.instLinear` structure, by naturality of the
  -- linear-congr cast along the two pair maps and `e2pre` in the preadditive structure.
  have e2pre' : ((@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) _ (TauCeti.thomPair F E)
        (TauCeti.fiberThomPairMap F E b) (Module.finrank ℝ F)) uU') =
      ((@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) _ Qc
        ψ.complZeroPairIso.hom (Module.finrank ℝ F)) γU') := by
    show ((@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) _ (TauCeti.thomPair F E)
        (TauCeti.fiberThomPairMap F E b) (Module.finrank ℝ F))
        (TopPair.singularCohomologyLinearCongr e₀ _ _ _ _ (hd ▸ o.thomClass hd))) =
      ((@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) _ Qc
        ψ.complZeroPairIso.hom (Module.finrank ℝ F))
        (TopPair.singularCohomologyLinearCongr e₀ _ _ _ _ γU))
    have n1 := (TopPair.singularCohomologyLinearCongr_naturality e₀
      (TauCeti.fiberThomPairMap F E b) _ _ _ (hd ▸ o.thomClass hd)).symm
    have n2 := TopPair.singularCohomologyLinearCongr_naturality e₀
      ψ.complZeroPairIso.hom _ _ _ γU
    exact n1.trans ((congrArg _ e2pre).trans n2)
  show TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b)
      (Module.finrank ℝ F) uC = _
  rw [← e1, e2pre', e3]

end HodgeAtoms
