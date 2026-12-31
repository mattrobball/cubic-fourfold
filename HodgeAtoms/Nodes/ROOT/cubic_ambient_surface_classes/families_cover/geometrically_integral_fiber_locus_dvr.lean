module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Contraction.ClassifyingIsIso
import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
import StacksFrontier.RingTheory.Fitting.Rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Integrality transfers along an isomorphism of schemes: the target is an open
subscheme of an integral scheme, and it is nonempty. -/
theorem isIntegral_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [IsIntegral X] : IsIntegral Y := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  haveI : Nonempty Y := ⟨e.hom x₀⟩
  exact isIntegral_of_isOpenImmersion e.inv

/-- A point of a proper scheme over a discrete valuation ring lying over the generic point of
the base specializes to a point lying over the closed point. -/
theorem exists_specializes_closedPoint_of_generic
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] (x : X)
    (hfx : f x = (⟨⊥, inferInstance⟩ : Spec (.of R))) :
    ∃ y : X, f y = IsLocalRing.closedPoint (CommRingCat.of R) ∧ x ⤳ y := by
  have hclosed : IsClosed (f '' closure ({x} : Set X)) := f.isClosedMap _ isClosed_closure
  have hgeneric : (⟨⊥, inferInstance⟩ : Spec (.of R)) ∈ f '' closure ({x} : Set X) := by
    rw [← hfx]
    exact ⟨x, subset_closure (by simp), rfl⟩
  have hspec : (⟨⊥, inferInstance⟩ : Spec (.of R)) ⤳
      IsLocalRing.closedPoint (CommRingCat.of R) :=
    (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨y, hyC, hyf⟩ := hspec.mem_closed hclosed hgeneric
  exact ⟨y, hyf, specializes_iff_mem_closure.mpr hyC⟩

/-- The spectrum of a discrete valuation ring has exactly two points: the generic point `⊥` and
the closed point. -/
theorem base_point_bot_or_top
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (y : Spec (.of R)) :
    y = (⟨⊥, inferInstance⟩ : Spec (.of R)) ∨
      y = IsLocalRing.closedPoint (CommRingCat.of R) := by
  rcases IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (y : PrimeSpectrum R) with h | h
  · exact Or.inl (congrArg (fun z : PrimeSpectrum R => (z : Spec (.of R))) h)
  · right
    have htop : (⊤ : PrimeSpectrum R) = IsLocalRing.closedPoint (CommRingCat.of R) := rfl
    exact congrArg (fun z : PrimeSpectrum R => (z : Spec (.of R))) (h.trans htop)

/-- On an affine chart, being a domain for the local ring at a point can be read on the stalk. -/
theorem isDomain_localization_iff_isDomain_stalk {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    IsDomain (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) ↔
      IsDomain (X.presheaf.stalk x) := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hU.isLocalization_stalk ⟨x, hx⟩
  let e : X.presheaf.stalk x ≃ₐ[Γ(X, U)] Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ _
  constructor
  · intro h
    exact Function.Injective.isDomain e e.injective
  · intro h
    exact Function.Injective.isDomain e.symm e.symm.injective

/-- Being a domain for localizations propagates along specialization of primes. -/
theorem isDomain_localized_of_specializes
    {A : Type*} [CommRing A] {x y : PrimeSpectrum A} (h : x ⤳ y)
    [IsDomain (Localization.AtPrime y.asIdeal)] :
    IsDomain (Localization.AtPrime x.asIdeal) := by
  let S := Localization.AtPrime y.asIdeal
  let : Algebra A S := inferInstance
  let : IsLocalization.AtPrime S y.asIdeal := Localization.isLocalization
  have hle : x.asIdeal ≤ y.asIdeal := (PrimeSpectrum.le_iff_specializes x y).mpr h
  let P : Ideal S := x.asIdeal.map (algebraMap A S)
  have : P.IsPrime := by
    dsimp [P]
    exact Ideal.isPrime_map_of_isLocalizationAtPrime
      (q := y.asIdeal) (p := x.asIdeal) (S := S) hle
  let T := Localization.AtPrime P
  let : Algebra S T := inferInstance
  let : IsLocalization.AtPrime T P := Localization.isLocalization
  let : Algebra A T := inferInstance
  let : IsScalarTower A S T := inferInstance
  have hunder : P.comap (algebraMap A S) = x.asIdeal := by
    dsimp [P]
    simpa [Ideal.under_def] using
      (Ideal.under_map_of_isLocalizationAtPrime
        (q := y.asIdeal) (p := x.asIdeal) (S := S) hle)
  have : IsLocalization.AtPrime T x.asIdeal := by
    simpa [hunder] using IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      y.asIdeal.primeCompl T P
  haveI : IsDomain T := inferInstance
  let e : T ≃ₐ[A] Localization.AtPrime x.asIdeal :=
    IsLocalization.algEquiv x.asIdeal.primeCompl T (Localization.AtPrime x.asIdeal)
  exact Function.Injective.isDomain e.symm e.symm.injective

/-- Being a domain for stalks propagates along specialization of points of a scheme. -/
theorem isDomain_stalk_of_specializes
    {X : Scheme.{u}} {x y : X} (hxy : x ⤳ y)
    [IsDomain (X.presheaf.stalk y)] :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hyU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) (by simp)
  have hxU : x ∈ U := hxy.mem_open U.is_open' hyU
  let px := hU.primeIdealOf ⟨x, hxU⟩
  let py := hU.primeIdealOf ⟨y, hyU⟩
  have hmapped : hU.fromSpec px ⤳ hU.fromSpec py := by
    simpa [px, py, hU.fromSpec_primeIdealOf] using hxy
  have hxy' : px ⤳ py :=
    (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff).mp hmapped
  have : IsDomain (Localization.AtPrime py.asIdeal) :=
    (isDomain_localization_iff_isDomain_stalk hU hyU).mpr ‹_›
  have : IsDomain (Localization.AtPrime px.asIdeal) :=
    isDomain_localized_of_specializes hxy'
  exact (isDomain_localization_iff_isDomain_stalk hU hxU).mp ‹_›

/-- The image of a point of an affine chart in the base is the pullback of its prime of the
chart. -/
theorem image_eq_comap_primeIdealOf
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    f x = PrimeSpectrum.comap (Spec.preimage (hU.fromSpec ≫ f)).hom (hU.primeIdealOf ⟨x, hx⟩) := by
  have he : hU.fromSpec ≫ f =
      Spec.map (CommRingCat.ofHom (Spec.preimage (hU.fromSpec ≫ f)).hom) := by
    simp
  have hpx : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) = x := by
    simpa using hU.fromSpec_primeIdealOf ⟨x, hx⟩
  calc f x = (hU.fromSpec ≫ f) (hU.primeIdealOf ⟨x, hx⟩) := congrArg f hpx.symm
    _ = _ := congrArg (fun g => g (hU.primeIdealOf ⟨x, hx⟩)) he

/-- At a point of the special fibre, the image of a uniformizer lies in the prime of the chart
corresponding to that point. -/
theorem uniformizer_mem_chartPoint
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (x : X) (U : X.Opens)
    (hU : IsAffineOpen U) (hx : x ∈ U)
    (ϖ : R) (hϖ : Irreducible ϖ)
    (hfx : f x = IsLocalRing.closedPoint (CommRingCat.of R)) :
    ((Spec.preimage (hU.fromSpec ≫ f)).hom ϖ) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have hπ : ϖ ∈ (f x).asIdeal := by
    rw [hfx]
    change ϖ ∈ IsLocalRing.maximalIdeal R
    rw [hϖ.maximalIdeal_eq]
    exact Ideal.subset_span (by simp)
  rw [image_eq_comap_primeIdealOf f hU hx] at hπ
  exact hπ

/-- At a point of the special fibre of an affine chart, the quotient of the local ring by the
uniformizer is the local ring of the special fibre, hence a domain when the special fibre is
integral. -/
theorem isDomain_quotient_localization_of_isIntegral_fiber
    {R A : Type u} [CommRing R] [CommRing A] [IsDomain R]
    [IsDiscreteValuationRing R] (φ : R →+* A)
    (y : PrimeSpectrum R) (q : PrimeSpectrum A)
    (hq : PrimeSpectrum.comap φ q = y)
    (hy : y = IsLocalRing.closedPoint (CommRingCat.of R))
    (ϖ : R) (hϖ : Irreducible ϖ)
    [IsIntegral ((Spec.map (CommRingCat.ofHom φ)).fiber y)] :
    IsDomain (Localization.AtPrime q.asIdeal ⧸
      Ideal.span ({algebraMap A (Localization.AtPrime q.asIdeal) (φ ϖ)} : Set _)) := by
  let : Algebra R A := RingHom.toAlgebra φ
  have hq' : PrimeSpectrum.comap (algebraMap R A) q = y := hq
  let α := PrimeSpectrum.preimageEquivFiber R A y
  let qbar : PrimeSpectrum (y.asIdeal.Fiber A) := α ⟨q, hq'⟩
  have hunder : Ideal.comap Algebra.TensorProduct.includeRight.toRingHom qbar.asIdeal =
      q.asIdeal := by
    change (α.invFun qbar).val.asIdeal = q.asIdeal
    simpa [qbar, α, PrimeSpectrum.preimageEquivFiber] using
      congrArg (fun z : {r // PrimeSpectrum.comap (algebraMap R A) r = y} => z.val.asIdeal)
        (α.left_inv ⟨q, hq'⟩)
  let eArrow := Spec.fiberToSpecResidueFieldIso R A y
  haveI : IsIntegral (Arrow.mk ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiberToSpecResidueField y)).left :=
    inferInstanceAs (IsIntegral ((Spec.map (CommRingCat.ofHom φ)).fiber y))
  haveI : IsIntegral (Spec (.of (y.asIdeal.Fiber A))) :=
    isIntegral_of_iso (asIso eArrow.inv.left).symm
  haveI : IsDomain ((Spec (.of (y.asIdeal.Fiber A))).presheaf.stalk qbar) :=
    AlgebraicGeometry.instIsDomainCarrierStalkCommRingCatPresheafOfIsIntegral
      (Spec (.of (y.asIdeal.Fiber A))) (x := qbar)
  let eStalk := Spec.stalkIso (.of (y.asIdeal.Fiber A)) qbar
  have hStalkInj : Function.Injective eStalk.inv.hom := fun a b hab => by
    simpa using congrArg (fun z => eStalk.hom.hom z) hab
  have hdomFiberLoc : IsDomain (Localization.AtPrime qbar.asIdeal) :=
    Function.Injective.isDomain eStalk.inv.hom hStalkInj
  let eFiber := Ideal.Fiber.algEquivAux₂ y.asIdeal qbar.asIdeal
  let r : Ideal A := Ideal.comap Algebra.TensorProduct.includeRight qbar.asIdeal
  let Jbar : Ideal (Localization.AtPrime r) :=
    Ideal.map (algebraMap A (Localization.AtPrime r)) (Ideal.map (algebraMap R A) y.asIdeal)
  have hJbar : Jbar = Ideal.span
      ({algebraMap A (Localization.AtPrime r) (φ ϖ)} : Set _) := by
    have hyIdeal : y.asIdeal = IsLocalRing.maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal hy
    have hmax : y.asIdeal = Ideal.span ({ϖ} : Set R) := by
      rw [hyIdeal, hϖ.maximalIdeal_eq]
    dsimp [Jbar, r]
    calc
      Ideal.map (algebraMap A (Localization.AtPrime
          (Ideal.comap Algebra.TensorProduct.includeRight qbar.asIdeal)))
          (Ideal.map (algebraMap R A) y.asIdeal) =
        Ideal.map (algebraMap A (Localization.AtPrime
          (Ideal.comap Algebra.TensorProduct.includeRight qbar.asIdeal)))
          (Ideal.map (algebraMap R A) (Ideal.span ({ϖ} : Set R))) :=
            congrArg (fun I : Ideal R => Ideal.map (algebraMap A
              (Localization.AtPrime
                (Ideal.comap Algebra.TensorProduct.includeRight qbar.asIdeal)))
              (Ideal.map (algebraMap R A) I)) hmax
      _ = Ideal.span ({algebraMap A (Localization.AtPrime
          (Ideal.comap Algebra.TensorProduct.includeRight qbar.asIdeal)) (φ ϖ)} : Set _) := by
            rw [Ideal.map_span, Ideal.map_span]
            simp only [Set.image_singleton]
            congr 1
  haveI : IsDomain (Localization.AtPrime qbar.asIdeal) := hdomFiberLoc
  have hdomJbar : IsDomain (Localization.AtPrime r ⧸ Jbar) :=
    Function.Injective.isDomain eFiber.symm.toRingHom eFiber.symm.injective
  have hEq : r = q.asIdeal.comap (RingEquiv.refl A).toRingHom := hunder
  let eLoc := Localization.localRingEquiv r q.asIdeal (RingEquiv.refl A) hEq
  let Iq : Ideal (Localization.AtPrime q.asIdeal) :=
    Ideal.span ({algebraMap A (Localization.AtPrime q.asIdeal) (φ ϖ)} : Set _)
  have hmapI : Ideal.map (eLoc.toRingHom)
      (Ideal.span ({algebraMap A (Localization.AtPrime r) (φ ϖ)} : Set _)) = Iq := by
    dsimp [Iq]
    have hmap : eLoc (algebraMap A (Localization.AtPrime r) (φ ϖ)) =
        algebraMap A (Localization.AtPrime q.asIdeal) (φ ϖ) := by
      simp [eLoc, Localization.localRingEquiv]
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z : Localization.AtPrime q.asIdeal => Ideal.span ({z} : Set _)) hmap
  let eQuot := Ideal.quotientEquiv
    (Ideal.span ({algebraMap A (Localization.AtPrime r) (φ ϖ)} : Set _))
    Iq eLoc hmapI.symm
  letI : IsDomain (Localization.AtPrime r ⧸
      Ideal.span ({algebraMap A (Localization.AtPrime r) (φ ϖ)} : Set _)) := by
    rwa [← hJbar]
  exact Function.Injective.isDomain eQuot.symm.toRingHom eQuot.symm.injective

/-- Integrality of a fibre is inherited by the fibre of a restriction to an open subscheme:
for an open immersion `e : Y ⟶ X` and a factorization `e ≫ f = g`, the fibre of `g` over `y`
is an open subscheme of the fibre of `f` over `y`. -/
theorem isIntegral_fiber_of_isOpenImmersion_comp
    {X Y B : Scheme.{u}} (e : Y ⟶ X) [IsOpenImmersion e]
    (f : X ⟶ B) (g : Y ⟶ B) (he : e ≫ f = g) (y : B)
    [IsIntegral (f.fiber y)] [Nonempty (g.fiber y)] : IsIntegral (g.fiber y) := by
  let i : g.fiber y ≅ pullback e (f.fiberι y) :=
    (pullback.congrHom he rfl).symm ≪≫
      (pullbackRightPullbackFstIso f (B.fromSpecResidueField y) e).symm
  let j : g.fiber y ⟶ f.fiber y := i.hom ≫ pullback.snd e (f.fiberι y)
  have : IsOpenImmersion (pullback.snd e (f.fiberι y)) :=
    MorphismProperty.pullback_snd e (f.fiberι y) inferInstance
  have : IsOpenImmersion i.hom := inferInstance
  have : IsOpenImmersion j := inferInstance
  exact isIntegral_of_isOpenImmersion j

/-- The stalk at a point of the special fibre is a domain, for a flat proper family over a
discrete valuation ring with integral special fibre. Flatness makes the uniformizer a regular
element of the local ring, and the quotient by it is the local ring of the special fibre. -/
theorem isDomain_stalk_of_closedPoint
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
    [IsIntegral (f.fiber (IsLocalRing.closedPoint (CommRingCat.of R)))] (x : X)
    (hfx : f x = IsLocalRing.closedPoint (CommRingCat.of R)) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  let A := Γ(X, U)
  let q := hU.primeIdealOf ⟨x, hxU⟩
  let φ : R →+* A := (Spec.preimage (hU.fromSpec ≫ f)).hom
  have he : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom φ) := by
    simp [φ]
  have heval : f x = PrimeSpectrum.comap φ q := image_eq_comap_primeIdealOf f hU hxU
  let y : PrimeSpectrum R := f x
  have hq : PrimeSpectrum.comap φ q = y :=
    PrimeSpectrum.ext (congrArg (fun z : Spec (.of R) => z.asIdeal) heval).symm
  have hy : y = IsLocalRing.closedPoint (CommRingCat.of R) :=
    congrArg (fun z : Spec (.of R) => (z : PrimeSpectrum R)) hfx
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsIntegral (f.fiber y) := by
    rw [hy]
    infer_instance
  have hwitness : Nonempty ((Spec.map (CommRingCat.ofHom φ)).fiber y) := by
    have hmem : q ∈ Set.range ((Spec.map (CommRingCat.ofHom φ)).fiberι y) := by
      rw [Scheme.Hom.range_fiberι]
      exact hq
    obtain ⟨w, _⟩ := hmem
    exact ⟨w⟩
  haveI : Nonempty ((Spec.map (CommRingCat.ofHom φ)).fiber y) := hwitness
  have : IsIntegral ((Spec.map (CommRingCat.ofHom φ)).fiber y) :=
    isIntegral_fiber_of_isOpenImmersion_comp hU.fromSpec f _ he y
  letI : Algebra R A := RingHom.toAlgebra φ
  have hflatSpec : Flat (Spec.map (CommRingCat.ofHom φ)) := by
    rw [← he]
    infer_instance
  haveI : Module.Flat R A :=
    RingHom.flat_algebraMap_iff.mp
      ((Flat.SpecMap_iff (f := CommRingCat.ofHom φ)).mp hflatSpec)
  haveI : Module.Flat R (Localization.AtPrime q.asIdeal) := inferInstance
  have hregϖ : IsRegular ϖ := by
    refine ⟨fun b c hbc => ?_, fun b c hbc => ?_⟩
    · have hbc' : ϖ * b = ϖ * c := hbc
      have h0 : ϖ * (b - c) = 0 := by rw [mul_sub, hbc', sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hϖ.ne_zero
      · exact sub_eq_zero.mp h
    · have hbc' : b * ϖ = c * ϖ := hbc
      have h0 : (b - c) * ϖ = 0 := by rw [sub_mul, hbc', sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hϖ.ne_zero
  have hregLoc : IsRegular (algebraMap R (Localization.AtPrime q.asIdeal) ϖ) :=
    Stacks.Fitting.isRegular_algebraMap_of_flat hregϖ
  have heq2 : algebraMap R (Localization.AtPrime q.asIdeal) ϖ =
      algebraMap A (Localization.AtPrime q.asIdeal) (φ ϖ) := by
    rw [IsScalarTower.algebraMap_eq R A (Localization.AtPrime q.asIdeal)]
    rfl
  have hreg : IsRegular (algebraMap A (Localization.AtPrime q.asIdeal) (φ ϖ)) :=
    heq2 ▸ hregLoc
  have hdomQuot := isDomain_quotient_localization_of_isIntegral_fiber φ y q hq hy ϖ hϖ
  have hπmax : algebraMap A (Localization.AtPrime q.asIdeal) (φ ϖ) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime q.asIdeal))
      (uniformizer_mem_chartPoint f x U hU hxU ϖ hϖ hfx)
  have : IsDomain (Localization.AtPrime q.asIdeal) :=
    Stacks.IsLocalRing.isDomain_of_isDomain_quotient_span_singleton hreg hπmax hdomQuot
  exact (isDomain_localization_iff_isDomain_stalk hU hxU).mp ‹_›

/-- **A flat proper scheme over a discrete valuation ring with integral special fibre is
integral.** Every local ring is a domain: at a point of the special fibre by
`isDomain_stalk_of_closedPoint`, and at any other point by specialization. Hence exactly one
irreducible component passes through each point of the special fibre; every component meets
the special fibre by properness, and the special fibre is irreducible, so there is one
component. -/
theorem isIntegral_of_isProper_over_dvr_of_isIntegral_specialFiber
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
    [IsIntegral (f.fiber (IsLocalRing.closedPoint (CommRingCat.of R)))] :
    IsIntegral X := by
  have hstalks : ∀ x : X, IsDomain (X.presheaf.stalk x) := by
    intro x
    rcases base_point_bot_or_top (f x) with hgeneric | hclosed
    · obtain ⟨y, hyf, hxy⟩ := exists_specializes_closedPoint_of_generic f x hgeneric
      haveI : IsDomain (X.presheaf.stalk y) := isDomain_stalk_of_closedPoint f y hyf
      exact isDomain_stalk_of_specializes hxy
    · exact isDomain_stalk_of_closedPoint f x hclosed
  haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := hstalks
  haveI : IsReduced X := isReduced_of_isReduced_stalk X
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := ⟨⟩
  have hfin : (irreducibleComponents X).Finite := finite_irreducibleComponents_of_isNoetherian
  have hTne : ∀ Z ∈ irreducibleComponents X,
      ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z).Nonempty := by
    intro Z hZ
    have hZclosed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hZimg : IsClosed (f '' Z) := f.isClosedMap Z hZclosed
    have hex : ∃ x ∈ Z, f x = IsLocalRing.closedPoint (CommRingCat.of R) := by
      have hx₁ : (genericPoints.ofComponent ⟨Z, hZ⟩ : X) ∈ Z :=
        (genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩).mem
      obtain ⟨x₁, hx₁⟩ : ∃ x : X, x ∈ Z := ⟨(genericPoints.ofComponent ⟨Z, hZ⟩ : X), hx₁⟩
      obtain ⟨pt, hpt⟩ : (f '' Z).Nonempty := ⟨f x₁, ⟨x₁, hx₁, rfl⟩⟩
      rcases base_point_bot_or_top pt with hpt' | hpt'
      · have hspec : pt ⤳ IsLocalRing.closedPoint (CommRingCat.of R) := by
          rw [hpt']
          change (⊥ : PrimeSpectrum R) ⤳ _
          exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
        obtain ⟨x, hxZ, hfx⟩ := hspec.mem_closed hZimg hpt
        exact ⟨x, hxZ, hfx⟩
      · obtain ⟨x, hxZ, hfx⟩ := hpt
        exact ⟨x, hxZ, by rw [hfx, hpt']⟩
    obtain ⟨x₀, hx₀Z, hx₀f⟩ := hex
    have hmem : x₀ ∈ Set.range (f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) := by
      rw [Scheme.Hom.range_fiberι f (IsLocalRing.closedPoint (CommRingCat.of R))]
      exact hx₀f
    obtain ⟨w, hw⟩ := hmem
    refine ⟨w, ?_⟩
    show f.fiberι _ w ∈ Z
    rw [hw]
    exact hx₀Z
  have hcov : ∀ w : f.fiber (IsLocalRing.closedPoint (CommRingCat.of R)),
      ∃ Z ∈ hfin.toFinset,
        w ∈ (f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z := by
    intro w
    obtain ⟨u, hu, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure {f.fiberι _ w}) isIrreducible_singleton.closure
    exact ⟨u, hfin.mem_toFinset.mpr hu, hsub (subset_closure (Set.mem_singleton _))⟩
  have hexists : ∃ Z ∈ hfin.toFinset,
      (f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z = Set.univ := by
    by_contra hcon
    push Not at hcon
    have hne : ∀ Z ∈ hfin.toFinset,
        ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z)ᶜ.Nonempty := by
      intro Z hZ
      by_contra hempty
      apply hcon Z hZ
      rw [← Set.compl_empty_iff]
      exact Set.not_nonempty_iff_eq_empty.mp hempty
    have hInterGen : ∀ s : Finset (Set X),
        (∀ Z ∈ s, ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z)ᶜ.Nonempty) →
        (∀ Z ∈ s, IsClosed ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z)) →
        (⋂ Z ∈ s, ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z)ᶜ).Nonempty := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro _ _
          have hempty : (⋂ Z ∈ (∅ : Finset (Set X)),
              ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z)ᶜ) = Set.univ := by
            simp
          rw [hempty]
          exact Set.univ_nonempty
      | insert a s has ih =>
          intro hneA hclosedA
          have hsplit : (⋂ Z ∈ insert a s,
                ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z)ᶜ) =
              ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' a)ᶜ ∩
                (⋂ Z ∈ s, ((f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z)ᶜ) := by
            ext w
            constructor
            · intro hw
              exact ⟨Set.mem_iInter₂.mp hw a (Finset.mem_insert_self a s),
                Set.mem_iInter₂.mpr fun Z hZ =>
                  Set.mem_iInter₂.mp hw Z (Finset.mem_insert_of_mem hZ)⟩
            · rintro ⟨hwa, hw⟩
              refine Set.mem_iInter₂.mpr ?_
              intro Z hZ
              rcases Finset.mem_insert.mp hZ with rfl | hZs
              · exact hwa
              · exact Set.mem_iInter₂.mp hw Z hZs
          rw [hsplit]
          exact nonempty_preirreducible_inter
            (hclosedA a (Finset.mem_insert_self a s)).isOpen_compl
            (isOpen_biInter_finset fun i hi =>
              (hclosedA i (Finset.mem_insert_of_mem hi)).isOpen_compl)
            (hneA a (Finset.mem_insert_self a s))
            (ih (fun Z hZ => hneA Z (Finset.mem_insert_of_mem hZ))
              (fun Z hZ => hclosedA Z (Finset.mem_insert_of_mem hZ)))
    obtain ⟨w, hw⟩ := hInterGen hfin.toFinset hne (fun Z hZ =>
      (isClosed_of_mem_irreducibleComponents Z (hfin.mem_toFinset.mp hZ)).preimage
        (f.fiberι _).continuous)
    obtain ⟨Z, hZ, hwZ⟩ := hcov w
    exact (Set.mem_iInter₂.mp hw Z hZ) hwZ
  obtain ⟨Z0, hZ0mem, hT0⟩ := hexists
  have hZ0 : Z0 ∈ irreducibleComponents X := hfin.mem_toFinset.mp hZ0mem
  have hunique : ∀ Z ∈ irreducibleComponents X, Z = Z0 := by
    intro Z hZ
    obtain ⟨w, hw⟩ := hTne Z hZ
    have hxZ : f.fiberι _ w ∈ Z := hw
    have hw0 : w ∈ (f.fiberι (IsLocalRing.closedPoint (CommRingCat.of R))) ⁻¹' Z0 := by
      rw [hT0]
      exact Set.mem_univ w
    have hxZ0 : f.fiberι _ w ∈ Z0 := hw0
    haveI : IsDomain (X.presheaf.stalk (f.fiberι _ w)) := hstalks _
    have hsub := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk
      (f.fiberι _ w) (Z₁ := ⟨Z, hZ⟩) (Z₂ := ⟨Z0, hZ0⟩) hxZ hxZ0
    exact congrArg Subtype.val hsub
  have hZ0univ : Z0 = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨u, hu, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure {x}) isIrreducible_singleton.closure
    have hx : x ∈ u := hsub (subset_closure (Set.mem_singleton x))
    rw [← hunique u hu]
    exact hx
  have hIrr : IsIrreducible (Set.univ : Set X) := by
    rw [← hZ0univ]
    exact hZ0.1
  haveI : IrreducibleSpace X := (irreducibleSpace_def X).2 hIrr
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end HodgeAtoms
