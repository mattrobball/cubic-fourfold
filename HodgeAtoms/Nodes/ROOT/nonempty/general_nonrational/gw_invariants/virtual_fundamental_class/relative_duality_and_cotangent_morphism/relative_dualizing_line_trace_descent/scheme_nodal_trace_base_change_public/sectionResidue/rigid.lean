module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.source
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceKoszulRigidity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_cartier_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.quotientSnoc
public import StacksFrontier.AlgebraicGeometry.FormsTrace.FrobeniusLocal
public import StacksFrontier.AlgebraicGeometry.Blowup.RegularCentreExceptionalSmooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
public import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.Glue.PushForward
public import StacksFrontier.AlgebraicGeometry.Chow.UniversalPrincipalDivisor.ZeroIdeal
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.frameChange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.modelEquation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.scaling.api
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
public import TauCeti.Algebra.Regular.SMul
public import TauCeti.RingTheory.Kaehler.Localization
public import TauCeti.RingTheory.Kaehler.Conormal
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
public import TauCeti.RingTheory.Ideal.Cotangent.Span
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.localized_frame_basis_on_basic_open
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeAtGenericPointsFpqcSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
public import Hironaka.Scheme.BlowUp.InvertibleSheaf

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

-- Helper: promote a linear map over a quotient ring.
noncomputable def linearMapOverQuot {R S M N : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (hsurj : Function.Surjective (algebraMap R S)) (f : M →ₗ[R] N) : M →ₗ[S] N where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro s m
    obtain ⟨r, rfl⟩ := hsurj s
    change f ((algebraMap R S) r • m) = (RingHom.id S) ((algebraMap R S) r) • f m
    rw [RingHom.id_apply, IsScalarTower.algebraMap_smul (A := S) r m, f.map_smul,
      IsScalarTower.algebraMap_smul (A := S) r (f m)]

theorem exists_localized_basis_of_quotient {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite B (KaehlerDifferential R B)]
    [Module.Projective B (KaehlerDifferential R B)]
    (a : B) (ha : a ∈ nonZeroDivisors B)
    (hEt : Algebra.FormallyEtale R (B ⧸ Ideal.span {a})) :
    ∃ g : B, g - 1 ∈ Ideal.span {a} ∧
      ∃ b' : Module.Basis PUnit (Localization.Away g)
          (KaehlerDifferential R (Localization.Away g)),
        b' () = KaehlerDifferential.D R (Localization.Away g) (algebraMap B _ a) := by
  classical
  let J : Ideal B := Ideal.span {a}
  let Bq := B ⧸ J
  have haJ : a ∈ J := Ideal.mem_span_singleton_self a
  let x : PUnit → J := fun _ => ⟨a, haJ⟩
  have hlin : LinearIndependent Bq (fun i => J.toCotangent (x i)) := by
    rw [Ideal.linearIndependent_toCotangent_iff J x]
    intro r hr i
    have hr' : r () * a ∈ J ^ 2 := by
      simpa [x, Fin.sum_univ_one, PUnit] using hr
    have hJsq : J ^ 2 = Ideal.span {a * a} := by
      dsimp [J]
      rw [pow_two, Ideal.span_singleton_mul_span_singleton]
    rw [hJsq, Ideal.mem_span_singleton] at hr'
    rcases hr' with ⟨c, hc⟩
    have hca : a * (r () - a * c) = 0 := by
      have hcomm : a * r () = a * a * c := by
        calc a * r () = r () * a := mul_comm _ _
          _ = a * a * c := hc
      rw [mul_sub, hcomm]
      ring
    have hsub : r () - a * c = 0 := ha.1 (r () - a * c) hca
    have hreq : r () = a * c := sub_eq_zero.mp hsub
    rw [show J = Ideal.span {a} from rfl, Ideal.mem_span_singleton]
    exact ⟨c, hreq⟩
  have hspan : Submodule.span Bq (Set.range fun i => J.toCotangent (x i)) = ⊤ := by
    exact Ideal.span_range_toCotangent_eq_top (I := J) (f := x) (by simp [x, J])
  let bJ : Module.Basis PUnit Bq J.Cotangent := Module.Basis.mk hlin hspan.ge
  have hbJ : ∀ i, bJ i = J.toCotangent (x i) := Module.Basis.mk_apply hlin hspan.ge
  -- kernel ideal and bijection
  let K : Ideal B := RingHom.ker (algebraMap B Bq)
  have hK : K = J := by
    dsimp [K]
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.mk_ker
  have haK : a ∈ K := by rw [hK]; exact haJ
  have hsurj : Function.Surjective (algebraMap B Bq) := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) y
    exact ⟨b, by rw [Ideal.Quotient.algebraMap_eq]⟩
  have hEt' : Algebra.FormallyEtale R Bq := hEt
  haveI := hEt'
  have hbijK := KaehlerDifferential.kerCotangentToTensor_bijective_of_formallyEtale
    (R := R) (P := B) (S := Bq) hsurj
  let fK : K.Cotangent →ₗ[B] Bq ⊗[B] KaehlerDifferential R B :=
    KaehlerDifferential.kerCotangentToTensor (R := R) (A := B) (B := Bq)
  have hbij_fK : Function.Bijective fK := hbijK
  let eEq : J.Cotangent ≃ₗ[B] K.Cotangent :=
    Ideal.Cotangent.equivOfEq J K hK.symm
  let hRaw : J.Cotangent ≃ₗ[B] Bq ⊗[B] KaehlerDifferential R B :=
    eEq.trans (LinearEquiv.ofBijective fK hbij_fK)
  -- promote hRaw to Bq-linear
  let hBq : J.Cotangent →ₗ[Bq] Bq ⊗[B] KaehlerDifferential R B :=
    linearMapOverQuot hsurj hRaw.toLinearMap
  have hbij_hBq : Function.Bijective hBq := by
    simpa [hBq, linearMapOverQuot] using hRaw.bijective
  let e1 : J.Cotangent ≃ₗ[Bq] Bq ⊗[B] KaehlerDifferential R B :=
    LinearEquiv.ofBijective hBq hbij_hBq
  -- tensor quotient equiv promoted to Bq-linear
  let eT0 : Bq ⊗[B] KaehlerDifferential R B ≃ₗ[B]
      KaehlerDifferential R B ⧸ J • (⊤ : Submodule B (KaehlerDifferential R B)) :=
    TensorProduct.quotTensorEquivQuotSMul (KaehlerDifferential R B) J
  let eTBq : Bq ⊗[B] KaehlerDifferential R B →ₗ[Bq]
      KaehlerDifferential R B ⧸ J • (⊤ : Submodule B (KaehlerDifferential R B)) :=
    linearMapOverQuot hsurj eT0.toLinearMap
  have hbij_eTBq : Function.Bijective eTBq := by
    simpa [eTBq, linearMapOverQuot] using eT0.bijective
  let eT : Bq ⊗[B] KaehlerDifferential R B ≃ₗ[Bq]
      KaehlerDifferential R B ⧸ J • (⊤ : Submodule B (KaehlerDifferential R B)) :=
    LinearEquiv.ofBijective eTBq hbij_eTBq
  let eAll : J.Cotangent ≃ₗ[Bq]
      KaehlerDifferential R B ⧸ J • (⊤ : Submodule B (KaehlerDifferential R B)) :=
    e1.trans eT
  let bq : Module.Basis PUnit Bq
      (KaehlerDifferential R B ⧸ J • (⊤ : Submodule B (KaehlerDifferential R B))) :=
    bJ.map eAll
  have hbq : ∀ i, bq i = Submodule.Quotient.mk (KaehlerDifferential.D R B (x i).1) := by
    intro i
    rw [Module.Basis.map_apply]
    have h_eq : eAll (bJ i) = Submodule.Quotient.mk (KaehlerDifferential.D R B (x i).1) := by
      rw [hbJ]
      change eT (e1 (J.toCotangent (x i))) =
        Submodule.Quotient.mk (KaehlerDifferential.D R B (x i).1)
      have h1 : e1 (J.toCotangent (x i)) =
          fK (K.toCotangent ⟨a, haK⟩) := by
        change hBq (J.toCotangent (x i)) = fK (K.toCotangent ⟨a, haK⟩)
        dsimp only [hBq, linearMapOverQuot, hRaw]
        change fK (eEq (J.toCotangent (x i))) = fK (K.toCotangent ⟨a, haK⟩)
        congr 1
      rw [h1]
      have h2 : fK (K.toCotangent ⟨a, haK⟩) = 1 ⊗ₜ[B] KaehlerDifferential.D R B a := by
        change (KaehlerDifferential.kerCotangentToTensor (R := R) (A := B) (B := Bq))
          (Ideal.toCotangent K ⟨a, haK⟩) = 1 ⊗ₜ[B] KaehlerDifferential.D R B a
        rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
      rw [h2]
      change eTBq (1 ⊗ₜ[B] KaehlerDifferential.D R B a) =
        Submodule.Quotient.mk (KaehlerDifferential.D R B (x i).1)
      change eT0 (1 ⊗ₜ[B] KaehlerDifferential.D R B a) = _
      rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
    simpa using h_eq
  obtain ⟨g, hgJ, bAway, hbAway⟩ :=
    TauCeti.KaehlerDifferential.exists_sub_one_mem_and_basis_localizationAway
      (R := R) (A := B) J (x := fun _ : PUnit => a) bq hbq
  refine ⟨g, by simpa [J] using hgJ, bAway, ?_⟩
  simpa using hbAway ()


-- Helper: construct a nodal frame from a basis matching the differential of the local equation.
theorem exists_nodal_frame_of_basis {R : Type u} [CommRing R] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (U : (f.smoothLocus).toScheme.affineOpens)
    (t : Γ((f.smoothLocus).toScheme, U.val)) :
    let V := f.smoothLocus
    let g : V.toScheme ⟶ Spec (CommRingCat.of R) := V.ι ≫ f
    let B := Γ(V.toScheme, U.val)
    letI : Algebra R B := g.hironaka_sectionsAlgebra U.val
    letI : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
    ∀ (b : Module.Basis PUnit B (KaehlerDifferential R B)),
      b () = KaehlerDifferential.D R B t →
      ∃ ℓ : (pullback (U.property.fromSpec ≫ V.ι)).obj ω[f] ≅
          tilde (R := CommRingCat.of B) (ModuleCat.of B B),
        IsNodalFrameOfDifferential f U.property.fromSpec ℓ t := by
  intro V g B b hb
  letI : Algebra R B := g.hironaka_sectionsAlgebra U.val
  letI : V.toScheme.Over (Spec (CommRingCat.of R)) := ⟨g⟩
  let j : Spec B ⟶ V.toScheme := U.property.fromSpec
  have hspec : Spec.map (CommRingCat.ofHom (@algebraMap R B _ _ (g.hironaka_sectionsAlgebra U.val))) = j ≫ g := by
    rw [AlgebraicGeometry.Scheme.Hom.fromSpec_toSpec (π := g) U.property]
    congr 1
    ext a
    change (@algebraMap R B _ _ (g.hironaka_sectionsAlgebra U.val)) a =
      (@algebraMap R B _ _ (g.sectionsAlgebra U.val)) a
    rw [Scheme.Hom.algebraMap_sectionsAlgebra, Scheme.Hom.algebraMap_sections]
  letI : j.IsOver (Spec (CommRingCat.of R)) := ⟨by
    change j ≫ g = Spec.map (CommRingCat.ofHom (@algebraMap R B _ _ (g.hironaka_sectionsAlgebra U.val)))
    exact hspec.symm⟩
  letI : IsOpenImmersion j := U.property.isOpenImmersion_fromSpec
  classical
  have happly : ∀ {X : Scheme.{u}} {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K)
      (U : X.Opens) (x : Γ(M, U)),
      (φ ≫ ψ).app U x = ψ.app U (φ.app U x) := by
    intro X M N K φ ψ U x
    rw [Scheme.Modules.Hom.comp_app]
    rfl
  obtain ⟨ePair, hePair⟩ :=
    HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials V.toScheme g rfl
  let T := (pullback V.ι).obj ω[f]
  let e0 : T ≅ relativeDifferentialSheaf g :=
    schemeNodalDualizingLine_smoothLocusIso (𝟙 (Spec (CommRingCat.of R))) f f (Category.comp_id f)
  let eRP : (pullback j).obj (V.toScheme.relativeDifferentials R) ≅
      (V.toScheme.relativeDifferentials R).restrict j :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).app (V.toScheme.relativeDifferentials R)).symm
  let eRestr := TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso R j
  let eSpec := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R B
  let ψ0 : (pullback j).obj (relativeDifferentialSheaf g) ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B)) :=
    (pullback j).mapIso ePair ≪≫ eRP ≪≫ eRestr ≪≫ eSpec
  let eΩB : ModuleCat.of B (KaehlerDifferential R B) ≅ ModuleCat.of B B :=
    (b.equiv (Module.Basis.singleton PUnit (B : Type u)) (Equiv.refl PUnit)).toModuleIso
  let ψ : (pullback j).obj (relativeDifferentialSheaf g) ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B B) :=
    ψ0 ≪≫ (AlgebraicGeometry.tilde.functor B).mapIso eΩB
  let ℓ : (pullback (j ≫ V.ι)).obj ω[f] ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B B) :=
    ((pullbackComp j V.ι).app ω[f]).symm ≪≫ (pullback j).mapIso e0 ≪≫ ψ
  refine ⟨ℓ, ?_⟩
  rw [isNodalFrameOfDifferential_iff]
  refine (isFrameOfSection_iff _ _ _).mpr ?_
  -- Set up section names
  let s : Γ(relativeDifferentialSheaf g, j ''ᵁ ⊤) := affineChartDifferential g j t
  let w : Γ(T, j ''ᵁ ⊤) := e0.inv.val.app (op (j ''ᵁ ⊤)) s
  -- the LHS section uses w and (pullbackComp j V.ι).app ω[f] ≪≫ ℓ
  have hcomp_eq : ((pullbackComp j V.ι).app ω[f] ≪≫ ℓ) =
      (pullback j).mapIso e0 ≪≫ ψ := by
    let A := (pullbackComp j V.ι).app ω[f]
    let B0 := (pullback j).mapIso e0 ≪≫ ψ
    change (A ≪≫ (A.symm ≪≫ B0)) = B0
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.symm_hom] using Iso.hom_inv_id_assoc A B0.hom
  -- Rewrite target
  change (((pullbackComp j V.ι).app ω[f] ≪≫ ℓ).hom.app ⊤
      (j.pullbackSectionsLE T (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge w)) =
    tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B B) ⊤ (1 : B)
  rw [hcomp_eq]
  -- simplify to evaluations of ψ after pulling e0 through
  rw [Iso.trans_hom, happly]
  have hw : e0.hom.app (j ''ᵁ ⊤) w = s := by
    dsimp only [w]
    change e0.hom.app (j ''ᵁ ⊤) (e0.inv.app (j ''ᵁ ⊤) s) = s
    exact congrArg (fun φ => φ.app (j ''ᵁ ⊤) s) e0.inv_hom_id
  have hstep0 : ((pullback j).mapIso e0).hom.app ⊤
      (j.pullbackSectionsLE T (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge w) =
      j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge s := by
    change ((pullback j).map e0.hom).app ⊤
      (j.pullbackSectionsLE T (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge w) = _
    have hnat := AlgebraicGeometry.Scheme.Hom.pullbackSectionsLE_naturality (g := j)
      (M := T) (N := relativeDifferentialSheaf g) (U := j ''ᵁ ⊤) (V := ⊤)
      (hV := (j.preimage_image_eq ⊤).ge) e0.hom w
    exact hnat.trans (by rw [hw])
  have hgoal0 : Scheme.Modules.Hom.app ψ.hom ⊤
      (((pullback j).mapIso e0).hom.app ⊤
        (j.pullbackSectionsLE T (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge w)) =
      Scheme.Modules.Hom.app ψ.hom ⊤
        (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
          (j.preimage_image_eq ⊤).ge s) :=
    congrArg (fun x => Scheme.Modules.Hom.app ψ.hom ⊤ x) hstep0
  refine hgoal0.trans ?_
  -- Now evaluate ψ on the pulled-back chart differential.
  let M := V.toScheme.relativeDifferentials R
  have hs_pair : affineChartDifferential g j t =
      (schemeDifferentialPair g).2.d (X := op (j ''ᵁ ⊤)) (affineChartSection j t) := by
    rw [affineChartDifferential_eq]
    rfl
  have hpair_s : ePair.hom.val.app (op (j ''ᵁ ⊤)) s =
      (V.toScheme.universalDerivation R).d (affineChartSection j t) := by
    dsimp only [s]
    rw [hs_pair]
    exact hePair (op (j ''ᵁ ⊤)) (affineChartSection j t)
  have hmap_pair : ((pullback j).map ePair.hom).app ⊤
      (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge s) =
      j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge
        ((V.toScheme.universalDerivation R).d (affineChartSection j t)) := by
    have hnat := AlgebraicGeometry.Scheme.Hom.pullbackSectionsLE_naturality (g := j)
      (M := relativeDifferentialSheaf g) (N := M) (U := j ''ᵁ ⊤) (V := ⊤)
      (hV := (j.preimage_image_eq ⊤).ge) ePair.hom s
    refine hnat.trans ?_
    change j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge
      (ePair.hom.val.app (op (j ''ᵁ ⊤)) s) = _
    rw [hpair_s]
  have hrestr_self : M.val.map (homOfLE (show j ''ᵁ ⊤ ≤ j ''ᵁ ⊤ from le_rfl)).op
      ((V.toScheme.universalDerivation R).d (affineChartSection j t)) =
      (V.toScheme.universalDerivation R).d (affineChartSection j t) := by
    simp
    rfl
  have heRP : eRP.hom.app ⊤
      (j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge
        ((V.toScheme.universalDerivation R).d (affineChartSection j t))) =
      (V.toScheme.universalDerivation R).d (affineChartSection j t) := by
    let d := (V.toScheme.universalDerivation R).d (affineChartSection j t)
    let e := (Scheme.Modules.restrictFunctorIsoPullback j).app M
    have hlemma := AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv
      M j ⊤ d
    have hleft : e.inv.app ⊤ (e.hom.app ⊤ ((M.restrictAppIso j ⊤).inv d)) =
        (M.restrictAppIso j ⊤).inv d := by
      have hinv := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤
        ((M.restrictAppIso j ⊤).inv d)) e.hom_inv_id
      rw [happly] at hinv
      simpa using hinv
    have hres : e.inv.app ⊤
        (j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge d) = d := by
      have hstep := congrArg (fun x => e.inv.app ⊤ x) hlemma
      have h1 : e.inv.app ⊤
          (j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge d) =
          (M.restrictAppIso j ⊤).inv d := hstep.symm.trans hleft
      have h2 : (M.restrictAppIso j ⊤).inv d = d := rfl
      exact h1.trans h2
    have hchange : eRP.hom = e.inv := by
      dsimp only [eRP, e]
      rw [Iso.symm_hom]
    change eRP.hom.app ⊤
      (j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge d) = d
    rw [hchange]
    exact hres
  have hApp_iso : (j.appIso ⊤).hom (affineChartSection j t) =
      (Scheme.ΓSpecIso B).inv.hom t := by
    rw [affineChartSection_eq]
    change (j.appIso ⊤).hom ((j.appIso ⊤).inv ((Scheme.ΓSpecIso B).inv.hom t)) = _
    exact (j.appIso ⊤).inv_hom_id_apply _
  have heRestr : eRestr.hom.app ⊤
      ((V.toScheme.universalDerivation R).d (affineChartSection j t)) =
      ((Spec B).universalDerivation R).d ((j.appIso ⊤).hom (affineChartSection j t)) := by
    exact TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso_hom_app_d R j ⊤
      (affineChartSection j t)
  have heRestr' : eRestr.hom.app ⊤
      ((V.toScheme.universalDerivation R).d (affineChartSection j t)) =
      ((Spec B).universalDerivation R).d ((Scheme.ΓSpecIso B).inv.hom t) := by
    rw [heRestr, hApp_iso]
  have heSpec : Scheme.Modules.Hom.app eSpec.hom ⊤
      (((Spec B).universalDerivation R).d ((Scheme.ΓSpecIso B).inv.hom t)) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B)) ⊤
        (KaehlerDifferential.D R B t) := by
    change eSpec.hom.val.app (op ⊤)
      (((Spec B).universalDerivation R).d ((Scheme.ΓSpecIso B).inv.hom t)) = _
    exact TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d R B ⊤ t
  -- assemble ψ0
  have hψ0 : ψ0.hom.app ⊤
      (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge s) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B)) ⊤
        (KaehlerDifferential.D R B t) := by
    dsimp only [ψ0]
    simp only [Iso.trans_hom, happly]
    change Scheme.Modules.Hom.app eSpec.hom ⊤
      (Scheme.Modules.Hom.app eRestr.hom ⊤
        (Scheme.Modules.Hom.app eRP.hom ⊤
          (((pullback j).mapIso ePair).hom.app ⊤
            (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
              (j.preimage_image_eq ⊤).ge s)))) = _
    change Scheme.Modules.Hom.app eSpec.hom ⊤
      (Scheme.Modules.Hom.app eRestr.hom ⊤
        (Scheme.Modules.Hom.app eRP.hom ⊤
          (((pullback j).map ePair.hom).app ⊤
            (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
              (j.preimage_image_eq ⊤).ge s)))) = _
    rw [hmap_pair]
    change Scheme.Modules.Hom.app eSpec.hom ⊤
      (Scheme.Modules.Hom.app eRestr.hom ⊤
        (Scheme.Modules.Hom.app eRP.hom ⊤
          (j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge
            ((V.toScheme.universalDerivation R).d (affineChartSection j t))))) = _
    rw [heRP]
    change Scheme.Modules.Hom.app eSpec.hom ⊤
      (Scheme.Modules.Hom.app eRestr.hom ⊤
        ((V.toScheme.universalDerivation R).d (affineChartSection j t))) = _
    rw [heRestr']
    exact heSpec
  -- tilde map sends D t to 1
  have htilde : ((AlgebraicGeometry.tilde.functor (CommRingCat.of B)).mapIso eΩB).hom.app ⊤
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B)) ⊤
        (KaehlerDifferential.D R B t)) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B B) ⊤ (1 : B) := by
    change Scheme.Modules.Hom.app ((AlgebraicGeometry.tilde.functor (CommRingCat.of B)).map eΩB.hom) ⊤
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B)) ⊤
        (KaehlerDifferential.D R B t)) = _
    change (CategoryTheory.ConcreteCategory.hom
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B)) ⊤ ≫
        ((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of B)).map
          (AlgebraicGeometry.tilde.map eΩB.hom)).hom.app (op ⊤)))
      (KaehlerDifferential.D R B t) = _
    have hcomp := AlgebraicGeometry.tilde.toOpen_map_app eΩB.hom
      (U := ⊤) (R := CommRingCat.of B)
    have hval := congrArg (fun g => (CategoryTheory.ConcreteCategory.hom g)
      (KaehlerDifferential.D R B t)) hcomp
    refine hval.trans ?_
    rw [CategoryTheory.ConcreteCategory.comp_apply]
    congr 1
    have hb' : KaehlerDifferential.D R B t = b () := hb.symm
    rw [hb']
    change (b.equiv (Module.Basis.singleton PUnit (B : Type u)) (Equiv.refl PUnit)) (b ()) = 1
    rw [Module.Basis.equiv_apply]
    simp
  -- final evaluation
  have hψ_eval : Scheme.Modules.Hom.app ψ.hom ⊤
      (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge s) =
      Scheme.Modules.Hom.app (((AlgebraicGeometry.tilde.functor (CommRingCat.of B)).mapIso eΩB).hom) ⊤
        (Scheme.Modules.Hom.app ψ0.hom ⊤
          (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
            (j.preimage_image_eq ⊤).ge s)) := by
    exact happly ψ0.hom
      ((AlgebraicGeometry.tilde.functor (CommRingCat.of B)).mapIso eΩB).hom ⊤
      (j.pullbackSectionsLE (relativeDifferentialSheaf g) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge s)
  rw [hψ_eval, hψ0]
  exact htilde


/-- An endomorphism of the nodal line that fixes the residue class of a section restricts to the
identity on the section. -/
theorem IsSectionResidue.pullback_map_eq_id {R : Type u} [CommRing R] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (hs : s ≫ f = 𝟙 _) (hsm : ∀ x, s x ∈ f.smoothLocus)
    (ρ : R[s].obj (derivedStructureSheaf _) ⟶ (D[C, -1]).obj ω[f]) (hρ : IsSectionResidue f s ρ)
    (v : ω[f] ⟶ ω[f]) (hv : ρ ≫ (D[C, -1]).map v = ρ) : (pullback s).map v = 𝟙 _ := by
  classical
  let V := f.smoothLocus
  let g : V.toScheme ⟶ Spec (CommRingCat.of R) := V.ι ≫ f
  have hSmooth : SmoothOfRelativeDimension 1 g := (smoothLocus_identityChartData f).1
  have hrange : Set.range s ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hsm x
  let sV : Spec (CommRingCat.of R) ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι s hrange
  have hsVι : sV ≫ V.ι = s := IsOpenImmersion.lift_fac V.ι s hrange
  have hsVg : sV ≫ g = 𝟙 _ := by
    dsimp only [g]
    rw [← Category.assoc, hsVι, hs]
  have hCartV : sV.ker.IsEffectiveCartier := by
    let S := Spec (CommRingCat.of R)
    have hpre : s ⁻¹ᵁ f.smoothLocus = (⊤ : S.Opens) := by
      apply le_antisymm le_top
      intro z _
      exact hsm z
    have hcart := HodgeAtoms.Stack.section_cartier_near_smooth f s hs
    dsimp only at hcart
    rw [hpre] at hcart
    let X := CategoryTheory.Limits.pullback f (⊤ : S.Opens).ι
    let eInv : C ⟶ X :=
      CategoryTheory.Limits.pullback.lift (𝟙 C) (f ≫ S.topIso.inv) (by
        simp only [Category.id_comp]
        rw [show (⊤ : S.Opens).ι = S.topIso.hom from (Scheme.topIso_hom S).symm,
          Category.assoc, Iso.inv_hom_id, Category.comp_id])
    let e : X ≅ C :=
      { hom := CategoryTheory.Limits.pullback.fst f (⊤ : S.Opens).ι
        inv := eInv
        hom_inv_id := by
          apply CategoryTheory.Limits.pullback.hom_ext
          · simp only [eInv, Category.assoc, CategoryTheory.Limits.pullback.lift_fst,
              Category.comp_id, Category.id_comp]
          · rw [Category.assoc]
            rw [show eInv ≫ CategoryTheory.Limits.pullback.snd f (⊤ : S.Opens).ι =
                f ≫ S.topIso.inv from by
                  simp only [eInv, CategoryTheory.Limits.pullback.lift_snd]]
            rw [← Category.assoc, CategoryTheory.Limits.pullback.condition, Category.assoc]
            have hι : (⊤ : S.Opens).ι ≫ S.topIso.inv = 𝟙 (⊤ : S.Opens).toScheme := by
              rw [show (⊤ : S.Opens).ι = S.topIso.hom from (Scheme.topIso_hom S).symm,
                Iso.hom_inv_id]
            rw [hι, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          simp only [eInv, CategoryTheory.Limits.pullback.lift_fst, Category.id_comp] }
    have hCartC : s.ker.IsEffectiveCartier := by
      have hcomap : s.ker = (s.ker.comap e.hom).comap e.inv := by
        rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
          Scheme.IdealSheafData.comap_id]
      rw [hcomap]
      haveI : IsIso e.inv := ⟨e.hom, e.inv_hom_id, e.hom_inv_id⟩
      haveI : Flat e.inv := inferInstance
      exact hcart.comap e.inv
    haveI : QuasiCompact (sV ≫ V.ι) := by
      rw [hsVι]
      haveI : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
      infer_instance
    have hker := Stacks.Hilbert.comap_ker_comp_of_isOpenImmersion sV V.ι
    rw [hsVι] at hker
    rw [← hker]
    exact hCartC.comap V.ι
  have localRigid : ∀ (B : CommRingCat.{u}) (j : Spec B ⟶ V.toScheme)
      (hj : IsOpenImmersion j) (t : B)
      (k : Spec (CommRingCat.of (B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) (fun _ => t))))) ⟶
        Spec (CommRingCat.of R))
      (hk : IsOpenImmersion k)
      (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv B (Fin 1) (fun _ => t))))))) s (j ≫ V.ι))
      (ℓ : (pullback (j ≫ V.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B)),
      (letI : IsOpenImmersion j := hj;
        letI : IsOpenImmersion k := hk;
        IsNodalFrameOfDifferential f j ℓ t) →
      t ∈ nonZeroDivisors B →
      (pullback k).map ((pullback s).map v) = 𝟙 _ := by
    intro B j hj t k hk sq ℓ hframe ht
    letI : IsOpenImmersion j := hj
    letI : IsOpenImmersion k := hk
    have hframe' : IsNodalFrameOfDifferential f j ℓ t := hframe
    let a : Spec B ⟶ C := j ≫ V.ι
    let I := Ideal.span (Set.range (dotProductEquiv B (Fin 1) (fun _ => t)))
    let L : (Spec (CommRingCat.of R)).Modules :=
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf
    let τ : R[s].obj ((D[Spec (CommRingCat.of R), -1]).obj L) ⟶ (D[C, -2]).obj ω[f] :=
      shiftedPushforwardMap s (by norm_num : (1 : ℤ) + (-1) = 0)
        (by norm_num : (1 : ℤ) + (-2) = -1) ρ
    have hρ_chart := (isSectionResidue_iff f s ρ).mp hρ B t j k sq ℓ ht hframe'
    have hAff : IsSchemeAffineKoszulTrace s L ω[f] (c := 1) τ (fun _ => t) a k sq
        (structureSheafFrame k) ℓ := by
      have h := (isKoszulTraceDegreeZero_iff s L ω[f] (c := 1) (d := -1) (by norm_num) ρ
        (fun _ => t) a k sq (structureSheafFrame k) ℓ).mp hρ_chart
      simpa only [τ] using h
    obtain ⟨hm, σ, hσ, hmodel⟩ :=
      (isSchemeAffineKoszulTrace_iff s L ω[f] (c := 1) τ (fun _ => t) a k sq
        (structureSheafFrame k) ℓ).mp hAff
    have hτ : τ ≫ (D[C, -2]).map v = τ := by
      let Biso := (DerivedCategory.singleFunctors (Scheme.Modules C)).shiftIso
        (1 : ℤ) (-2) (-1) (by norm_num : (1 : ℤ) + (-2) = -1)
      have hBnat : (shiftFunctor (DerivedCategory (Scheme.Modules C)) (1 : ℤ)).map
            ((D[C, -1]).map v) ≫ Biso.hom.app ω[f] =
          Biso.hom.app ω[f] ≫ (D[C, -2]).map v := Biso.hom.naturality v
      have hv_shift : ρ⟦(1 : ℤ)⟧' ≫ ((D[C, -1]).map v)⟦(1 : ℤ)⟧' = ρ⟦(1 : ℤ)⟧' := by
        rw [← Functor.map_comp, hv]
      dsimp only [τ]
      rw [shiftedPushforwardMap_eq]
      simp only [Category.assoc]
      rw [← hBnat]
      rw [← Category.assoc (ρ⟦(1 : ℤ)⟧') (((D[C, -1]).map v)⟦(1 : ℤ)⟧')
        (Biso.hom.app ω[f])]
      rw [hv_shift]
    let u : tilde (R := CommRingCat.of B) (ModuleCat.of B B) ⟶
        tilde (R := CommRingCat.of B) (ModuleCat.of B B) :=
      ℓ.inv ≫ (pullback a).map v ≫ ℓ.hom
    let Ftilde := AlgebraicGeometry.tilde.functor (CommRingCat.of B)
    let ff := AlgebraicGeometry.tilde.fullyFaithfulFunctor (R := CommRingCat.of B)
    letI : Ftilde.Full := ff.full
    letI : Ftilde.Faithful := ff.faithful
    let fB : ModuleCat.of B B ⟶ ModuleCat.of B B := Ftilde.preimage u
    have hfB : Ftilde.map fB = u := Ftilde.map_preimage u
    have hu : (pullback a).map v ≫ ℓ.hom = ℓ.hom ≫ u := by
      dsimp only [u]
      rw [← Category.assoc, ℓ.hom_inv_id, Category.id_comp]
    have hNat := isSchemeAffinePullSingle_natural a (-1 - ((1 : ℕ) : ℤ)) ℓ v u hu
    have hLtau : L[a].map τ ≫
        L[a].map ((D[C, -1 - ((1 : ℕ) : ℤ)]).map v) = L[a].map τ := by
      rw [← Functor.map_comp]
      have hτ' : τ ≫ (D[C, -1 - ((1 : ℕ) : ℤ)]).map v = τ := hτ
      rw [hτ']
    have hmodel_fix : isSchemeAffineKoszulModelMap B (fun _ => t) σ ≫
        (D[Spec B, -1 - ((1 : ℕ) : ℤ)]).map u =
          isSchemeAffineKoszulModelMap B (fun _ => t) σ := by
      conv_lhs => rw [hmodel.symm]
      simp only [Category.assoc]
      rw [hNat]
      rw [← Category.assoc (L[a].map τ)
        (L[a].map ((D[C, -1 - ((1 : ℕ) : ℤ)]).map v))
        (isSchemeAffinePullSingle a (-1 - ((1 : ℕ) : ℤ)) ℓ)]
      rw [hLtau]
      exact hmodel
    let x : B := fB.hom (1 : B)
    have hfB_eq : fB = ModuleCat.ofHom (x • (LinearMap.id : (B →ₗ[B] B))) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro b
      change fB.hom b = x * b
      have hb : b = b • (1 : B) := by simp
      rw [hb, fB.hom.map_smul]
      simp [x, mul_comm]
    have hmodel_nat := isSchemeAffineKoszulModelMap_comp_map (A := (B : Type u))
      (c := 1) (r := fun _ => t) σ fB
    have hmul : (DerivedCategory.singleFunctor (ModuleCat.{u} B) (-1)).map
        (ModuleCat.ofHom (x • (LinearMap.id :
          (ULift.{u} (B ⧸ I) →ₗ[B] ULift.{u} (B ⧸ I))))) ≫ σ = σ := by
      have hM_eq : isSchemeAffineKoszulModelMap B (fun _ => t)
          (σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B)
            (-1 - ((1 : ℕ) : ℤ))).map fB) =
          isSchemeAffineKoszulModelMap B (fun _ => t) σ := by
        rw [← hmodel_nat]
        change isSchemeAffineKoszulModelMap B (fun _ => t) σ ≫
          (D[Spec B, -1 - ((1 : ℕ) : ℤ)]).map (Ftilde.map fB) =
          isSchemeAffineKoszulModelMap B (fun _ => t) σ
        rw [hfB]
        exact hmodel_fix
      have hformula : ∀ (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) (-1)).obj
            (ModuleCat.of B (ULift.{u} (B ⧸ I))) ⟶
          (DerivedCategory.singleFunctor (ModuleCat.{u} B)
            (-1 - ((1 : ℕ) : ℤ))).obj (ModuleCat.of B B)),
          isSchemeAffineKoszulModelMap B (fun _ => t) τ =
            (Ftilde.mapDerivedCategorySingleFunctor (-1)).inv.app
                (ModuleCat.of B (ULift.{u} (B ⧸ I))) ≫
              Ftilde.mapDerivedCategory.map τ ≫
              (Ftilde.mapDerivedCategorySingleFunctor
                (-1 - ((1 : ℕ) : ℤ))).hom.app (ModuleCat.of B B) := by
        intro τ
        exact isSchemeAffineKoszulModelMap_eq B (fun _ => t) τ
      haveI : Ftilde.mapDerivedCategory.Faithful :=
        (TauCeti.AlgebraicGeometry.Coherent.fullyFaithfulMapDerivedCategoryTildeFunctor
          (CommRingCat.of B)).faithful
      have hFd_eq : Ftilde.mapDerivedCategory.map
          (σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B)
            (-1 - ((1 : ℕ) : ℤ))).map fB) =
          Ftilde.mapDerivedCategory.map σ := by
        have h := hM_eq
        simp only [hformula] at h
        have h2 := (cancel_epi ((Ftilde.mapDerivedCategorySingleFunctor (-1)).inv.app
          (ModuleCat.of B (ULift.{u} (B ⧸ I))))).mp h
        exact (cancel_mono ((Ftilde.mapDerivedCategorySingleFunctor
          (-1 - ((1 : ℕ) : ℤ))).hom.app (ModuleCat.of B B))).mp h2
      have hσfB : σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B)
          (-1 - ((1 : ℕ) : ℤ))).map fB = σ :=
        Functor.map_injective Ftilde.mapDerivedCategory hFd_eq
      have hσ_smul : σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B)
          (-1 - ((1 : ℕ) : ℤ))).map (x • 𝟙 (ModuleCat.of B B)) = σ := by
        have htarget : (ModuleCat.ofHom (x • (LinearMap.id : (B →ₗ[B] B))) :
            ModuleCat.of B B ⟶ ModuleCat.of B B) = (x • 𝟙 (ModuleCat.of B B) :
            ModuleCat.of B B ⟶ ModuleCat.of B B) := rfl
        rw [show (x • 𝟙 (ModuleCat.of B B) : ModuleCat.of B B ⟶ ModuleCat.of B B) = fB
          from htarget.symm.trans hfB_eq.symm]
        exact hσfB
      calc
        (DerivedCategory.singleFunctor (ModuleCat.{u} B) (-1)).map
            (ModuleCat.ofHom (x • (LinearMap.id :
              (ULift.{u} (B ⧸ I) →ₗ[B] ULift.{u} (B ⧸ I))))) ≫ σ
            = (DerivedCategory.singleFunctor (ModuleCat.{u} B) (-1)).map
                (x • 𝟙 (ModuleCat.of B (ULift.{u} (B ⧸ I)))) ≫ σ := rfl
        _ = σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B)
              (-1 - ((1 : ℕ) : ℤ))).map (x • 𝟙 (ModuleCat.of B B)) :=
            derivedSingle_smul_comm σ x
        _ = σ := hσ_smul
    have hxI : x - 1 ∈ I := by
      simpa only [I] using koszulTopEvaluation_rigidity (fun _ : Fin 1 => t) x σ hσ hmul
    have hxquot : (Ideal.Quotient.mk I) x = 1 := by
      have hmem : (Ideal.Quotient.mk I) x = (Ideal.Quotient.mk I) 1 :=
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) x 1).mpr hxI
      exact hmem.trans (map_one (Ideal.Quotient.mk I))
    let Bbar : CommRingCat.{u} := CommRingCat.of (B ⧸ I)
    let φ : B ⟶ Bbar := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let q : Spec Bbar ⟶ Spec B := Spec.map φ
    have hq_u : (Scheme.Modules.pullback q).map u = 𝟙 _ := by
      have hu_eq : u = Ftilde.map (x • 𝟙 (ModuleCat.of B B)) := by
        rw [← hfB, hfB_eq]
        rfl
      have hext : (ModuleCat.extendScalars φ.hom).map
          (x • 𝟙 (ModuleCat.of B B)) = 𝟙 _ := by
        rw [ModuleCat.extendScalars_map_smul_id]
        have hφx : φ.hom x = 1 := hxquot
        rw [hφx, one_smul]
      have hθR : (tilde.functor Bbar).map ((ModuleCat.extendScalars φ.hom).map
          (x • 𝟙 (ModuleCat.of B B))) = 𝟙 _ := by
        rw [hext]
        simp only [CategoryTheory.Functor.map_id]
      let θ : (Scheme.Modules.pullback q).obj (tilde (ModuleCat.of B B)) ⟶
          (tilde.functor Bbar).obj ((ModuleCat.extendScalars φ.hom).obj (ModuleCat.of B B)) :=
        (Stacks.AlgebraicGeometry.pullbackTildeIso B Bbar φ).hom.app (ModuleCat.of B B)
      have hθ_nat := (Stacks.AlgebraicGeometry.pullbackTildeIso B Bbar φ).hom.naturality
        (x • 𝟙 (ModuleCat.of B B))
      change (Scheme.Modules.pullback q).map (Ftilde.map
            (x • 𝟙 (ModuleCat.of B B))) ≫ θ =
          θ ≫ (tilde.functor Bbar).map ((ModuleCat.extendScalars φ.hom).map
            (x • 𝟙 (ModuleCat.of B B))) at hθ_nat
      have hθ_cancel : (Scheme.Modules.pullback q).map (Ftilde.map
          (x • 𝟙 (ModuleCat.of B B))) ≫ θ = θ := by
        calc
          _ = θ ≫ (tilde.functor Bbar).map ((ModuleCat.extendScalars φ.hom).map
                (x • 𝟙 (ModuleCat.of B B))) := hθ_nat
          _ = θ ≫ 𝟙 _ := by rw [hθR]
          _ = θ := Category.comp_id θ
      haveI : IsIso θ := by
        dsimp only [θ]
        infer_instance
      have hq_u' := (cancel_mono θ).mp (hθ_cancel.trans (Category.id_comp θ).symm)
      rw [hu_eq]
      exact hq_u'
    have hq : (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback a).map v) =
        𝟙 _ := by
      have h := congrArg (fun w => (Scheme.Modules.pullback q).map w) hu
      simp only [Functor.map_comp] at h
      have h' : (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback a).map v) ≫
          (Scheme.Modules.pullback q).map ℓ.hom =
          (Scheme.Modules.pullback q).map ℓ.hom := by
        calc
          _ = (Scheme.Modules.pullback q).map ℓ.hom ≫
                (Scheme.Modules.pullback q).map u := h
          _ = (Scheme.Modules.pullback q).map ℓ.hom ≫ 𝟙 _ := by rw [hq_u]
          _ = (Scheme.Modules.pullback q).map ℓ.hom := Category.comp_id _
      haveI : IsIso ((Scheme.Modules.pullback q).map ℓ.hom) :=
        Functor.map_isIso (Scheme.Modules.pullback q) ℓ.hom
      exact (cancel_mono ((Scheme.Modules.pullback q).map ℓ.hom)).mp
        (h'.trans (Category.id_comp _).symm)
    let Φ := Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk sq.w)
    let e : (Scheme.Modules.pullback k).obj
          ((Scheme.Modules.pullback s).obj ω[f]) ⟶
        (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback a).obj ω[f]) :=
      Φ.hom.app ω[f]
    have hnat := Φ.hom.naturality v
    have hnat' : (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullback s).map v) ≫ e =
        e ≫ (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback a).map v) := by
      simpa only [e, Φ, Functor.comp_map] using hnat
    have hnat'' : (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullback s).map v) ≫ e = e := by
      calc
        _ = e ≫ (Scheme.Modules.pullback q).map
              ((Scheme.Modules.pullback a).map v) := hnat'
        _ = e ≫ 𝟙 _ := by rw [hq]
        _ = e := Category.comp_id e
    haveI : IsIso e := by
      dsimp only [e, Φ]
      infer_instance
    exact (cancel_mono e).mp (hnat''.trans (Category.id_comp e).symm)
  have localData : ∀ x : Spec (CommRingCat.of R),
      ∃ (B : CommRingCat.{u}) (j : Spec B ⟶ V.toScheme)
        (hj : IsOpenImmersion j) (t : B)
        (k : Spec (CommRingCat.of (B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) (fun _ => t))))) ⟶
          Spec (CommRingCat.of R))
        (hk : IsOpenImmersion k)
        (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span (Set.range (dotProductEquiv B (Fin 1) (fun _ => t))))))) s (j ≫ V.ι))
        (ℓ : (pullback (j ≫ V.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B)),
        (letI : IsOpenImmersion j := hj;
          letI : IsOpenImmersion k := hk;
          IsNodalFrameOfDifferential f j ℓ t) ∧
        x ∈ k.opensRange ∧ t ∈ nonZeroDivisors B := by
    intro x
    haveI : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
    have buildChart : ∀ (U : V.toScheme.affineOpens)
        (a : Γ(V.toScheme, U.val)),
        sV.ker.ideal ⟨U.val, U.property⟩ = Ideal.span {a} →
        sV x ∈ U.val →
        ∃ (k : Spec (CommRingCat.of (Γ(V.toScheme, U.val) ⧸
            Ideal.span (Set.range (dotProductEquiv Γ(V.toScheme, U.val) (Fin 1)
              (fun _ => a))))) ⟶ Spec (CommRingCat.of R))
          (hk : IsOpenImmersion k)
          (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span (Set.range (dotProductEquiv Γ(V.toScheme, U.val) (Fin 1)
              (fun _ => a))))))) s (U.property.fromSpec ≫ V.ι)),
          x ∈ k.opensRange := by
      intro U a hIa hxU
      have hqker : (CategoryTheory.Limits.pullback.fst (U.property.fromSpec ≫ V.ι) s).ker =
          Scheme.IdealSheafData.ofIdealTop
            ((Ideal.span {a}).map (Scheme.ΓSpecIso Γ(V.toScheme, U.val)).inv.hom) := by
        haveI : QuasiCompact (sV ≫ V.ι) := by
          rw [hsVι]
          infer_instance
        have hpb : IsPullback (CategoryTheory.Limits.pullback.fst (U.property.fromSpec ≫ V.ι) s)
            (CategoryTheory.Limits.pullback.snd (U.property.fromSpec ≫ V.ι) s)
            (U.property.fromSpec ≫ V.ι) s := IsPullback.of_hasPullback _ _
        have hker : s.ker.comap V.ι = sV.ker := by
          have h := Stacks.Hilbert.comap_ker_comp_of_isOpenImmersion sV V.ι
          rwa [hsVι] at h
        calc (CategoryTheory.Limits.pullback.fst (U.property.fromSpec ≫ V.ι) s).ker
            = s.ker.comap (U.property.fromSpec ≫ V.ι) :=
              Stacks.AlgebraicGeometry.ker_eq_comap_ker_of_isPullback hpb
          _ = (s.ker.comap V.ι).comap U.property.fromSpec :=
              Scheme.IdealSheafData.comap_comp s.ker U.property.fromSpec V.ι
          _ = sV.ker.comap U.property.fromSpec := by rw [hker]
          _ = Scheme.IdealSheafData.ofIdealTop ((sV.ker.ideal ⟨U.val, U.property⟩).map
                (Scheme.ΓSpecIso Γ(V.toScheme, U.val)).inv.hom) :=
              Scheme.IdealSheafData.comap_fromSpec_eq_ofIdealTop sV.ker U.property
          _ = Scheme.IdealSheafData.ofIdealTop
                ((Ideal.span {a}).map (Scheme.ΓSpecIso Γ(V.toScheme, U.val)).inv.hom) := by
              rw [hIa]
      obtain ⟨I, e, hq⟩ := IsClosedImmersion.Spec_iff.mp
        (inferInstance : IsClosedImmersion (CategoryTheory.Limits.pullback.fst (U.property.fromSpec ≫ V.ι) s))
      have hq2 : (CategoryTheory.Limits.pullback.fst (U.property.fromSpec ≫ V.ι) s).ker =
          Scheme.IdealSheafData.ofIdealTop
            (I.map (Scheme.ΓSpecIso Γ(V.toScheme, U.val)).inv.hom) := by
        rw [hq, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_Spec_map,
          CommRingCat.hom_ofHom, Ideal.mk_ker]
        rfl
      have hmap : (Ideal.span {a}).map (Scheme.ΓSpecIso Γ(V.toScheme, U.val)).inv.hom =
          I.map (Scheme.ΓSpecIso Γ(V.toScheme, U.val)).inv.hom := by
        have hinj := EquivLike.injective
          (Scheme.IdealSheafData.equivOfIsAffine (X := Spec Γ(V.toScheme, U.val))).symm
        exact hinj (hqker.symm.trans hq2)
      have hspan : Ideal.span {a} = I := by
        let eB := Scheme.ΓSpecIso Γ(V.toScheme, U.val)
        have hcomp_inv : eB.hom.hom.comp eB.inv.hom = RingHom.id _ := by
          rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
        have hinj_map : Function.Injective (Ideal.map eB.inv.hom) := by
          intro J₁ J₂ hJ
          apply_fun Ideal.map eB.hom.hom at hJ
          rw [Ideal.map_map, Ideal.map_map, hcomp_inv, Ideal.map_id, Ideal.map_id] at hJ
          exact hJ
        exact hinj_map hmap
      have hVI : Ideal.span (Set.range (dotProductEquiv Γ(V.toScheme, U.val) (Fin 1)
          (fun _ => a))) = I := by
        rw [span_range_dotProductEquiv_eq, Set.range_const, hspan]
      subst hVI
      have hq1 : e.inv ≫ CategoryTheory.Limits.pullback.fst (U.property.fromSpec ≫ V.ι) s =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span (Set.range (dotProductEquiv Γ(V.toScheme, U.val) (Fin 1)
              (fun _ => a)))))) := by
        rw [hq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have hflip := (IsPullback.of_hasPullback (U.property.fromSpec ≫ V.ι) s).flip
      have sq : IsPullback
          (e.inv ≫ CategoryTheory.Limits.pullback.snd (U.property.fromSpec ≫ V.ι) s)
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span (Set.range (dotProductEquiv Γ(V.toScheme, U.val) (Fin 1)
              (fun _ => a)))))))
          s (U.property.fromSpec ≫ V.ι) := by
        refine hflip.of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
        · simp
        · simp
          exact hq1
        · simp
        · simp
      have hk : IsOpenImmersion
          (e.inv ≫ CategoryTheory.Limits.pullback.snd (U.property.fromSpec ≫ V.ι) s) := by
        haveI : IsIso e.inv := inferInstance
        infer_instance
      have hx : x ∈ (e.inv ≫ CategoryTheory.Limits.pullback.snd (U.property.fromSpec ≫ V.ι) s).opensRange := by
        rw [AlgebraicGeometry.Scheme.Hom.opensRange_comp_of_isIso e.inv
            (CategoryTheory.Limits.pullback.snd (U.property.fromSpec ≫ V.ι) s),
          AlgebraicGeometry.Scheme.Hom.opensRange_pullbackSnd
            (U.property.fromSpec ≫ V.ι) s,
          AlgebraicGeometry.Scheme.Hom.opensRange_comp U.property.fromSpec V.ι,
          U.property.opensRange_fromSpec]
        show s x ∈ V.ι ''ᵁ U.val
        change s x ∈ V.ι.base '' (U.val : Set V.toScheme)
        rw [Set.mem_image]
        exact ⟨sV x, hxU, by rw [← hsVι]; rfl⟩
      exact ⟨e.inv ≫ CategoryTheory.Limits.pullback.snd (U.property.fromSpec ≫ V.ι) s,
        hk, sq, hx⟩
    obtain ⟨U, -, hxU, a, ha, hIa⟩ :=
      hCartV.exists_eq_span_singleton_le ⊤ (Set.mem_univ (sV x))
    have hIa' : sV.ker.ideal ⟨U.val, U.property⟩ = Ideal.span {a} := hIa
    obtain ⟨k0, hk0, sq0, hx0⟩ := buildChart U a hIa' hxU
    let B0 : Type u := Γ(V.toScheme, U.val)
    letI : Algebra R B0 := g.hironaka_sectionsAlgebra U.val
    -- Smoothness of the affine chart over R.
    haveI hSmoothg : Smooth g := hSmooth.smooth
    have hUVtop : U.val ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := le_top
    let ΓR := Γ(Spec (CommRingCat.of R), ⊤)
    have hAlgSmooth : Algebra.Smooth R B0 := by
      rw [← RingHom.smooth_algebraMap]
      rw [Scheme.Hom.algebraMap_sectionsAlgebra]
      have hRΓ : RingHom.Smooth ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) :=
        RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv)
      letI : Algebra ΓR Γ(V.toScheme, U.val) := (g.appLE ⊤ U.val hUVtop).hom.toAlgebra
      have hAlg : Algebra.Smooth ΓR Γ(V.toScheme, U.val) :=
        Stacks.AlgebraicGeometry.algebraSmooth_appLE g
          (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of R)))
          U.property hUVtop
      have hApp : RingHom.Smooth (g.appLE ⊤ U.val hUVtop).hom :=
        RingHom.smooth_algebraMap.mpr hAlg
      simpa only [CommRingCat.hom_comp] using RingHom.Smooth.comp hRΓ hApp
    haveI : Algebra.FormallySmooth R B0 := hAlgSmooth.formallySmooth
    haveI : Algebra.FinitePresentation R B0 := hAlgSmooth.finitePresentation
    haveI : Module.Projective B0 (KaehlerDifferential R B0) :=
      Algebra.FormallySmooth.projective_kaehlerDifferential
    haveI : Module.Finite B0 (KaehlerDifferential R B0) := by infer_instance
    -- The quotient by the local equation is formally étale over R.
    let J0 : Ideal B0 := Ideal.span (Set.range (dotProductEquiv B0 (Fin 1) (fun _ => a)))
    have hJeq : J0 = Ideal.span {a} := by
      dsimp only [J0]
      rw [span_range_dotProductEquiv_eq, Set.range_const]
    let Bq0 := B0 ⧸ J0
    have hspecU0 : U.property.fromSpec ≫ g =
        Spec.map (CommRingCat.ofHom (@algebraMap R B0 _ _ (g.hironaka_sectionsAlgebra U.val))) := by
      rw [AlgebraicGeometry.Scheme.Hom.fromSpec_toSpec (π := g) U.property]
      congr 1
      ext r
      change (@algebraMap R B0 _ _ (g.sectionsAlgebra U.val)) r =
        (@algebraMap R B0 _ _ (g.hironaka_sectionsAlgebra U.val)) r
      rw [Scheme.Hom.algebraMap_sections, Scheme.Hom.algebraMap_sectionsAlgebra]
    have hk0_eq : k0 = Spec.map (CommRingCat.ofHom (algebraMap R Bq0)) := by
      have hw := sq0.w
      calc
        k0 = k0 ≫ (s ≫ f) := by rw [hs, Category.comp_id]
        _ = (k0 ≫ s) ≫ f := by rw [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J0)) ≫
              (U.property.fromSpec ≫ V.ι)) ≫ f := by rw [hw]
        _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J0)) ≫
              (U.property.fromSpec ≫ g) := by
          simp only [Category.assoc]
          rfl
        _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J0)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R B0)) := by rw [hspecU0]
        _ = Spec.map (CommRingCat.ofHom (algebraMap R Bq0)) := by
          rw [← Spec.map_comp]
          congr 1
    have hEt0 : Algebra.FormallyEtale R (B0 ⧸ Ideal.span {a}) := by
      haveI : IsOpenImmersion k0 := hk0
      have hFeScheme : TauCeti.AlgebraicGeometry.FormallyEtale
          (Spec.map (CommRingCat.ofHom (algebraMap R Bq0))) := by
        have h : TauCeti.AlgebraicGeometry.FormallyEtale k0 := inferInstance
        simpa only [hk0_eq] using h
      have hRing : (algebraMap R Bq0).FormallyEtale :=
        (TauCeti.AlgebraicGeometry.formallyEtale_SpecMap_iff
          (CommRingCat.ofHom (algebraMap R Bq0))).mp hFeScheme
      haveI hEtDot : Algebra.FormallyEtale R Bq0 :=
        (RingHom.formallyEtale_algebraMap).mp hRing
      let eQ : Bq0 ≃ₐ[R] (B0 ⧸ Ideal.span {a}) :=
        Ideal.quotientEquivAlgOfEq (R₁ := R) hJeq
      exact Algebra.FormallyEtale.of_equiv eQ
    have haNZ : a ∈ nonZeroDivisors B0 :=
      (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).mp ha
    obtain ⟨w, hwJ, bAway, hbAway⟩ :=
      exists_localized_basis_of_quotient (R := R) (B := B0) a haNZ hEt0
    -- Shrink to the basic open where the localized frame is a basis.
    let U' : V.toScheme.affineOpens :=
      ⟨V.toScheme.basicOpen w, U.property.basicOpen w⟩
    have hleU' : U'.val ≤ U.val := by
      change V.toScheme.basicOpen w ≤ U.val
      exact Scheme.basicOpen_le V.toScheme w
    let t : Γ(V.toScheme, U'.val) :=
      V.toScheme.presheaf.map (homOfLE hleU').op a
    have hmemw : w - 1 ∈ sV.ker.ideal ⟨U.val, U.property⟩ := by
      rw [hIa']
      exact hwJ
    have hw_support : sV x ∈ sV.ker.support :=
      AlgebraicGeometry.Scheme.Hom.range_subset_ker_support sV ⟨x, rfl⟩
    have hideal_le : sV.ker.ideal U ≤
        (U.property.primeIdealOf ⟨sV x, hxU⟩).asIdeal :=
      (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf
        sV.ker U hxU).mp hw_support
    have hmem_prime : w - 1 ∈ (U.property.primeIdealOf ⟨sV x, hxU⟩).asIdeal :=
      hideal_le hmemw
    have hw_notMem : w ∉ (U.property.primeIdealOf ⟨sV x, hxU⟩).asIdeal := by
      intro hwP
      have hsub := Ideal.sub_mem _ hwP hmem_prime
      have hw1 : w - (w - 1) = (1 : B0) := by ring
      rw [hw1] at hsub
      exact (U.property.primeIdealOf ⟨sV x, hxU⟩).isPrime.ne_top
        ((Ideal.eq_top_iff_one _).mpr hsub)
    have hxU' : sV x ∈ U'.val := by
      have hmem_basic : sV x ∈ V.toScheme.basicOpen w :=
        (AlgebraicGeometry.IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf
          (U := U.val) U.property ⟨sV x, hxU⟩ w).mpr hw_notMem
      simpa [U'] using hmem_basic
    have hIa'' : sV.ker.ideal U' = Ideal.span {t} := by
      change sV.ker.ideal (V.toScheme.affineBasicOpen (U := U) w) = Ideal.span {t}
      rw [Scheme.IdealSheafData.ideal_affineBasicOpen_eq_map (J := sV.ker) U w, hIa']
      rw [Scheme.algebraMap_section_basicOpen w]
      rw [Ideal.map_span, Set.image_singleton]
    obtain ⟨k1, hk1, sq1, hx1⟩ := buildChart U' t hIa'' hxU'
    -- Repackage the localized basis as a basis of the localized Kähler module.
    have hF : letI : Algebra R B0 := g.hironaka_sectionsAlgebra U.val
        ∃ b : Module.Basis PUnit (Localization (.powers w))
            (LocalizedModule.Away w (KaehlerDifferential R B0)),
          ∀ j, b j = LocalizedModule.mk
            (KaehlerDifferential.D R B0 ((fun _ : PUnit => a) j)) 1 := by
      haveI : IsLocalizedModule (.powers w)
          (KaehlerDifferential.map R R B0 (Localization.Away w)) :=
        KaehlerDifferential.isLocalizedModule_map R B0 (Localization.Away w) (.powers w)
      let φ : LocalizedModule (.powers w) (KaehlerDifferential R B0) ≃ₗ[B0]
          KaehlerDifferential R (Localization.Away w) :=
        IsLocalizedModule.iso (.powers w)
          (KaehlerDifferential.map R R B0 (Localization.Away w))
      let eA : KaehlerDifferential R (Localization.Away w) ≃ₗ[Localization.Away w]
          LocalizedModule (.powers w) (KaehlerDifferential R B0) :=
        LinearEquiv.extendScalarsOfIsLocalization (.powers w) (Localization.Away w) φ.symm
      refine ⟨bAway.map eA, fun j => ?_⟩
      cases j
      rw [Module.Basis.map_apply]
      have hmk : φ (LocalizedModule.mk (KaehlerDifferential.D R B0 a) 1) =
          KaehlerDifferential.map R R B0 (Localization.Away w)
            (KaehlerDifferential.D R B0 a) :=
        IsLocalizedModule.iso_mk_one (.powers w)
          (KaehlerDifferential.map R R B0 (Localization.Away w)) _
      rw [KaehlerDifferential.map_D] at hmk
      have hsymm : eA (bAway ()) =
          LocalizedModule.mk (KaehlerDifferential.D R B0 a) 1 := by
        dsimp only [eA]
        rw [LinearEquiv.extendScalarsOfIsLocalization_apply]
        change φ.symm (bAway ()) = _
        rw [hbAway, ← hmk, LinearEquiv.symm_apply_apply]
      simpa using hsymm
    obtain ⟨bP, hbP⟩ := localized_frame_basis_on_basic_open (R := R)
      (X := V.toScheme) (f := g) U w (F := fun _ : PUnit => a) hF
    let B1 : Type u := Γ(V.toScheme, U'.val)
    letI : Algebra R B1 := g.hironaka_sectionsAlgebra U'.val
    let b1 : Module.Basis PUnit B1 (KaehlerDifferential R B1) := by
      dsimp only [B1]
      exact bP
    have hb1 : b1 () = KaehlerDifferential.D R B1 t := by
      dsimp only [b1, t, B1, U']
      exact hbP ()
    obtain ⟨ℓ, hframe⟩ := exists_nodal_frame_of_basis f U' t b1 hb1
    have hloc : IsLocalization (Submonoid.powers w) Γ(V.toScheme, U'.val) := by
      exact U.property.isLocalization_basicOpen w
    have ht : t ∈ nonZeroDivisors Γ(V.toScheme, U'.val) := by
      have hmem := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers w)
        Γ(V.toScheme, U'.val) haNZ
      have ht_eq : t = algebraMap B0 Γ(V.toScheme, U'.val) a := by
        dsimp only [t]
        have h := Scheme.algebraMap_section_basicOpen (X := V.toScheme) (U := U.val) w
        rw [h]
      -- hmem uses algebraMap a
      change algebraMap B0 Γ(V.toScheme, U'.val) a ∈ nonZeroDivisors Γ(V.toScheme, U'.val) at hmem
      rw [ht_eq]
      exact hmem
    refine ⟨Γ(V.toScheme, U'.val), U'.property.fromSpec, U'.property.isOpenImmersion_fromSpec,
      t, k1, hk1, sq1, ℓ, hframe, hx1, ht⟩
  refine hom_ext_of_pullback_eq_on_cover ((pullback s).map v) (𝟙 _) ?_
  intro x
  obtain ⟨B, j, hj, t, k, hk, sq, ℓ, hframe, hx, ht⟩ := localData x
  refine ⟨Spec (CommRingCat.of (B ⧸ Ideal.span
      (Set.range (dotProductEquiv B (Fin 1) (fun _ => t))))), k, hk, hx, ?_⟩
  have hlocal : (pullback k).map ((pullback s).map v) = 𝟙 _ :=
    localRigid B j hj t k hk sq ℓ hframe ht
  rw [hlocal]
  exact ((pullback k).map_id _).symm



end HodgeAtoms
