module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_conormal_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import TauCeti.AlgebraicGeometry.Curves.Node.Cotangent
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Conormal
import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- For a Cartesian square of closed immersions of schemes where `i : U ⟶ P` is a regular
immersion of codimension 2 and `P'` is a nodal relative curve over an affine base `Spec R`
whose singular subscheme is `i' : U' ⟶ P'` (`i'.ker = P'.singularLocus R`), the canonical
conormal comparison morphism `conormalCartesianMap sq : g^* i.conormal ⟶ i'.conormal` is an
isomorphism. -/
theorem isIso_conormalCartesianMap_of_nodal_singularLocus
    {R : Type u} [CommRing R]
    {U U' P P' : Scheme.{u}} [P'.Over (Spec (.of R))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (P' ↘ Spec (.of R)))
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (hi : i.IsRegularImmersion 2)
    (hi' : letI := hnodal.syntomic; i'.ker = P'.singularLocus R)
    (sq : IsPullback i' g r i) :
    IsIso (conormalCartesianMap sq) := by
  let : SyntomicOfRelativeDimension 1 (P' ↘ Spec (.of R)) := hnodal.syntomic
  have hEpi : Epi (conormalCartesianMap sq) := conormalCartesianMap_epi sq
  -- Reduce to checking on an open cover indexed by points `x' : U'`.
  have hlocal : ∀ x' : U', ∃ (V : Scheme.{u}) (v : V ⟶ U') (_ : IsOpenImmersion v),
      x' ∈ Set.range v ∧ IsIso ((Scheme.Modules.pullback v).map (conormalCartesianMap sq)) := by
    intro x'
    -- Trivialize `i.conormal` near `g x'`.
    obtain ⟨W, w, hwOpen, hgx, ⟨eW⟩⟩ := hi.exists_pullback_conormal_iso_free (g x')
    have : IsOpenImmersion w := hwOpen
    have hx'pre : x' ∈ g ⁻¹ᵁ w.opensRange := by
      rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange]
      exact hgx
    -- Find an affine open `A'` of `P'` around `i' x'` whose preimage in `U'` lies in `g⁻¹ w`.
    obtain ⟨O, hOopen, hOpre⟩ := i'.isClosedEmbedding.isInducing.isOpen_iff.mp
      (g ⁻¹ᵁ w.opensRange).isOpen
    have hi'x'O : i' x' ∈ O := by
      have : x' ∈ i' ⁻¹' O := hOpre.symm ▸ hx'pre
      exact this
    obtain ⟨_, ⟨U₀, hU₀aff, rfl⟩, hi'x'U₀, hU₀O⟩ :=
      P'.isBasis_affineOpens.exists_subset_of_mem_open hi'x'O hOopen
    let A' : P'.affineOpens := ⟨U₀, hU₀aff⟩
    -- Take the affine chart `v : V ⟶ U'` of `i'` over `A'`.
    let A := Γ(P', A')
    let I : Ideal A := i'.ker.ideal A'
    let B := A ⧸ I
    let V : Scheme.{u} := Spec (CommRingCat.of B)
    let v : V ⟶ U' := i'.affineChart A'
    have hx'V : x' ∈ Set.range v := (i'.mem_range_affineChart_iff A').mpr hi'x'U₀
    have hv_range : Set.range (v ≫ g) ⊆ Set.range w := by
      rintro y ⟨z, rfl⟩
      have hzv : v z ∈ Set.range v := ⟨z, rfl⟩
      have hzA' : i' (v z) ∈ (A'.val : Set P') := (i'.mem_range_affineChart_iff A').mp hzv
      have hzO : i' (v z) ∈ O := hU₀O hzA'
      have hzg : v z ∈ g ⁻¹ᵁ w.opensRange := by
        show v z ∈ (g ⁻¹ᵁ w.opensRange : Set U')
        rw [← hOpre]
        exact hzO
      rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange] at hzg
      exact hzg
    let u : V ⟶ W := IsOpenImmersion.lift w (v ≫ g) hv_range
    have huw : u ≫ w = v ≫ g := IsOpenImmersion.lift_fac w (v ≫ g) hv_range
    -- Build isomorphisms identifying source and target on `V = Spec B` with `tilde` modules.
    let M₁ : ModuleCat.{u} (CommRingCat.of B) := ModuleCat.of B (ULift.{u} (Fin 2) →₀ B)
    let M₂ : ModuleCat.{u} (CommRingCat.of B) := ModuleCat.of B I.Cotangent
    let eSrc : tilde (R := CommRingCat.of B) M₁ ≅
        (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback g).obj i.conormal.obj) :=
      tildeFinsupp (R := CommRingCat.of B) (ULift.{u} (Fin 2)) ≪≫
        (SheafOfModules.pullbackObjFreeIso u.toRingCatSheafHom (ULift.{u} (Fin 2))).symm ≪≫
        (Scheme.Modules.pullback u).mapIso eW.symm ≪≫
        (Scheme.Modules.pullbackComp u w).app i.conormal.obj ≪≫
        (Scheme.Modules.pullbackCongr huw).app i.conormal.obj ≪≫
        ((Scheme.Modules.pullbackComp v g).app i.conormal.obj).symm
    let eTgt : (Scheme.Modules.pullback v).obj i'.conormal.obj ≅
        tilde (R := CommRingCat.of B) M₂ :=
      (Scheme.Modules.pullback v).mapIso i'.conormalObjIsoPullbackKer ≪≫
        i'.pullbackConormalAffineChartIsoTilde A'
    let ψ : tilde (R := CommRingCat.of B) M₁ ⟶ tilde (R := CommRingCat.of B) M₂ :=
      eSrc.hom ≫ (Scheme.Modules.pullback v).map (conormalCartesianMap sq) ≫ eTgt.hom
    have hEpiψ : Epi ψ := by
      have hEpiPB : Epi ((Scheme.Modules.pullback v).map (conormalCartesianMap sq)) := by
        refine ⟨fun {Z} f₁ f₂ hf => ?_⟩
        apply ((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv _ _).injective
        apply (cancel_epi (conormalCartesianMap sq)).1
        have h1 := ((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv_naturality_left
          (conormalCartesianMap sq) f₁).symm
        have h2 := ((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv_naturality_left
          (conormalCartesianMap sq) f₂).symm
        rw [h1, h2, hf]
      exact epi_comp _ _
    -- Extract the underlying `B`-linear map `α` via `moduleSpecΓFunctor`.
    let α : M₁ ⟶ M₂ :=
      (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app M₁ ≫
        moduleSpecΓFunctor.map ψ ≫
        (tilde.toTildeΓNatIso (R := CommRingCat.of B)).inv.app M₂
    have hψ_eq : tilde.map α = ψ := by
      apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective (tilde M₁) (tilde M₂)).1
      have hnat := (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.naturality α
      have h1 : (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app M₁ ≫
          moduleSpecΓFunctor.map (tilde.map α) =
          α ≫ (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app M₂ := hnat.symm
      have h2 : α ≫ (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app M₂ =
          (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app M₁ ≫
            moduleSpecΓFunctor.map ψ := by
        dsimp only [α]
        rw [Category.assoc]
        congr 1
        exact (Category.assoc _ _ _).trans
          ((congrArg (moduleSpecΓFunctor.map ψ ≫ ·)
            ((tilde.toTildeΓNatIso (R := CommRingCat.of B)).inv_hom_id_app M₂)).trans
            (Category.comp_id _))
      exact (cancel_epi ((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app M₁)).1
        (h1.trans h2)
    have hEpiα : Epi α := by
      refine ⟨fun {Z} f₁ f₂ hf => ?_⟩
      have htf : tilde.map f₁ = tilde.map f₂ := by
        have : Epi (tilde.map α) := hψ_eq.symm ▸ hEpiψ
        apply (cancel_epi (tilde.map α)).1
        change (tilde.functor (CommRingCat.of B)).map α ≫
            (tilde.functor (CommRingCat.of B)).map f₁ =
          (tilde.functor (CommRingCat.of B)).map α ≫
            (tilde.functor (CommRingCat.of B)).map f₂
        rw [← (tilde.functor (CommRingCat.of B)).map_comp,
          ← (tilde.functor (CommRingCat.of B)).map_comp, hf]
      have hΓ := congrArg moduleSpecΓFunctor.map htf
      have hnat1 := (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.naturality f₁
      have hnat2 := (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.naturality f₂
      dsimp only [Functor.id_map] at hnat1 hnat2
      have hcomp : f₁ ≫ (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app Z =
          f₂ ≫ (tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app Z := by
        rw [hnat1, hnat2]
        exact congrArg ((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app M₂ ≫ ·) hΓ
      exact (cancel_mono ((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app Z)).1 hcomp
    have hSurjα : Function.Surjective α.hom := (ModuleCat.epi_iff_surjective α).mp hEpiα
    -- Apply `nodal_conormal_baseChange_bijective` on `A = Γ(P', A')`.
    let : Algebra R A := ((P'.baseRingToStructurePresheaf R).app (op A'.val)).hom.toAlgebra
    have : Algebra.FiniteType R A := finiteType_sections_of_locallyOfFiniteType R P' A'
    have hIeq : I = TauCeti.fittingIdeal A Ω[A⁄R] 1 := by
      dsimp only [I]
      rw [hi']
      exact P'.singularLocus_ideal (R := R) A'
    have hUnram : Algebra.FormallyUnramified R (A ⧸ TauCeti.fittingIdeal A Ω[A⁄R] 1) :=
      (P'.singularLocus_ideal (R := R) A') ▸
        P'.formallyUnramified_quotient_singularLocus_ideal hnodal A'
    -- Transport `α.hom` across `hIeq : I = Fitt₁(Ω[A/R])` to apply `nodal_conormal_baseChange_bijective`.
    have hBijAux : ∀ (J : Ideal A) (_ : J = TauCeti.fittingIdeal A Ω[A⁄R] 1)
        (β : (ULift.{u} (Fin 2) →₀ (A ⧸ J)) →ₗ[A ⧸ J] J.Cotangent),
        Function.Surjective β → Function.Bijective β := by
      intro J hJ β hSurjβ
      subst hJ
      let J₀ := TauCeti.fittingIdeal A Ω[A⁄R] 1
      refine (nodal_conormal_baseChange_bijective (R := R) (A := A) hUnram
        (P := ULift.{u} (Fin 2) →₀ (A ⧸ J₀)) β hSurjβ ?_).1
      intro q hq
      let Bq := Localization.AtPrime q
      let φ : (Fin 2 → Bq) →ₗ[Bq] (Bq ⊗[A ⧸ J₀] (ULift.{u} (Fin 2) →₀ (A ⧸ J₀))) :=
        { toFun := fun f => ∑ j : Fin 2, f j ⊗ₜ[A ⧸ J₀] Finsupp.single (ULift.up j) (1 : A ⧸ J₀)
          map_add' := fun f g => by
            simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
          map_smul' := fun c f => by
            simp only [Pi.smul_apply, RingHom.id_apply, TensorProduct.smul_tmul',
              Finset.smul_sum] }
      refine ⟨φ, fun y => ?_⟩
      induction y using TensorProduct.inductionOn with
      | tmul c g =>
        refine ⟨fun j => c * algebraMap (A ⧸ J₀) Bq (g (ULift.up j)), ?_⟩
        change ∑ j : Fin 2,
            (c * algebraMap (A ⧸ J₀) Bq (g (ULift.up j))) ⊗ₜ[A ⧸ J₀]
              Finsupp.single (ULift.up j) (1 : A ⧸ J₀) =
          c ⊗ₜ[A ⧸ J₀] g
        have hsum : ∑ j : Fin 2,
            (c * algebraMap (A ⧸ J₀) Bq (g (ULift.up j))) ⊗ₜ[A ⧸ J₀]
              Finsupp.single (ULift.up j) (1 : A ⧸ J₀) =
            c ⊗ₜ[A ⧸ J₀] (∑ j : Fin 2, g (ULift.up j) •
              Finsupp.single (ULift.up j) (1 : A ⧸ J₀)) := by
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        rw [hsum]
        congr 1
        ext ⟨j⟩
        rw [Fin.sum_univ_two]
        fin_cases j <;> simp
      | add x y hx hy =>
        obtain ⟨fx, rfl⟩ := hx
        obtain ⟨fy, rfl⟩ := hy
        exact ⟨fx + fy, map_add φ fx fy⟩
    have hBijα : Function.Bijective α.hom := hBijAux I hIeq α.hom hSurjα
    have : IsIso α := (ConcreteCategory.isIso_iff_bijective α).mpr hBijα
    have hIsoTilde : IsIso ((tilde.functor (CommRingCat.of B)).map α) := inferInstance
    have : IsIso ψ := hψ_eq ▸ hIsoTilde
    have hIsoMap : IsIso ((Scheme.Modules.pullback v).map (conormalCartesianMap sq)) := by
      have hfactor : (Scheme.Modules.pullback v).map (conormalCartesianMap sq) =
          eSrc.inv ≫ ψ ≫ eTgt.inv := by
        simp [ψ]
      rw [hfactor]
      infer_instance
    exact ⟨V, v, inferInstance, hx'V, hIsoMap⟩
  choose V v hvOpen hxV hIsoV using hlocal
  have : ∀ x' : U', IsOpenImmersion (v x') := hvOpen
  have hcover : TopologicalSpace.IsOpenCover fun x' : U' => (v x').opensRange := by
    refine eq_top_iff.mpr fun x' _ => TopologicalSpace.Opens.mem_iSup.mpr ?_
    exact ⟨x', Scheme.Hom.mem_opensRange.mpr (hxV x')⟩
  exact (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange v hcover
    (conormalCartesianMap sq)).mpr hIsoV

end HodgeAtoms.Stack
