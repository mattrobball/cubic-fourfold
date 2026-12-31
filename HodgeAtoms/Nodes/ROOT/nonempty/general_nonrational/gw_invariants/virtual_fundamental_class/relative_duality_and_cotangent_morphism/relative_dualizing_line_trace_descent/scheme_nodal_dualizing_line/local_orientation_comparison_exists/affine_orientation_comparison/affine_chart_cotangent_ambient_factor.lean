module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».sheaf_pullback_local_predicate
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

private lemma tilde_map_app_top_toOpen_ambient {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (φ : M ⟶ N) (m : M) :
    ((tilde.functor R).map φ).app ⊤ (tilde.toOpen M ⊤ m) = tilde.toOpen N ⊤ (φ m) := by
  have h := congrArg (fun g : M ⟶ _ => g m) (tilde.toOpen_map_app φ ⊤)
  exact h

private lemma tilde_ambient_iso_unique
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (A : Algebra.Extension.{u} R B)
    {F : (Spec (CommRingCat.of B)).Modules}
    (s : A.Ring → Γ(F, ⊤))
    (e₁ e₂ : F ≅ tilde (ModuleCat.of (CommRingCat.of B) A.CotangentSpace))
    (h₁ : ∀ x : A.Ring, e₁.hom.app ⊤ (s x) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of (CommRingCat.of B) A.CotangentSpace) ⊤
        ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x)))
    (h₂ : ∀ x : A.Ring, e₂.hom.app ⊤ (s x) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of (CommRingCat.of B) A.CotangentSpace) ⊤
        ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x))) :
    e₂ = e₁ := by
  let A₀ : ModuleCat.{u} (CommRingCat.of B) := ModuleCat.of (CommRingCat.of B) A.CotangentSpace
  apply Iso.ext
  suffices hcomp : e₁.inv ≫ e₂.hom = 𝟙 (tilde A₀) by
    rw [← Category.id_comp e₂.hom, ← e₁.hom_inv_id, Category.assoc, hcomp, Category.comp_id]
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext (R := CommRingCat.of B) (M := A₀)
  let φ : A₀ ⟶ moduleSpecΓFunctor.obj (tilde A₀) :=
    (tilde.adjunction (R := CommRingCat.of B)).homEquiv A₀ (tilde A₀) (e₁.inv ≫ e₂.hom)
  let idφ : A₀ ⟶ moduleSpecΓFunctor.obj (tilde A₀) :=
    (tilde.adjunction (R := CommRingCat.of B)).homEquiv A₀ (tilde A₀) (𝟙 (tilde A₀))
  suffices hφ : ∀ m : A₀, φ m = idφ m by
    intro m
    exact hφ m
  intro m
  induction m using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul b ω =>
    have hD : ∀ (ω : Ω[A.Ring⁄R]),
        φ ((1 : B) ⊗ₜ[A.Ring] ω) = idφ ((1 : B) ⊗ₜ[A.Ring] ω) := by
      intro ω
      have hmem : ω ∈ Submodule.span A.Ring (Set.range (KaehlerDifferential.D R A.Ring)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction (p := fun ω _ =>
          φ ((1 : B) ⊗ₜ[A.Ring] ω) = idφ ((1 : B) ⊗ₜ[A.Ring] ω)) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨x, rfl⟩
        have hid : e₁.inv.val.app (.op ⊤) (e₁.hom.val.app (.op ⊤) (s x)) = s x :=
          congrArg (fun ψ : F ⟶ F => ψ.val.app (.op ⊤) (s x)) e₁.hom_inv_id
        have h1x : e₁.hom.val.app (.op ⊤) (s x) =
            tilde.toOpen (R := CommRingCat.of B) A₀ ⊤
              ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x)) := h₁ x
        have h2x : e₂.hom.val.app (.op ⊤) (s x) =
            tilde.toOpen (R := CommRingCat.of B) A₀ ⊤
              ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x)) := h₂ x
        have step1 : (e₁.inv ≫ e₂.hom).val.app (.op ⊤) (tilde.toOpen (R := CommRingCat.of B) A₀ ⊤
            ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x))) =
            e₂.hom.val.app (.op ⊤) (e₁.inv.val.app (.op ⊤) (e₁.hom.val.app (.op ⊤) (s x))) := by
          rw [h1x]; rfl
        exact step1.trans ((congrArg (e₂.hom.val.app (.op ⊤)) hid).trans h2x)
      · simp
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      · intro r x _ hx
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        have hsm : (algebraMap A.Ring B r) ⊗ₜ[A.Ring] x =
            (algebraMap A.Ring B r) • ((1 : B) ⊗ₜ[A.Ring] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm, map_smul, map_smul, hx]
    have hbm : b ⊗ₜ[A.Ring] ω = b • ((1 : B) ⊗ₜ[A.Ring] ω) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hbm, map_smul, map_smul, hD ω]

private lemma schemeDifferentialPair_spec_iso_relativeDifferentials
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    let q : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R S))
    letI : (Spec (CommRingCat.of S)).Over (Spec (CommRingCat.of R)) := ⟨q⟩
    ∃ e : (HodgeAtoms.schemeDifferentialPair q).1 ≅
        (Spec (CommRingCat.of S)).relativeDifferentials R,
      ∀ (U : (Opens (Spec (CommRingCat.of S)))ᵒᵖ) (s : Γ(Spec (CommRingCat.of S), U.unop)),
        e.hom.val.app U ((HodgeAtoms.schemeDifferentialPair q).2.d (X := U) s) =
          ((Spec (CommRingCat.of S)).universalDerivation R).d (X := U) s := by
  intro q
  letI : (Spec (CommRingCat.of S)).Over (Spec (CommRingCat.of R)) := ⟨q⟩
  exact HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials
    (Spec (CommRingCat.of S)) q rfl

private lemma tilde_pullback_ambient_iso_spec
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (A : Algebra.Extension.{u} R B) :
    let φAB : CommRingCat.of A.Ring ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A.Ring B)
    let M₀ : ModuleCat.{u} (CommRingCat.of A.Ring) :=
      ModuleCat.of (CommRingCat.of A.Ring) Ω[A.Ring⁄R]
    let A₀ := ModuleCat.of B A.CotangentSpace
    ∃ e : (Scheme.Modules.pullback (Spec.map φAB)).obj (tilde M₀) ≅ tilde A₀,
      ∀ x : A.Ring,
        e.hom.app ⊤ ((Spec.map φAB).pullbackSections (tilde M₀) ⊤
          (tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ (KaehlerDifferential.D R A.Ring x))) =
          tilde.toOpen (R := CommRingCat.of B) A₀ ⊤
            ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x)) := by
  intro φAB M₀ A₀
  let e2 := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φAB).app M₀
  let e3 := (tilde.functor (CommRingCat.of B)).mapIso
    (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₀)
  refine ⟨e2 ≪≫ e3, fun x => ?_⟩
  change e3.hom.app ⊤ (e2.hom.app ⊤
    ((Spec.map φAB).pullbackSections (tilde M₀) ⊤
      (tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ (KaehlerDifferential.D R A.Ring x)))) = _
  have h2 : e2.hom.app ⊤ ((Spec.map φAB).pullbackSections (tilde M₀) ⊤
      (tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ (KaehlerDifferential.D R A.Ring x))) =
      tilde.toOpen (R := CommRingCat.of B) ((ModuleCat.extendScalars φAB.hom).obj M₀) ⊤
        (@TensorProduct.tmul (CommRingCat.of A.Ring) _ (CommRingCat.of B) M₀ _ _
          (φAB.hom.toAlgebra.toModule) _ (1 : B) (KaehlerDifferential.D R A.Ring x)) := by
    erw [Scheme.Hom.pullbackSections_apply]
    exact TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen φAB M₀
      (KaehlerDifferential.D R A.Ring x)
  rw [h2]
  dsimp only [e3, Functor.mapIso_hom]
  erw [tilde_map_app_top_toOpen_ambient]
  rw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]

set_option backward.isDefEq.respectTransparency.types false in
/-- The ambient differential comparison in the affine chart. -/
@[blueprint "affine_chart_cotangent_ambient_factor"]
theorem HodgeAtoms.affineChartCotangentAmbientFactor
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i]
    (p : P ⟶ S) (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (v : Spec (CommRingCat.of B) ⟶ W)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a) :
    let U := a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)
    let g := v ≫ i
    let hU : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ g ⁻¹ᵁ U := by
      dsimp only [g, U]
      rw [hA.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) ⁻¹ᵁ
        (a ⁻¹ᵁ (a ''ᵁ ⊤))
      rw [a.preimage_image_eq, Scheme.Hom.preimage_top]
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    let Ω := (HodgeAtoms.schemeDifferentialPair p).1
    let dΩ := (HodgeAtoms.schemeDifferentialPair p).2
    let pull (M : P.Modules) (x : Γ(M, U)) :
        Γ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj M), ⊤) :=
      ((Scheme.Modules.pullbackComp v i).inv.app M).app ⊤ (g.pullbackSectionsLE M U ⊤ hU x)
    let A₀ := ModuleCat.of B A.CotangentSpace
    ∃! e₀ : (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj Ω) ≅ tilde A₀,
      ∀ x : A.Ring,
        e₀.hom.app ⊤ (pull Ω (dΩ.d (X := op U) (eA.symm x))) =
          tilde.toOpen (R := CommRingCat.of B) A₀ ⊤ ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x)) := by
  intro U g hU eA Ω dΩ pull A₀
  let q : Spec (CommRingCat.of A.Ring) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R A.Ring))
  let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A.Ring) :=
    Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))
  let : (Spec (CommRingCat.of A.Ring)).Over (Spec (CommRingCat.of R)) := ⟨q⟩
  let M₀ : ModuleCat.{u} (CommRingCat.of A.Ring) :=
    ModuleCat.of (CommRingCat.of A.Ring) Ω[A.Ring⁄R]
  have hcomp_eq : g = f ≫ a := hA.w
  obtain ⟨eEt, heEt, -⟩ := HodgeAtoms.schemeDifferentialPair_etaleComparison p q a aS ha
  obtain ⟨eSpec, heSpec⟩ := schemeDifferentialPair_spec_iso_relativeDifferentials (R := R) (S := A.Ring)
  let eTilde := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of A.Ring)
  obtain ⟨ePb, hePb⟩ := tilde_pullback_ambient_iso_spec A
  let iso1 : (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj Ω) ≅
      (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback a).obj Ω) :=
    (Scheme.Modules.pullbackComp v i).app Ω ≪≫
      (Scheme.Modules.pullbackCongr hcomp_eq).app Ω ≪≫
      ((Scheme.Modules.pullbackComp f a).app Ω).symm
  let iso2 : (Scheme.Modules.pullback a).obj Ω ≅ tilde M₀ :=
    eEt ≪≫ eSpec ≪≫ eTilde
  let e₀ : (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj Ω) ≅ tilde A₀ :=
    iso1 ≪≫ (Scheme.Modules.pullback f).mapIso iso2 ≪≫ ePb
  have he₀ : ∀ x : A.Ring,
      e₀.hom.app ⊤ (pull Ω (dΩ.d (X := op U) (eA.symm x))) =
        tilde.toOpen (R := CommRingCat.of B) A₀ ⊤
          ((1 : B) ⊗ₜ[A.Ring] (KaehlerDifferential.D R A.Ring x)) := by
    intro x
    let sx : Γ(Ω, U) := dΩ.d (X := op U) (eA.symm x)
    have htop_a : (⊤ : (Spec (CommRingCat.of A.Ring)).Opens) ≤ a ⁻¹ᵁ U := by simp [U]
    have hstep1 : iso1.hom.app ⊤ (pull Ω sx) =
        f.pullbackSectionsLE ((Scheme.Modules.pullback a).obj Ω) ⊤ ⊤ f.preimage_top.ge
          (a.pullbackSectionsLE Ω U ⊤ htop_a sx) := by
      dsimp only [iso1, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, pull]
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      have hcancel := congrArg (fun φ : (Scheme.Modules.pullback g).obj Ω ⟶
          (Scheme.Modules.pullback g).obj Ω =>
          φ.app ⊤ (g.pullbackSectionsLE Ω U ⊤ hU sx))
        ((Scheme.Modules.pullbackComp v i).app Ω).inv_hom_id
      dsimp only [Iso.app_hom, Iso.app_inv] at hcancel
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hcancel
      rw [hcancel, Scheme.Hom.pullbackSectionsLE_congr g Ω U ⊤ hU hcomp_eq sx]
      exact Scheme.Hom.pullbackSectionsLE_comp a Ω U f ⊤ htop_a f.preimage_top.ge sx
    have hstep2 : iso2.hom.app ⊤ (a.pullbackSectionsLE Ω U ⊤ htop_a sx) =
        tilde.toOpen (R := CommRingCat.of A.Ring) M₀ ⊤ (KaehlerDifferential.D R A.Ring x) := by
      change eTilde.hom.val.app (.op ⊤) (eSpec.hom.val.app (.op ⊤) (eEt.hom.app ⊤
        (a.pullbackSectionsLE Ω U ⊤ htop_a sx))) = _
      have hEt_top : eEt.hom.app ⊤ (a.pullbackSectionsLE Ω U ⊤ htop_a sx) =
          (HodgeAtoms.schemeDifferentialPair q).2.d (X := op ⊤)
            ((Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv x) := by
        have hnat := PresheafOfModules.naturality_apply eEt.hom.val (homOfLE htop_a).op
          (a.pullbackSections Ω U sx)
        rw [Scheme.Hom.pullbackSectionsLE_apply]
        erw [hnat]
        have hEt_U : eEt.hom.app (a ⁻¹ᵁ U) (a.pullbackSections Ω U sx) =
            (HodgeAtoms.schemeDifferentialPair q).2.d (X := op (a ⁻¹ᵁ U)) (a.c.app (op U) (eA.symm x)) := by
          have := heEt U (eA.symm x)
          rw [Adjunction.homEquiv_unit] at this
          erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at this
          rw [Scheme.Hom.pullbackSections_apply]
          exact this
        erw [hEt_U]
        erw [← (HodgeAtoms.schemeDifferentialPair q).2.d_map (homOfLE htop_a).op]
        congr 1
        have happ : a.appLE U ⊤ htop_a = (a.appIso ⊤).hom := by
          simp [Scheme.Hom.appIso_hom', U]
        change a.appLE U ⊤ htop_a (eA.symm x) = _
        rw [happ]
        exact Iso.inv_hom_id_apply (a.appIso ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv x)
      rw [hEt_top]
      have hSpec_top : eSpec.hom.val.app (.op ⊤) ((HodgeAtoms.schemeDifferentialPair q).2.d (X := op ⊤)
          ((Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv x)) =
          ((Spec (CommRingCat.of A.Ring)).universalDerivation R).d (X := op ⊤)
            ((Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv x) :=
        heSpec (op ⊤) _
      rw [hSpec_top]
      have hTilde_top := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d
        R (CommRingCat.of A.Ring) ⊤ x
      simpa [eTilde] using hTilde_top
    change ePb.hom.app ⊤ (((Scheme.Modules.pullback f).map iso2.hom).app ⊤ (iso1.hom.app ⊤ (pull Ω sx))) = _
    rw [hstep1, Scheme.Hom.pullbackSectionsLE_naturality, hstep2,
      Scheme.Hom.pullbackSectionsLE_top]
    exact hePb x
  exact ⟨e₀, he₀, fun e' he' => tilde_ambient_iso_unique A
    (fun x => pull Ω (dΩ.d (X := op U) (eA.symm x))) e₀ e' he₀ he'⟩
