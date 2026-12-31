module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.CategoryTheory.Adjunction.Limits
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.ZariskiSiteComparison

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On the universe-lifted Zariski site of an affine scheme `T`, every
quasi-coherent ordinary sheaf of modules `M` in universe `u + 1` admits a global
presentation as a cokernel of a map between coproducts of the unit module such
that global sections over `⊤` (as abelian groups) preserve both the cokernel and
the two coproducts. -/
@[blueprint "zariski_lifted_qc_affine_exact_presentation"]
theorem zariskiLiftedQcAffineExactPresentation (T : Scheme.{u}) (hT : IsAffine T)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) M) :
    let A := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let ΓZar : SheafOfModules.{u + 1} (ringCatSheaf A) ⥤ AddCommGrpCat.{u + 1} :=
      SheafOfModules.evaluation (ringCatSheaf A) (op (AsSmall.equiv.functor.obj (⊤ : T.Opens))) ⋙
        forget₂ _ AddCommGrpCat.{u + 1}
    ∃ (I J : Type (u + 1))
      (f : (∐ fun _ : I => SheafOfModules.unit (ringCatSheaf A)) ⟶
           (∐ fun _ : J => SheafOfModules.unit (ringCatSheaf A)))
      (p : (∐ fun _ : J => SheafOfModules.unit (ringCatSheaf A)) ⟶ M)
      (hfp : f ≫ p = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ p hfp)) ∧
      Nonempty (IsColimit (CokernelCofork.ofπ (f := ΓZar.map f) (ΓZar.map p)
        (by
          rw [← ΓZar.map_comp, hfp]
          exact Functor.map_zero
            (forget₂ (ModuleCat.{u + 1} ((ringCatSheaf A).obj.obj (op (AsSmall.equiv.functor.obj (⊤ : T.Opens)))))
              AddCommGrpCat.{u + 1}) _ _))) ∧
      Nonempty (IsColimit (Cofan.mk
        (ΓZar.obj (∐ fun _ : I => SheafOfModules.unit (ringCatSheaf A)))
        (fun i => ΓZar.map (Sigma.ι (fun _ : I => SheafOfModules.unit (ringCatSheaf A)) i)))) ∧
      Nonempty (IsColimit (Cofan.mk
        (ΓZar.obj (∐ fun _ : J => SheafOfModules.unit (ringCatSheaf A)))
        (fun j => ΓZar.map (Sigma.ι (fun _ : J => SheafOfModules.unit (ringCatSheaf A)) j)))) := by
  classical
  have : IsAffine T := hT
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let ΓZar : SheafOfModules.{u + 1} (ringCatSheaf A) ⥤ AddCommGrpCat.{u + 1} :=
    SheafOfModules.evaluation (ringCatSheaf A) (op (AsSmall.equiv.functor.obj (⊤ : T.Opens))) ⋙
      forget₂ _ AddCommGrpCat.{u + 1}
  -- Helper lemmas for `Spec (ULift R₀)` ring equivalences (reused from agy-1220-4gbn).
  have localRingHom_ulift_down : ∀ {B : Type u} [CommRing B]
      (e : B ≃+* ULift.{u + 1} B) (p : PrimeSpectrum (ULift.{u + 1} B))
      (x : Localization.AtPrime p.asIdeal),
      Localization.localRingHom (PrimeSpectrum.comap e.toRingHom p).asIdeal p.asIdeal
          e.toRingHom rfl
        (Localization.localRingHom p.asIdeal (PrimeSpectrum.comap e.toRingHom p).asIdeal
          e.symm.toRingHom (by
            ext a
            change a ∈ p.asIdeal ↔ e (e.symm a) ∈ p.asIdeal
            simp) x) = x := by
    intro B _ e p x
    induction x using Localization.induction_on with
    | H ab =>
      rcases ab with ⟨a, b⟩
      dsimp only
      rw [Localization.mk_eq_mk', Localization.localRingHom_mk']
      have h1 := Localization.localRingHom_mk'
        (PrimeSpectrum.comap e.toRingHom p).asIdeal p.asIdeal e.toRingHom rfl
        (e.symm.toRingHom a) ⟨e.symm.toRingHom b.val, by
          change e (e.symm b.val) ∉ p.asIdeal
          rw [e.apply_symm_apply]
          exact b.property⟩
      rw [h1]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply,
        Subtype.coe_eta]
  have localRingHom_down_ulift : ∀ {B : Type u} [CommRing B]
      (e : B ≃+* ULift.{u + 1} B) (p : PrimeSpectrum B)
      (x : Localization.AtPrime p.asIdeal),
      Localization.localRingHom (PrimeSpectrum.comap e.symm.toRingHom p).asIdeal p.asIdeal
          e.symm.toRingHom rfl
        (Localization.localRingHom p.asIdeal (PrimeSpectrum.comap e.symm.toRingHom p).asIdeal
          e.toRingHom (by
            ext a
            change a ∈ p.asIdeal ↔ e.symm (e a) ∈ p.asIdeal
            simp) x) = x := by
    intro B _ e p x
    induction x using Localization.induction_on with
    | H ab =>
      rcases ab with ⟨a, b⟩
      dsimp only
      rw [Localization.mk_eq_mk', Localization.localRingHom_mk']
      have h1 := Localization.localRingHom_mk'
        (PrimeSpectrum.comap e.symm.toRingHom p).asIdeal p.asIdeal e.symm.toRingHom rfl
        (e.toRingHom a) ⟨e.toRingHom b.val, by
          change e.symm (e b.val) ∉ p.asIdeal
          rw [e.symm_apply_apply]
          exact b.property⟩
      rw [h1]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply,
        Subtype.coe_eta]
  have localizedModule_mk_eq_mk'_u : ∀ {B : Type u} [CommRing B]
      (I : Ideal B) [I.IsPrime] (a : B) (b : I.primeCompl),
      LocalizedModule.mk a b = IsLocalization.mk' (Localization.AtPrime I) a b := by
    intro B _ I _ a b
    refine IsLocalization.eq_mk'_iff_mul_eq.mpr ?_
    rw [mul_comm, ← Algebra.smul_def]
    change b.val • LocalizedModule.mk a b = LocalizedModule.mk a 1
    exact (LocalizedModule.smul'_mk b.val a b).trans (by
      exact (LocalizedModule.mk_eq (S := I.primeCompl)).mpr
        ⟨1, by simp [mul_comm, Submonoid.smul_def, smul_eq_mul]⟩)
  have localizedModule_mk_eq_mk'_u1 : ∀ {B : Type (u + 1)} [CommRing B]
      (I : Ideal B) [I.IsPrime] (a : B) (b : I.primeCompl),
      LocalizedModule.mk a b = IsLocalization.mk' (Localization.AtPrime I) a b := by
    intro B _ I _ a b
    refine IsLocalization.eq_mk'_iff_mul_eq.mpr ?_
    rw [mul_comm, ← Algebra.smul_def]
    change b.val • LocalizedModule.mk a b = LocalizedModule.mk a 1
    exact (LocalizedModule.smul'_mk b.val a b).trans (by
      exact (LocalizedModule.mk_eq (S := I.primeCompl)).mpr
        ⟨1, by simp [mul_comm, Submonoid.smul_def, smul_eq_mul]⟩)
  let specRingHomDown : ∀ {B : Type u} {C : Type (u + 1)} [CommRing B] [CommRing C]
      (f : C →+* B)
      (U : Opens (PrimeSpectrum.Top C))
      (V : Opens (PrimeSpectrum.Top B))
      (hUV : V.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier),
      ((Spec.structureSheaf (CommRingCat.of C)).obj.obj (op U)) →+*
        ((Spec.structureSheaf (CommRingCat.of B)).obj.obj (op V)) :=
    fun {B C} _ _ f U V hUV =>
      let locHom (p : V) :
          Localization.AtPrime (PrimeSpectrum.comap f p.val).asIdeal →+*
            Localization.AtPrime p.val.asIdeal :=
        Localization.localRingHom (PrimeSpectrum.comap f p.val).asIdeal p.val.asIdeal f rfl
      { toFun := fun s =>
          ⟨fun p => locHom p (s.val ⟨PrimeSpectrum.comap f p.val, hUV p.property⟩), by
            intro p
            obtain ⟨W, m, iWU, a, b, hfrac⟩ := s.property ⟨PrimeSpectrum.comap f p.val, hUV p.property⟩
            refine ⟨⟨PrimeSpectrum.comap f ⁻¹' W.carrier,
                (PrimeSpectrum.continuous_comap f).isOpen_preimage _ W.is_open'⟩ ⊓ V,
              ⟨m, p.property⟩, Opens.infLERight _ _, f a, f b, ?_⟩
            intro q
            have hqW : PrimeSpectrum.comap f q.val ∈ W := q.property.1
            have hqV : q.val ∈ V := q.property.2
            obtain ⟨hbp, hq⟩ := hfrac ⟨PrimeSpectrum.comap f q.val, hqW⟩
            refine ⟨hbp, ?_⟩
            let bsub : (PrimeSpectrum.comap f q.val).asIdeal.primeCompl := ⟨b, hbp⟩
            let fbsub : q.val.asIdeal.primeCompl := ⟨f b, hbp⟩
            have hq' : s.val ⟨PrimeSpectrum.comap f q.val, hUV hqV⟩ =
                IsLocalization.mk' (Localization.AtPrime (PrimeSpectrum.comap f q.val).asIdeal)
                  a bsub :=
              hq.trans (localizedModule_mk_eq_mk'_u1 _ a bsub)
            change locHom ⟨q.val, hqV⟩
              (s.val ⟨PrimeSpectrum.comap f q.val, hUV hqV⟩) =
                LocalizedModule.mk (f a) fbsub
            rw [hq', localizedModule_mk_eq_mk'_u _ (f a) fbsub]
            exact Localization.localRingHom_mk' _ _ f rfl a bsub⟩
        map_one' := Subtype.ext <| funext fun p => (locHom p).map_one
        map_mul' := fun s t => Subtype.ext <| funext fun p => (locHom p).map_mul _ _
        map_zero' := Subtype.ext <| funext fun p => (locHom p).map_zero
        map_add' := fun s t => Subtype.ext <| funext fun p => (locHom p).map_add _ _ }
  let specRingHomUp : ∀ {B : Type u} {C : Type (u + 1)} [CommRing B] [CommRing C]
      (f : B →+* C)
      (U : Opens (PrimeSpectrum.Top B))
      (V : Opens (PrimeSpectrum.Top C))
      (hUV : V.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier),
      ((Spec.structureSheaf (CommRingCat.of B)).obj.obj (op U)) →+*
        ((Spec.structureSheaf (CommRingCat.of C)).obj.obj (op V)) :=
    fun {B C} _ _ f U V hUV =>
      let locHom (p : V) :
          Localization.AtPrime (PrimeSpectrum.comap f p.val).asIdeal →+*
            Localization.AtPrime p.val.asIdeal :=
        Localization.localRingHom (PrimeSpectrum.comap f p.val).asIdeal p.val.asIdeal f rfl
      { toFun := fun s =>
          ⟨fun p => locHom p (s.val ⟨PrimeSpectrum.comap f p.val, hUV p.property⟩), by
            intro p
            obtain ⟨W, m, iWU, a, b, hfrac⟩ := s.property ⟨PrimeSpectrum.comap f p.val, hUV p.property⟩
            refine ⟨⟨PrimeSpectrum.comap f ⁻¹' W.carrier,
                (PrimeSpectrum.continuous_comap f).isOpen_preimage _ W.is_open'⟩ ⊓ V,
              ⟨m, p.property⟩, Opens.infLERight _ _, f a, f b, ?_⟩
            intro q
            have hqW : PrimeSpectrum.comap f q.val ∈ W := q.property.1
            have hqV : q.val ∈ V := q.property.2
            obtain ⟨hbp, hq⟩ := hfrac ⟨PrimeSpectrum.comap f q.val, hqW⟩
            refine ⟨hbp, ?_⟩
            let bsub : (PrimeSpectrum.comap f q.val).asIdeal.primeCompl := ⟨b, hbp⟩
            let fbsub : q.val.asIdeal.primeCompl := ⟨f b, hbp⟩
            have hq' : s.val ⟨PrimeSpectrum.comap f q.val, hUV hqV⟩ =
                IsLocalization.mk' (Localization.AtPrime (PrimeSpectrum.comap f q.val).asIdeal)
                  a bsub :=
              hq.trans (localizedModule_mk_eq_mk'_u _ a bsub)
            change locHom ⟨q.val, hqV⟩
              (s.val ⟨PrimeSpectrum.comap f q.val, hUV hqV⟩) =
                LocalizedModule.mk (f a) fbsub
            rw [hq', localizedModule_mk_eq_mk'_u1 _ (f a) fbsub]
            exact Localization.localRingHom_mk' _ _ f rfl a bsub⟩
        map_one' := Subtype.ext <| funext fun p => (locHom p).map_one
        map_mul' := fun s t => Subtype.ext <| funext fun p => (locHom p).map_mul _ _
        map_zero' := Subtype.ext <| funext fun p => (locHom p).map_zero
        map_add' := fun s t => Subtype.ext <| funext fun p => (locHom p).map_add _ _ }
  have specULift_left_inv_pt : ∀ {B : Type u} [CommRing B]
      (e : B ≃+* ULift.{u + 1} B)
      {p q : PrimeSpectrum B} (hpq : q = p)
      (x : Localization.AtPrime q.asIdeal),
      Localization.localRingHom (PrimeSpectrum.comap e.symm.toRingHom p).asIdeal p.asIdeal
          e.symm.toRingHom rfl
        (Localization.localRingHom q.asIdeal (PrimeSpectrum.comap e.symm.toRingHom p).asIdeal
          e.toRingHom (by subst hpq; ext a; change a ∈ q.asIdeal ↔ e.symm (e a) ∈ q.asIdeal; simp) x) =
        cast (by rw [hpq]) x := by
    intro B _ e p q hpq x
    subst hpq
    exact localRingHom_down_ulift e q x
  have specULift_right_inv_pt : ∀ {B : Type u} [CommRing B]
      (e : B ≃+* ULift.{u + 1} B)
      {p q : PrimeSpectrum (ULift.{u + 1} B)} (hpq : q = p)
      (x : Localization.AtPrime q.asIdeal),
      Localization.localRingHom (PrimeSpectrum.comap e.toRingHom p).asIdeal p.asIdeal
          e.toRingHom rfl
        (Localization.localRingHom q.asIdeal (PrimeSpectrum.comap e.toRingHom p).asIdeal
          e.symm.toRingHom (by subst hpq; ext a; change a ∈ q.asIdeal ↔ e (e.symm a) ∈ q.asIdeal; simp) x) =
        cast (by rw [hpq]) x := by
    intro B _ e p q hpq x
    subst hpq
    exact localRingHom_ulift_down e q x
  have section_cast_eq_u : ∀ {B : Type u} [CommRing B]
      {U : Opens (PrimeSpectrum.Top B)}
      (s : ∀ x : U, Localization.AtPrime x.val.asIdeal)
      {p q : U} (hpq : q.val = p.val),
      cast (by rw [hpq]) (s q) = s p := by
    intro B _ U s ⟨p, hp⟩ ⟨q, hq⟩ hpq
    dsimp only at hpq
    subst hpq
    rfl
  have section_cast_eq_u1 : ∀ {B : Type (u + 1)} [CommRing B]
      {U : Opens (PrimeSpectrum.Top B)}
      (s : ∀ x : U, Localization.AtPrime x.val.asIdeal)
      {p q : U} (hpq : q.val = p.val),
      cast (by rw [hpq]) (s q) = s p := by
    intro B _ U s ⟨p, hp⟩ ⟨q, hq⟩ hpq
    dsimp only at hpq
    subst hpq
    rfl
  let specULiftRingEquiv : ∀ {B : Type u} [CommRing B]
      (e : B ≃+* ULift.{u + 1} B)
      (U : Opens (PrimeSpectrum.Top (ULift.{u + 1} B))),
      let U₀ : Opens (PrimeSpectrum.Top B) :=
        ⟨PrimeSpectrum.comap e.symm.toRingHom ⁻¹' U.carrier,
          (PrimeSpectrum.continuous_comap e.symm.toRingHom).isOpen_preimage _ U.is_open'⟩
      ((Spec.structureSheaf (CommRingCat.of (ULift.{u + 1} B))).obj.obj (op U)) ≃+*
        ((Spec.structureSheaf (CommRingCat.of B)).obj.obj (op U₀)) := by
    intro B _ e U U₀
    have h1 : U₀.carrier ⊆ PrimeSpectrum.comap e.symm.toRingHom ⁻¹' U.carrier := Set.Subset.rfl
    have h2 : U.carrier ⊆ PrimeSpectrum.comap e.toRingHom ⁻¹' U₀.carrier := by
      intro p hp
      change PrimeSpectrum.comap e.symm.toRingHom (PrimeSpectrum.comap e.toRingHom p) ∈ U.carrier
      have heq : PrimeSpectrum.comap e.symm.toRingHom (PrimeSpectrum.comap e.toRingHom p) = p := by
        ext x
        change e (e.symm x) ∈ p.asIdeal ↔ x ∈ p.asIdeal
        simp
      rw [heq]; exact hp
    refine RingEquiv.ofRingHom
      (specRingHomDown e.symm.toRingHom U U₀ h1)
      (specRingHomUp e.toRingHom U₀ U h2) ?_ ?_
    · ext s
      apply Subtype.ext; funext p
      have hp : PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap e.symm.toRingHom p.val) = p.val := by
        ext x; change e.symm (e x) ∈ p.val.asIdeal ↔ x ∈ p.val.asIdeal; simp
      rw [RingHom.comp_apply, RingHom.id_apply]
      exact (specULift_left_inv_pt e hp _).trans (section_cast_eq_u s.val hp)
    · ext s
      apply Subtype.ext; funext p
      have hp : PrimeSpectrum.comap e.symm.toRingHom (PrimeSpectrum.comap e.toRingHom p.val) = p.val := by
        ext x; change e (e.symm x) ∈ p.val.asIdeal ↔ x ∈ p.val.asIdeal; simp
      rw [RingHom.comp_apply, RingHom.id_apply]
      exact (specULift_right_inv_pt e hp _).trans (section_cast_eq_u1 s.val hp)
  -- Step 1: order iso of opens between `Spec R` and `T`, where `R = ULift Γ(T, ⊤)`.
  let R₀ : CommRingCat.{u} := Γ(T, ⊤)
  let R : CommRingCat.{u + 1} := CommRingCat.of (ULift.{u + 1} R₀)
  let eR : R₀ ≃+* R := ULift.ringEquiv.symm
  let hHomeo₀ : T ≃ₜ Spec R₀ := T.isoSpec.hom.homeomorph
  let hOrd₁ : PrimeSpectrum R₀ ≃o PrimeSpectrum R := PrimeSpectrum.comapEquiv eR
  have hCont₁ : Continuous hOrd₁ := PrimeSpectrum.continuous_comap eR.symm.toRingHom
  have hCont₁' : Continuous hOrd₁.symm := PrimeSpectrum.continuous_comap eR.toRingHom
  let hHomeo₁ : Spec R₀ ≃ₜ Spec R :=
    { toFun := hOrd₁
      invFun := hOrd₁.symm
      left_inv := hOrd₁.left_inv
      right_inv := hOrd₁.right_inv
      continuous_toFun := hCont₁
      continuous_invFun := hCont₁' }
  let eTop : T ≃ₜ Spec R := hHomeo₀.trans hHomeo₁
  let eOpens₁ : (Spec R).Opens ≃o (Spec R₀).Opens :=
    { toFun := fun U => ⟨hHomeo₁ ⁻¹' U.carrier, hHomeo₁.continuous.isOpen_preimage _ U.is_open'⟩
      invFun := fun V => ⟨hHomeo₁.symm ⁻¹' V.carrier, hHomeo₁.symm.continuous.isOpen_preimage _ V.is_open'⟩
      left_inv := fun U => by ext x; simp
      right_inv := fun V => by ext x; simp
      map_rel_iff' := by
        intro U V
        constructor
        · intro h x hx
          have := h (show hHomeo₁.symm x ∈ hHomeo₁ ⁻¹' U.carrier by simpa using hx)
          simpa using this
        · intro h x hx
          exact h hx }
  let eOpens : (Spec R).Opens ≃o T.Opens :=
    { toFun := fun U => ⟨eTop ⁻¹' U.carrier, eTop.continuous.isOpen_preimage _ U.is_open'⟩
      invFun := fun V => ⟨eTop.symm ⁻¹' V.carrier, eTop.symm.continuous.isOpen_preimage _ V.is_open'⟩
      left_inv := fun U => by ext x; simp
      right_inv := fun V => by ext x; simp
      map_rel_iff' := by
        intro U V
        constructor
        · intro h x hx
          have := h (show eTop.symm x ∈ eTop ⁻¹' U.carrier by simpa using hx)
          simpa using this
        · intro h x hx
          exact h hx }
  -- Step 2: category equivalence of sites `E : (Spec R).Opens ≌ AsSmall.{u + 1} T.Opens`.
  let G₀ : (Spec R).Opens ⥤ T.Opens :=
    { obj := eOpens
      map := fun h => homOfLE (eOpens.monotone h.le)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let H₀ : T.Opens ⥤ (Spec R).Opens :=
    { obj := eOpens.symm
      map := fun h => homOfLE (eOpens.symm.monotone h.le)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let E₀ : (Spec R).Opens ≌ T.Opens :=
    CategoryTheory.Equivalence.mk G₀ H₀
      (NatIso.ofComponents (fun U => eqToIso (by simp [G₀, H₀])) (by intros; rfl))
      (NatIso.ofComponents (fun V => eqToIso (by simp [G₀, H₀])) (by intros; rfl))
  let E : (Spec R).Opens ≌ AsSmall.{u + 1} T.Opens := E₀.trans AsSmall.equiv
  -- Step 3: site equivalence (`IsDenseSubsite`) and ring sheaf isomorphism.
  let JSpec := Opens.grothendieckTopology (Spec R)
  let JLift := AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology T)
  have hCoverDenseInv : (AsSmall.equiv.inverse : AsSmall.{u + 1} T.Opens ⥤ T.Opens).IsCoverDense
      (Opens.grothendieckTopology T) := by
    refine ⟨fun Y => (Opens.grothendieckTopology T).covering_of_eq_top ?_⟩
    ext Z g
    simp only [Sieve.top_apply, iff_true]
    exact ⟨AsSmall.equiv.functor.obj Y, g, 𝟙 _, Subsingleton.elim _ _⟩
  let : (AsSmall.equiv.inverse : AsSmall.{u + 1} T.Opens ⥤ T.Opens).IsCoverDense
      (Opens.grothendieckTopology T) := hCoverDenseInv
  have hCocontE : E.functor.IsCocontinuous JSpec JLift := by
    refine ⟨fun {U} S hS => ?_⟩
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense] at hS
    intro x hx
    have hE_eq : AsSmall.equiv.inverse.obj (E.functor.obj U) = eOpens U := rfl
    have hx' : eTop.symm x ∈ AsSmall.equiv.inverse.obj (E.functor.obj U) := by
      rw [hE_eq]; exact show eTop (eTop.symm x) ∈ U by simpa using hx
    obtain ⟨V, f, hf, hxV⟩ := hS (eTop.symm x) hx'
    have hle : eOpens.symm V ≤ U := by
      calc eOpens.symm V ≤ eOpens.symm (eOpens U) := eOpens.symm.monotone (hE_eq ▸ f.le)
        _ = U := eOpens.symm_apply_apply U
    refine ⟨eOpens.symm V, homOfLE hle, ?_, show eTop.symm x ∈ V from hxV⟩
    rcases hf with ⟨W, g, h, hg, hgh⟩
    let l : E.functor.obj (eOpens.symm V) ⟶ W :=
      AsSmall.equiv.functor.map (homOfLE (by
        change eOpens (eOpens.symm V) ≤ AsSmall.equiv.inverse.obj W
        rw [eOpens.apply_symm_apply]
        exact h.le))
    have hfac : E.functor.map (homOfLE hle) = l ≫ g :=
      E.inverse.map_injective (Subsingleton.elim _ _)
    change S.arrows (E.functor.map (homOfLE hle))
    rw [hfac]
    exact S.downward_closed hg l
  have hCocontInv : E.inverse.IsCocontinuous JLift JSpec := by
    refine ⟨fun {V} S hS => ?_⟩
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    intro x hx
    have hE_eq : E.inverse.obj V = eOpens.symm (AsSmall.equiv.inverse.obj V) := rfl
    have hx' : eTop x ∈ E.inverse.obj V := by
      rw [hE_eq]; exact show eTop.symm (eTop x) ∈ AsSmall.equiv.inverse.obj V by simpa using hx
    obtain ⟨W, f, hf, hxW⟩ := hS (eTop x) hx'
    have hle : eOpens W ≤ AsSmall.equiv.inverse.obj V := by
      calc eOpens W ≤ eOpens (eOpens.symm (AsSmall.equiv.inverse.obj V)) :=
            eOpens.monotone (hE_eq ▸ f.le)
        _ = AsSmall.equiv.inverse.obj V := eOpens.apply_symm_apply _
    refine ⟨eOpens W, homOfLE hle, ?_, show eTop x ∈ W from hxW⟩
    refine ⟨AsSmall.equiv.functor.obj (eOpens W),
      AsSmall.equiv.functor.map (homOfLE hle), 𝟙 _, ?_, Subsingleton.elim _ _⟩
    let eqW : E.inverse.obj (AsSmall.equiv.functor.obj (eOpens W)) ⟶ W :=
      homOfLE (by change eOpens.symm (eOpens W) ≤ W; rw [eOpens.symm_apply_apply])
    exact S.downward_closed hf eqW
  let : E.functor.IsCocontinuous JSpec JLift := hCocontE
  let : E.inverse.IsCocontinuous JLift JSpec := hCocontInv
  have hDenseE : E.functor.IsDenseSubsite JSpec JLift :=
    E.isDenseSubsite_functor_of_isCocontinuous JSpec JLift
  let : E.functor.IsDenseSubsite JSpec JLift := hDenseE
  let : E.functor.IsContinuous JSpec JLift := inferInstance
  let : E.inverse.IsContinuous JLift JSpec :=
    E.toAdjunction.isContinuous_of_isCocontinuous JSpec JLift
  let φ : (Spec R).ringCatSheaf ≅
      (E.functor.sheafPushforwardContinuous RingCat.{u + 1} JSpec JLift).obj
        (ringCatSheaf A) :=
    ObjectProperty.isoMk _ <| NatIso.ofComponents
      (fun U =>
        let e1 : ((Spec R).ringCatSheaf.obj.obj U) ≃+*
            ((Spec.structureSheaf R₀).obj.obj (op (eOpens₁ U.unop))) :=
          specULiftRingEquiv eR U.unop
        let e2 : ((Spec.structureSheaf R₀).obj.obj (op (eOpens₁ U.unop))) ≃+*
            ((T.sheaf.obj.obj (op (eOpens U.unop)))) :=
          (asIso (T.isoSpec.hom.app (eOpens₁ U.unop))).commRingCatIsoToRingEquiv
        (e1.trans (e2.trans ULift.ringEquiv.symm)).toRingCatIso)
      (by
        intro U V f
        ext s
        apply ULift.ext
        have hnat_spec :
            specULiftRingEquiv eR V.unop (((Spec R).ringCatSheaf.obj.map f) s) =
              ((Spec.structureSheaf R₀).obj.map (homOfLE (eOpens₁.monotone f.unop.le)).op)
                (specULiftRingEquiv eR U.unop s) := by
          apply Subtype.ext; funext p
          dsimp [specULiftRingEquiv]
          rfl
        have hnat_iso := congrArg (fun g => g.hom (specULiftRingEquiv eR U.unop s))
          (T.isoSpec.hom.naturality (homOfLE (eOpens₁.monotone f.unop.le)).op)
        exact congrArg (T.isoSpec.hom.app (eOpens₁ V.unop)).hom hnat_spec |>.trans hnat_iso)
  -- Step 4: equivalence `E_mod : SheafOfModules (ringCatSheaf A) ≌ (Spec R).Modules`
  -- and quasi-coherence of `M' = E_mod.functor.obj M`.
  let adjE := E.toAdjunction
  let shAdjE := adjE.sheafPushforwardContinuous (E := RingCat.{u + 1}) JSpec JLift
  let ψ : ringCatSheaf A ⟶
      (E.inverse.sheafPushforwardContinuous RingCat.{u + 1} JLift JSpec).obj
        (Spec R).ringCatSheaf :=
    shAdjE.unit.app (ringCatSheaf A) ≫
      (E.inverse.sheafPushforwardContinuous RingCat.{u + 1} JLift JSpec).map φ.inv
  have H₁ : Functor.whiskerRight (NatTrans.op E.counit) (ringCatSheaf A).obj =
      ψ.hom ≫ E.inverse.op.whiskerLeft φ.hom.hom := by
    ext U' : 2
    simp only [Functor.whiskerRight_app, NatTrans.op_app, NatTrans.comp_app,
      Functor.whiskerLeft_app, ψ, shAdjE, adjE]
    have hinv : φ.inv.hom.app (op (E.inverse.obj U'.unop)) ≫
        φ.hom.hom.app (op (E.inverse.obj U'.unop)) = 𝟙 _ :=
      congrArg (fun k => k.hom.app (op (E.inverse.obj U'.unop))) φ.inv_hom_id
    change (ringCatSheaf A).obj.map (E.counit.app U'.unop).op =
      (ringCatSheaf A).obj.map (E.counit.app U'.unop).op ≫
        φ.inv.hom.app (op (E.inverse.obj U'.unop)) ≫
        φ.hom.hom.app (op (E.inverse.obj U'.unop))
    erw [hinv, Category.comp_id]
  have H₂ : φ.hom.hom ≫ E.functor.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op E.unit) (Spec R).ringCatSheaf.obj =
      𝟙 (Spec R).ringCatSheaf.obj := by
    ext U' : 2
    have hn : (φ.inv.hom.app (op (E.inverse.obj (E.functor.obj U'.unop)))) ≫
        (Spec R).ringCatSheaf.obj.map (E.unit.app U'.unop).op =
        (ringCatSheaf A).obj.map (E.functor.map (E.unit.app U'.unop)).op ≫
          φ.inv.hom.app U' :=
      (φ.inv.hom.naturality (E.unit.app U'.unop).op).symm
    have htri : E.functor.map (E.unit.app U'.unop) ≫
        adjE.counit.app (E.functor.obj U'.unop) = 𝟙 _ :=
      adjE.left_triangle_components _
    dsimp only [Functor.id_obj] at htri
    change φ.hom.hom.app U' ≫
        ((ringCatSheaf A).obj.map (adjE.counit.app (E.functor.obj U'.unop)).op ≫
          φ.inv.hom.app (op (E.inverse.obj (E.functor.obj U'.unop)))) ≫
        (Spec R).ringCatSheaf.obj.map (E.unit.app U'.unop).op = 𝟙 _
    have hid : (ringCatSheaf A).obj.map
        (E.functor.map (E.unit.app U'.unop) ≫
          adjE.counit.app (E.functor.obj U'.unop)).op =
        𝟙 ((ringCatSheaf A).obj.obj (op (E.functor.obj U'.unop))) := by
      rw [htri]
      exact (ringCatSheaf A).obj.map_id (op (E.functor.obj U'.unop))
    rw [Category.assoc, hn, ← Category.assoc ((ringCatSheaf A).obj.map _),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
    erw [hid, Category.id_comp]
    exact congrArg (fun m => m.hom.app U') φ.hom_inv_id
  let E_mod : SheafOfModules.{u + 1} (ringCatSheaf A) ≌ (Spec R).Modules :=
    SheafOfModules.pushforwardPushforwardEquivalence.{u + 1} E φ.hom ψ H₁ H₂
  let ηUnit : (SheafOfModules.pushforward.{u + 1} φ.hom).obj (SheafOfModules.unit (ringCatSheaf A)) ≅
      SheafOfModules.unit (Spec R).ringCatSheaf :=
    { hom :=
        { val :=
            { app := fun U => ModuleCat.homMk ((forget₂ RingCat AddCommGrpCat).map (φ.inv.hom.app U))
                (fun r => by
                  apply ConcreteCategory.hom_ext
                  intro (m : ((E.functor.sheafPushforwardContinuous RingCat.{u + 1} JSpec JLift).obj
                    (ringCatSheaf A)).obj.obj U)
                  change r * (φ.inv.hom.app U).hom m =
                    (φ.inv.hom.app U).hom ((φ.hom.hom.app U).hom r * m)
                  rw [map_mul]
                  have hlr : (φ.inv.hom.app U).hom ((φ.hom.hom.app U).hom r) = r :=
                    ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app U) φ.hom_inv_id) r
                  rw [hlr])
              naturality := fun {U V} g => by
                apply ConcreteCategory.hom_ext
                intro (m : ((E.functor.sheafPushforwardContinuous RingCat.{u + 1} JSpec JLift).obj
                  (ringCatSheaf A)).obj.obj U)
                exact ConcreteCategory.congr_hom (φ.inv.hom.naturality g) m } }
      inv := SheafOfModules.unitToPushforwardObjUnit φ.hom
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ConcreteCategory.hom_ext
        intro (m : ((E.functor.sheafPushforwardContinuous RingCat.{u + 1} JSpec JLift).obj
          (ringCatSheaf A)).obj.obj U)
        exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app U) φ.inv_hom_id) m
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ConcreteCategory.hom_ext
        intro (m : (Spec R).ringCatSheaf.obj.obj U)
        exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app U) φ.hom_inv_id) m }
  let M' : (Spec R).Modules := (SheafOfModules.pushforward.{u + 1} φ.hom).obj M
  have hM' : M'.IsQuasicoherent := by
    have : M.IsQuasicoherent := hM
    let : E.functor.IsLeftAdjoint := E.toAdjunction.isLeftAdjoint
    let : IsIso φ.hom := inferInstance
    let : ∀ (X : (Spec R).Opens),
        (Over.post E.functor).IsContinuous (JSpec.over X) (JLift.over (E.functor.obj X)) :=
      fun X => Stacks.CategoryTheory.Functor.isContinuous_overPost JSpec JLift E.functor X
    let : HasPullbacks (Spec R).Opens :=
      (Stacks.Topology.opens_hasPullbacks_and_hasTerminal (TopCat.of (Spec R))).1
    let : HasPullbacks (AsSmall.{u + 1} T.Opens) :=
      Adjunction.hasLimitsOfShape_of_equivalence E.inverse
    let : ∀ X : (Spec R).Opens, HasSheafify (JSpec.over X) AddCommGrpCat.{u + 1} :=
      fun X => Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} (JSpec.over X)
    let : ∀ X : (Spec R).Opens, (JSpec.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
      fun X => Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} (JSpec.over X)
    let : ∀ X : AsSmall.{u + 1} T.Opens, HasSheafify (JLift.over X) AddCommGrpCat.{u + 1} :=
      fun X => Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} (JLift.over X)
    let : ∀ X : AsSmall.{u + 1} T.Opens,
        (JLift.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
      fun X => Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} (JLift.over X)
    exact SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint.{u + 1}
      E.functor φ.hom ηUnit
  -- Step 5: identify `M' ≅ tilde X` and construct a free presentation of `X` in `ModuleCat R`.
  have : M'.IsQuasicoherent := hM'
  let X : ModuleCat.{u + 1} R := moduleSpecΓFunctor.obj M'
  let eM' : (tilde.functor R).obj X ≅ M' := asIso M'.fromTildeΓ
  let M₀ : ModuleCat.{u + 1} R := ModuleCat.of R R
  let toSpan : ∀ {Y : ModuleCat.{u + 1} R} (y : Y), M₀ ⟶ Y :=
    fun {Y} y => ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
  have htoSpan_one : ∀ {Y : ModuleCat.{u + 1} R} (y : Y), toSpan y (1 : R) = y := by
    intro Y y
    change (LinearMap.toSpanSingleton R Y y) (1 : R) = y
    simp
  have hepiSpan : ∀ (Y : ModuleCat.{u + 1} R),
      Epi (Sigma.desc (fun y : Y => toSpan y) : (∐ fun _ : Y => M₀) ⟶ Y) := by
    intro Y
    rw [ModuleCat.epi_iff_surjective]
    intro y
    refine ⟨Sigma.ι (fun _ : Y => M₀) y (1 : R), ?_⟩
    have hι := Sigma.ι_comp_desc (fun y : Y => toSpan y) y
    have h1 : (Sigma.desc (fun y : Y => toSpan y)) (Sigma.ι (fun _ : Y => M₀) y (1 : R)) =
        toSpan y (1 : R) := by
      rw [← ModuleCat.comp_apply]
      exact congrArg (fun g : M₀ ⟶ Y => g (1 : R)) hι
    exact h1.trans (htoSpan_one y)
  let J : Type (u + 1) := X
  let freeJ : ModuleCat.{u + 1} R := ∐ fun _ : J => M₀
  let p0 : freeJ ⟶ X := Sigma.desc (fun x : J => toSpan x)
  have hp0 : Epi p0 := hepiSpan X
  let K : ModuleCat.{u + 1} R := kernel p0
  let I : Type (u + 1) := K
  let freeI : ModuleCat.{u + 1} R := ∐ fun _ : I => M₀
  let q0 : freeI ⟶ K := Sigma.desc (fun k : I => toSpan k)
  have hq0 : Epi q0 := hepiSpan K
  let f0 : freeI ⟶ freeJ := q0 ≫ kernel.ι p0
  have hf0p0 : f0 ≫ p0 = 0 := by simp [f0]
  have hcok_ker : IsColimit (CokernelCofork.ofπ p0 (kernel.condition p0)) :=
    Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p0) (kernel.condition p0))
      (kernelIsKernel p0)
  have hcok0 : IsColimit (CokernelCofork.ofπ p0 hf0p0) := by
    refine CokernelCofork.IsColimit.ofπ' p0 hf0p0 (fun {W} k hk => ?_)
    have hk' : kernel.ι p0 ≫ k = 0 := by
      rw [← cancel_epi q0, comp_zero]
      simpa [f0, Category.assoc] using hk
    exact ⟨hcok_ker.desc (CokernelCofork.ofπ k hk'),
      hcok_ker.fac (CokernelCofork.ofπ k hk') WalkingParallelPair.one⟩
  -- Step 6: transport along `F := tilde.functor R ⋙ E_mod.inverse`.
  let F : ModuleCat.{u + 1} R ⥤ SheafOfModules.{u + 1} (ringCatSheaf A) :=
    tilde.functor R ⋙ E_mod.inverse
  have : F.IsLeftAdjoint := (tilde.adjunction.comp E_mod.symm.toAdjunction).isLeftAdjoint
  have : PreservesColimitsOfSize.{u + 1, u + 1} F := inferInstance
  let eUnitInv : F.obj M₀ ≅ SheafOfModules.unit (ringCatSheaf A) :=
    E_mod.inverse.mapIso (tildeSelf ≪≫ ηUnit.symm) ≪≫
      E_mod.unitIso.symm.app (SheafOfModules.unit (ringCatSheaf A))
  let eI : F.obj freeI ≅ ∐ fun _ : I => SheafOfModules.unit (ringCatSheaf A) :=
    PreservesCoproduct.iso F (fun _ : I => M₀) ≪≫ Sigma.mapIso (fun _ => eUnitInv)
  let eJ : F.obj freeJ ≅ ∐ fun _ : J => SheafOfModules.unit (ringCatSheaf A) :=
    PreservesCoproduct.iso F (fun _ : J => M₀) ≪≫ Sigma.mapIso (fun _ => eUnitInv)
  let eM : F.obj X ≅ M :=
    E_mod.inverse.mapIso eM' ≪≫ E_mod.unitIso.symm.app M
  let f : (∐ fun _ : I => SheafOfModules.unit (ringCatSheaf A)) ⟶
      (∐ fun _ : J => SheafOfModules.unit (ringCatSheaf A)) :=
    eI.inv ≫ F.map f0 ≫ eJ.hom
  let p : (∐ fun _ : J => SheafOfModules.unit (ringCatSheaf A)) ⟶ M :=
    eJ.inv ≫ F.map p0 ≫ eM.hom
  have hfp : f ≫ p = 0 := by
    have h0 : F.map f0 ≫ F.map p0 = 0 := by
      rw [← F.map_comp, hf0p0]
      exact F.map_zero _ _
    simp only [f, p, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h0, zero_comp, comp_zero]
  -- (1) Cokernel in `SheafOfModules (ringCatSheaf A)`.
  have hcokF : IsColimit (CokernelCofork.ofπ (f := F.map f0) (F.map p0)
      (by rw [← F.map_comp, hf0p0]; exact F.map_zero _ _)) :=
    CokernelCofork.mapIsColimit (CokernelCofork.ofπ p0 hf0p0) hcok0 F
  have hcok : IsColimit (CokernelCofork.ofπ p hfp) := by
    refine IsColimit.equivOfNatIsoOfIso
      (parallelPairIsoMk eI eJ (by simp [f]) (by simp)) _ _ ?_ hcokF
    exact Cocone.ext eM (by
      rintro (_ | _)
      · simp [f, p, Category.assoc]
      · simp [p])
  -- Natural isomorphism `ΓZar ≅ E_mod.functor ⋙ moduleSpecΓFunctor ⋙ forget₂ (ModuleCat R) AddCommGrpCat`.
  let U_add : ModuleCat.{u + 1} R ⥤ AddCommGrpCat.{u + 1} :=
    forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}
  let isoΓ : ΓZar ≅ E_mod.functor ⋙ moduleSpecΓFunctor ⋙ U_add :=
    NatIso.ofComponents (fun N => Iso.refl _) (fun {N₁ N₂} g => by ext x; rfl)
  -- Natural isomorphism `F ⋙ ΓZar ≅ U_add`.
  let isoFΓ : F ⋙ ΓZar ≅ U_add :=
    Functor.isoWhiskerLeft F isoΓ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.associator (tilde.functor R) E_mod.inverse E_mod.functor) ≪≫
        Functor.isoWhiskerLeft (tilde.functor R) E_mod.counitIso ≪≫
        Functor.rightUnitor (tilde.functor R))
      (moduleSpecΓFunctor ⋙ U_add) ≪≫
    (Functor.associator (tilde.functor R) moduleSpecΓFunctor U_add).symm ≪≫
    Functor.isoWhiskerRight tilde.toTildeΓNatIso.symm U_add ≪≫
    Functor.leftUnitor U_add
  -- (2) Cokernel after applying `ΓZar`.
  have : PreservesColimitsOfSize.{u + 1, u + 1} U_add :=
    ModuleCat.forget₂PreservesColimitsOfSize.{u + 1, u + 1, u + 1, u + 1} R
  have hcokU : IsColimit (CokernelCofork.ofπ (f := U_add.map f0) (U_add.map p0)
      (by rw [← U_add.map_comp, hf0p0]; exact U_add.map_zero _ _)) :=
    CokernelCofork.mapIsColimit (CokernelCofork.ofπ p0 hf0p0) hcok0 U_add
  have hcokΓ : IsColimit (CokernelCofork.ofπ (f := ΓZar.map f) (ΓZar.map p)
      (by
        rw [← ΓZar.map_comp, hfp]
        exact Functor.map_zero
          (forget₂ (ModuleCat.{u + 1} ((ringCatSheaf A).obj.obj (op (AsSmall.equiv.functor.obj (⊤ : T.Opens)))))
            AddCommGrpCat.{u + 1}) _ _)) := by
    let αI : U_add.obj freeI ≅ ΓZar.obj (∐ fun _ : I => SheafOfModules.unit (ringCatSheaf A)) :=
      isoFΓ.symm.app freeI ≪≫ ΓZar.mapIso eI
    let αJ : U_add.obj freeJ ≅ ΓZar.obj (∐ fun _ : J => SheafOfModules.unit (ringCatSheaf A)) :=
      isoFΓ.symm.app freeJ ≪≫ ΓZar.mapIso eJ
    let αM : U_add.obj X ≅ ΓZar.obj M :=
      isoFΓ.symm.app X ≪≫ ΓZar.mapIso eM
    have hf_comm : U_add.map f0 ≫ αJ.hom = αI.hom ≫ ΓZar.map f := by
      change U_add.map f0 ≫ isoFΓ.inv.app freeJ ≫ ΓZar.map eJ.hom =
        (isoFΓ.inv.app freeI ≫ ΓZar.map eI.hom) ≫ ΓZar.map f
      have hnat : U_add.map f0 ≫ isoFΓ.inv.app freeJ =
          isoFΓ.inv.app freeI ≫ ΓZar.map (F.map f0) := isoFΓ.inv.naturality f0
      rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
      congr 1
      dsimp only [f]
      rw [← ΓZar.map_comp, ← ΓZar.map_comp, ← Category.assoc, eI.hom_inv_id, Category.id_comp]
    have hp_comm : U_add.map p0 ≫ αM.hom = αJ.hom ≫ ΓZar.map p := by
      change U_add.map p0 ≫ isoFΓ.inv.app X ≫ ΓZar.map eM.hom =
        (isoFΓ.inv.app freeJ ≫ ΓZar.map eJ.hom) ≫ ΓZar.map p
      have hnat : U_add.map p0 ≫ isoFΓ.inv.app X =
          isoFΓ.inv.app freeJ ≫ ΓZar.map (F.map p0) := isoFΓ.inv.naturality p0
      rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
      congr 1
      dsimp only [p]
      rw [← ΓZar.map_comp, ← ΓZar.map_comp, ← Category.assoc, eJ.hom_inv_id, Category.id_comp]
    refine IsColimit.equivOfNatIsoOfIso
      (parallelPairIsoMk αI αJ hf_comm (by simp)) _ _ ?_ hcokU
    exact Cocone.ext αM (by
      rintro (_ | _)
      · simp
        rw [hp_comm, ← Category.assoc (U_add.map f0), hf_comm, Category.assoc,
          ← Category.assoc αI.inv, αI.inv_hom_id, Category.id_comp]
      · change (αJ.inv ≫ U_add.map p0) ≫ αM.hom = ΓZar.map p
        rw [Category.assoc]
        exact (Iso.inv_comp_eq αJ).mpr hp_comm)
  -- (3) Coproduct preservation at `I` and `J` after applying `ΓZar`.
  have hcoprod : ∀ (K : Type (u + 1)),
      Nonempty (IsColimit (Cofan.mk
        (ΓZar.obj (∐ fun _ : K => SheafOfModules.unit (ringCatSheaf A)))
        (fun k => ΓZar.map (Sigma.ι (fun _ : K => SheafOfModules.unit (ringCatSheaf A)) k)))) := by
    intro K
    let freeK : ModuleCat.{u + 1} R := ∐ fun _ : K => M₀
    let eK : F.obj freeK ≅ ∐ fun _ : K => SheafOfModules.unit (ringCatSheaf A) :=
      PreservesCoproduct.iso F (fun _ : K => M₀) ≪≫ Sigma.mapIso (fun _ => eUnitInv)
    let hU : IsColimit (U_add.mapCocone (Cofan.mk freeK (fun k => Sigma.ι (fun _ : K => M₀) k))) :=
      isColimitOfPreserves U_add (coproductIsCoproduct (fun _ : K => M₀))
    let αK : U_add.obj freeK ≅ ΓZar.obj (∐ fun _ : K => SheafOfModules.unit (ringCatSheaf A)) :=
      isoFΓ.symm.app freeK ≪≫ ΓZar.mapIso eK
    let α0 : U_add.obj M₀ ≅ ΓZar.obj (SheafOfModules.unit (ringCatSheaf A)) :=
      isoFΓ.symm.app M₀ ≪≫ ΓZar.mapIso eUnitInv
    refine ⟨IsColimit.equivOfNatIsoOfIso
      (Discrete.natIso (fun _ => α0)) _ _ ?_ hU⟩
    refine Cocone.ext αK (fun ⟨k⟩ => ?_)
    change (α0.inv ≫ U_add.map (Sigma.ι (fun _ : K => M₀) k)) ≫ αK.hom =
      ΓZar.map (Sigma.ι (fun _ : K => SheafOfModules.unit (ringCatSheaf A)) k)
    rw [Category.assoc]
    refine (Iso.inv_comp_eq α0).mpr ?_
    change U_add.map (Sigma.ι (fun _ : K => M₀) k) ≫ isoFΓ.inv.app freeK ≫ ΓZar.map eK.hom =
      (isoFΓ.inv.app M₀ ≫ ΓZar.map eUnitInv.hom) ≫
        ΓZar.map (Sigma.ι (fun _ : K => SheafOfModules.unit (ringCatSheaf A)) k)
    have hnat : U_add.map (Sigma.ι (fun _ : K => M₀) k) ≫ isoFΓ.inv.app freeK =
        isoFΓ.inv.app M₀ ≫ ΓZar.map (F.map (Sigma.ι (fun _ : K => M₀) k)) :=
      isoFΓ.inv.naturality (Sigma.ι (fun _ : K => M₀) k)
    have hιF : F.map (Sigma.ι (fun _ : K => M₀) k) ≫ (PreservesCoproduct.iso F (fun _ : K => M₀)).hom =
        Sigma.ι (fun _ : K => F.obj M₀) k :=
      ((Iso.comp_inv_eq (PreservesCoproduct.iso F (fun _ : K => M₀))).mp
        (by simp [PreservesCoproduct.iso_inv, sigmaComparison])).symm
    have hιS : Sigma.ι (fun _ : K => F.obj M₀) k ≫ (Sigma.mapIso (fun _ : K => eUnitInv)).hom =
        eUnitInv.hom ≫ Sigma.ι (fun _ : K => SheafOfModules.unit (ringCatSheaf A)) k := by
      simp [Sigma.mapIso]
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
    congr 1
    dsimp only [eK, Iso.trans_hom]
    rw [← ΓZar.map_comp, ← ΓZar.map_comp, ← Category.assoc, hιF, hιS]
  exact ⟨I, J, f, p, hfp, ⟨hcok⟩, ⟨hcokΓ⟩, hcoprod I, hcoprod J⟩

end HodgeAtoms.SchemeEtaleZariski
