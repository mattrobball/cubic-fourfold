module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.locally_constant_power
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme.api
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.OfSpecZ
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Isogeny
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties

public noncomputable section

open AlgebraicGeometry CategoryTheory WithConv
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace HodgeAtoms

/-- The homomorphism of diagonalizable groups induced by the `n`-th power on characters is the
`n`-th power. -/
theorem groupSchemeMap_hom_eq_pow (R : Type u) [CommRing R] (G : TauCeti.FGCommGrpCat.{u})
    (f : G ⟶ G) (n : ℕ) (hf : ∀ g : G, f.hom.hom g = g ^ n) :
    (TauCeti.DiagonalizableGroup.groupSchemeMap R f).hom.hom =
      (𝟙 (TauCeti.DiagonalizableGroup.groupScheme R G).X) ^ n := by
  let v := (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R)
    (A := MonoidAlgebra R G) G).symm (toConv (AlgHom.id R (MonoidAlgebra R G)))
  have hv : IsIso v.left := by
    have h : v.left = Spec.map (CommRingCat.ofHom (AlgHom.id R (MonoidAlgebra R G)).toRingHom) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R G).symm :=
      TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left G _
    have h' : CommRingCat.ofHom (AlgHom.id R (MonoidAlgebra R G)).toRingHom = 𝟙 _ := rfl
    rw [h, h', Spec.map_id, Category.id_comp]
    exact (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left R G).symm).isIso_hom
  have : Epi v := Over.epi_of_epi_left v
  have key : v ≫ (TauCeti.DiagonalizableGroup.groupSchemeMap R f).hom.hom = v ^ n := by
    apply (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := R)
      (A := MonoidAlgebra R G) G).injective
    rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap, map_pow]
    refine MonoidHom.ext fun g => ?_
    rw [MonoidHom.comp_apply, hf, map_pow, MonoidHom.pow_apply]
  rw [← cancel_epi v, MonObj.comp_pow, Category.comp_id]
  exact key

/-- A split torus is commutative. -/
theorem IsSplitTorusOver.isCommMonObj {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) : IsCommMonObj T.X := by
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let e' := e ≪≫ eqToIso (splitTorusOver_def S I)
  have : IsCommMonObj ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
      (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) I)).X :=
    TauCeti.GroupScheme.isCommMonObj_ofSpecZ S _
  refine (isCommMonObj_iff_isMulCommutative _).2 fun Y => ⟨⟨fun a b => ?_⟩⟩
  have : Mono e'.hom.hom.hom :=
    inferInstanceAs (Mono ((Grp.forget _).mapIso e').hom)
  rw [← cancel_mono e'.hom.hom.hom, MonObj.mul_comp, MonObj.mul_comp, mul_comm]

/-- A split torus is locally of finite presentation over its base. -/
theorem IsSplitTorusOver.locallyOfFinitePresentation {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) : LocallyOfFinitePresentation T.X.hom := by
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let e' := (Grp.forget _ ⋙ Over.forget _).mapIso e
  have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso e'.hom)
  rw [← Over.w e.hom.hom.hom]
  infer_instance

/-- On a split torus the `n`-th power, for positive `n`, is finite, flat and surjective. -/
theorem IsSplitTorusOver.finite_flat_surjective_pow {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) {n : ℕ} (hn : 0 < n) :
    IsFinite ((𝟙 T.X) ^ n : T.X ⟶ T.X).left ∧ Flat ((𝟙 T.X) ^ n : T.X ⟶ T.X).left ∧
      Surjective ((𝟙 T.X) ^ n : T.X ⟶ T.X).left := by
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let e' := e ≪≫ eqToIso (splitTorusOver_def S I)
  let F := Over.pullback (specULiftZIsTerminal.from S)
  let G0 := TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) I
  let H := TauCeti.SplitTorus.characterGroup I
  let f : H ⟶ H := TauCeti.FGCommGrpCat.ofHom (powMonoidHom n)
  have hf : ∀ g : H, f.hom.hom g = g ^ n := fun _ => rfl
  have hinj : Function.Injective f.hom.hom := fun a b h =>
    (pow_left_inj (M := Multiplicative (I →₀ ℤ)) hn.ne').1 h
  have : Finite (H ⧸ f.hom.hom.range) := by
    refine CommGroup.finite_of_fg_isMulTorsion _ fun q => ?_
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, hf g⟩
  have h0 : TauCeti.GroupScheme.IsIsogeny
      (TauCeti.DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ) f) :=
    (TauCeti.DiagonalizableGroup.isCentralIsogeny_groupSchemeMap_of_injective_of_finite_quotient
      (ULift.{u} ℤ) f hinj).isIsogeny
  have h1 := h0.baseChange (specULiftZIsTerminal.from S)
  have h2 : (F.mapGrp.map (TauCeti.DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ) f)).hom.hom =
      (𝟙 (F.mapGrp.obj G0).X) ^ n := by
    rw [Functor.mapGrp_map_hom_hom,
      groupSchemeMap_hom_eq_pow (ULift.{u} ℤ) H f n hf]
    change F.map ((𝟙 G0.X) ^ n) = (𝟙 (F.obj G0.X)) ^ n
    rw [← F.map_id]
    exact map_pow (F.homMonoidHom) _ n
  have h3 : ((𝟙 T.X) ^ n : T.X ⟶ T.X) =
      e'.hom.hom.hom ≫ ((𝟙 (F.mapGrp.obj G0).X) ^ n) ≫ e'.inv.hom.hom := by
    have h4 : e'.hom.hom.hom ≫ e'.inv.hom.hom = 𝟙 T.X :=
      congrArg (fun q => q.hom.hom) e'.hom_inv_id
    rw [← Category.assoc, MonObj.comp_pow, Category.comp_id, MonObj.pow_comp, h4]
  have h5 : TauCeti.GroupScheme.IsIsogeny (e'.hom ≫
      F.mapGrp.map (TauCeti.DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ) f) ≫ e'.inv) :=
    (TauCeti.GroupScheme.isIsogeny_of_isIso e'.hom).comp
      (h1.comp (TauCeti.GroupScheme.isIsogeny_of_isIso e'.inv))
  rw [TauCeti.GroupScheme.isIsogeny_iff, Grp.comp_hom_hom, Grp.comp_hom_hom, h2, ← h3] at h5
  exact h5

/-- A positive locally constant power on a split torus is an isogeny. -/
@[blueprint "split_torus_locally_constant_power_isogeny"]
theorem IsSplitTorusOver.isIsogeny_locallyConstantPow {S : Scheme.{u}} {T : Grp (Over S)}
    [IsCommMonObj T.X] (hT : IsSplitTorusOver T) (k : LocallyConstant S ℕ) (hk : ∀ s, 0 < k s) :
    TauCeti.GroupScheme.IsIsogeny (locallyConstantPow T k) := by
  let φ : T.X ⟶ T.X := (locallyConstantPow T k).hom.hom
  let V : {n : ℕ // 0 < n} → S.Opens := fun n =>
    ⟨k ⁻¹' {n.1}, k.isLocallyConstant.isOpen_fiber n.1⟩
  let W : {n : ℕ // 0 < n} → T.X.left.Opens := fun n => T.X.hom ⁻¹ᵁ V n
  have hW : ⨆ n, W n = ⊤ := by
    rw [eq_top_iff]
    exact fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨k (T.X.hom y), hk _⟩, rfl⟩
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat
  have key : ∀ n : {n : ℕ // 0 < n}, IsFinite (φ.left ∣_ W n) ∧ Flat (φ.left ∣_ W n) ∧
      Surjective (φ.left ∣_ W n) := by
    intro n
    let ψ : T.X ⟶ T.X := (𝟙 T.X) ^ n.1
    have hφ : φ.left ⁻¹ᵁ W n = W n := by
      change (φ.left ≫ T.X.hom) ⁻¹ᵁ V n = T.X.hom ⁻¹ᵁ V n
      rw [Over.w]
    have hψ : ψ.left ⁻¹ᵁ W n = W n := by
      change (ψ.left ≫ T.X.hom) ⁻¹ᵁ V n = T.X.hom ⁻¹ᵁ V n
      rw [Over.w]
    have heq : (φ.left ⁻¹ᵁ W n).ι ≫ φ.left = (φ.left ⁻¹ᵁ W n).ι ≫ ψ.left := by
      let U : Over S := Over.mk ((φ.left ⁻¹ᵁ W n).ι ≫ T.X.hom)
      let x : U ⟶ T.X := Over.homMk (φ.left ⁻¹ᵁ W n).ι
      have hU : ∀ u : U.left, k (U.hom u) = n.1 := by
        intro u
        have hu : (u.1 : T.X.left) ∈ W n := hφ.le u.2
        exact hu
      have h : x ≫ φ = x ≫ ψ := by
        rw [show x ≫ φ = x ^ n.1 from comp_locallyConstantPow T k U n.1 hU x,
          show x ≫ ψ = x ^ n.1 by rw [MonObj.comp_pow, Category.comp_id]]
      exact congrArg CommaMorphism.left h
    have hres : φ.left ∣_ W n = (T.X.left.isoOfEq (hφ.trans hψ.symm)).hom ≫ (ψ.left ∣_ W n) := by
      rw [← cancel_mono (W n).ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
        Scheme.isoOfEq_hom_ι_assoc]
      exact heq
    obtain ⟨h1, h2, h3⟩ := hT.finite_flat_surjective_pow n.2
    rw [hres, MorphismProperty.cancel_left_of_respectsIso @IsFinite,
      MorphismProperty.cancel_left_of_respectsIso @Flat,
      MorphismProperty.cancel_left_of_respectsIso @Surjective]
    exact ⟨IsZariskiLocalAtTarget.restrict h1 _, IsZariskiLocalAtTarget.restrict h2 _,
      IsZariskiLocalAtTarget.restrict h3 _⟩
  rw [TauCeti.GroupScheme.isIsogeny_iff]
  exact ⟨(IsZariskiLocalAtTarget.iff_of_iSup_eq_top W hW).2 fun n => (key n).1,
    (IsZariskiLocalAtTarget.iff_of_iSup_eq_top W hW).2 fun n => (key n).2.1,
    (IsZariskiLocalAtTarget.iff_of_iSup_eq_top W hW).2 fun n => (key n).2.2⟩

end HodgeAtoms
