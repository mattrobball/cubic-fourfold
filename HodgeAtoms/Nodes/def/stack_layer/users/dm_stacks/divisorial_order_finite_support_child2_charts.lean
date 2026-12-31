module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import TauCeti.RingTheory.OrderOfVanishing
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_rational_pullback_regular_representative
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_regular_rep_integral_nbhd
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Chart pieces realizing every divisorial order

Step of `divisorialOrderFiniteSupport_child2`: a Noetherian etale atlas of the normalization source
gives finitely many integral affine Noetherian pieces with ring maps from the function field of `W`
such that each divisor's order is a scheme order at a codimension-one point of one piece.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Given the data of `divisorialOrder_finite_support` and a Noetherian etale atlas `U0` of
`S = N.source`, there are finitely many integral affine Noetherian schemes `V j` with ring maps
`σ j : κ(W) →+* κ(V j)` such that for each divisor `D` of `S` of dimension `k` there are a piece `j`
and a codimension-one point `x` of `V j` with `ord_D(f) = orderAt x (σ j f)` for every unit `f`
of `κ(W)`. -/
@[blueprint "def.stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_charts"]
theorem divisorialOrderFiniteSupport_child2_charts (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (U0 : Scheme.{u}) (p0 : StackInGroupoids.Hom (schemeStack U0) N.source.X)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
    (hNoeth0 : IsNoetherian U0) :
    ∃ (n : ℕ) (V : Fin n → Scheme.{u}) (hI : ∀ j, IsIntegral (V j))
      (hA : ∀ j, IsAffine (V j)) (hNo : ∀ j, IsNoetherian (V j)),
      letI : ∀ j, IsIntegral (V j) := hI
      letI : ∀ j, IsNoetherian (V j) := hNo
      ∃ σ : ∀ j, substackFunctionField X W →+* (V j).functionField,
        ∀ D : {D : IntegralClosedSubstack N.source //
            D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥},
          ∃ (j : Fin n) (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j)),
            ∀ f : (substackFunctionField X W)ˣ,
              divisorialOrder K X W k hW N D.1 D.2 (Additive.ofMul f) =
                TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt x
                  (Additive.ofMul (Units.map (σ j).toMonoidHom f)) := by
  classical
  let : IsNoetherian U0 := hNoeth0
  let : IsNormalScheme U0 := N.normal U0 p0 hEt0 hSurj0
  have hPieces :
      ∃ (n : ℕ) (A : Fin n → U0.Opens),
        (∀ j, IsIntegral (A j).toScheme) ∧ (∀ j, IsAffine (A j).toScheme) ∧
          ∀ x : U0, ∃ j, x ∈ A j := by
    have hLocal : ∀ x : U0, ∃ U : U0.Opens,
        IsIntegral U.toScheme ∧ IsAffine U.toScheme ∧ x ∈ U := by
      intro x
      obtain ⟨U, hAff, hInt, hx⟩ := chartRegularRep_integralNbhd X W N U0 p0 hEt0 x
      exact ⟨U, hInt, hAff, hx⟩
    choose A hI hA hAcover using hLocal
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set U0))
      (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hAcover x⟩)
    let e := Fintype.equivFin ↥s
    refine ⟨Fintype.card ↥s, fun j => A (e.symm j), fun j => hI (e.symm j),
      fun j => hA (e.symm j), fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨e ⟨y, hy⟩, by simpa using hxy⟩
  obtain ⟨n, A, hI, hA, hcover⟩ := hPieces
  let V : Fin n → Scheme.{u} := fun j => (A j).toScheme
  have hNo : ∀ j, IsNoetherian (V j) := by
    intro j
    let : IsAffine (V j) := hA j
    exact {}
  let : ∀ j, IsIntegral (V j) := hI
  let : ∀ j, IsNoetherian (V j) := hNo
  let : ∀ x : U0, IsDomain (U0.presheaf.stalk x) := IsNormalScheme.isDomain_stalk
  let stalkIso (j : Fin n) (x : V j) :=
    (asIso ((A j).ι.stalkMap x)).commRingCatIsoToRingEquiv
  let toField (j : Fin n) (x : V j) :
      FractionRing (U0.presheaf.stalk ((A j).ι x)) →+* (V j).functionField :=
    IsFractionRing.lift
      (g := (algebraMap ((V j).presheaf.stalk x) (V j).functionField).comp
        (stalkIso j x).toRingHom)
      ((IsFractionRing.injective ((V j).presheaf.stalk x) (V j).functionField).comp
      (stalkIso j x).injective)
  have hToField (j : Fin n) (x : V j) (r : U0.presheaf.stalk ((A j).ι x)) :
      toField j x (algebraMap _ _ r) =
        algebraMap ((V j).presheaf.stalk x) (V j).functionField ((A j).ι.stalkMap x r) :=
    IsFractionRing.lift_algebraMap _ _
  let ρ (x : U0) := chartRationalPullback X W N U0 p0 hEt0 hSurj0 x
  let σ (j : Fin n) : substackFunctionField X W →+* (V j).functionField :=
    ((toField j (genericPoint (V j))).comp (ρ ((A j).ι (genericPoint (V j))))).comp
      N.fieldIso.toRingHom
  have hCompat (j : Fin n) (x : V j) :
      (toField j x).comp (ρ ((A j).ι x)) =
        (toField j (genericPoint (V j))).comp (ρ ((A j).ι (genericPoint (V j)))) := by
    let C := (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1
    let : IsIntegral C := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    let : IsAffine C := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
    let : IsFractionRing Γ(C, ⊤) C.functionField :=
      functionField_isFractionRing_of_isAffineOpen C ⊤ (isAffineOpen_top C)
    apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(C, ⊤))
    ext r
    let η := genericPoint (V j)
    let i := (A j).ι
    obtain ⟨Y, gY, hgY, fY, hfY, g, hg, O, hO, tO, γO, htO, hγO, Ω, hΩaff, hΩint,
      hx, a, b, _, hb, hab⟩ :=
      chartRationalPullback_regularRepresentative X W N U0 p0 hEt0 hSurj0 (i x) r
    -- The representative near x also applies at the generic point of the piece.
    have hgen : η ⤳ x := (genericPoint_spec (V j)).specializes trivial
    have hη : i η ∈ Ω := hgen.mem_open (Ω.isOpen.preimage i.continuous) hx
    let : Nonempty (i ⁻¹ᵁ Ω) := ⟨⟨x, hx⟩⟩
    have hGerm (c : Γ(U0, Ω)) :
        toField j x (algebraMap _ _ (U0.presheaf.germ Ω (i x) hx c)) =
        toField j η (algebraMap _ _ (U0.presheaf.germ Ω (i η) hη c)) := by
      have atPoint (q : V j) (hq : i q ∈ Ω) :
          toField j q (algebraMap _ _ (U0.presheaf.germ Ω (i q) hq c)) =
            (V j).germToFunctionField (i ⁻¹ᵁ Ω) (i.app Ω c) := by
        calc
          _ = algebraMap ((V j).presheaf.stalk q) (V j).functionField
                (i.stalkMap q (U0.presheaf.germ Ω (i q) hq c)) := hToField j q _
          _ = algebraMap ((V j).presheaf.stalk q) (V j).functionField
                ((V j).presheaf.germ (i ⁻¹ᵁ Ω) q hq (i.app Ω c)) :=
              congrArg _ (i.germ_stalkMap_apply Ω q hq c)
          _ = _ := (V j).algebraMap_germ_eq_germToFunctionField hq _
      exact (atPoint x hx).trans (atPoint η hη).symm
    have hbField : toField j x (algebraMap _ _ (U0.presheaf.germ Ω (i x) hx b)) ≠ 0 :=
      (map_ne_zero_iff _ (toField j x).injective).2
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb)
    have hbη : U0.presheaf.germ Ω (i η) hη b ≠ 0 := by
      intro h
      apply hbField
      rw [hGerm b, h, map_zero, map_zero]
    have eqAt (y : U0) := (chartRationalPullback_existsUnique X W N U0 p0 hEt0 hSurj0 y).choose_spec.1
    have hxEq := eqAt (i x) _ Y gY hgY fY hfY g hg O hO tO γO htO hγO Ω hΩaff hΩint
      hx a b hb hab
    have hηEq := eqAt (i η) _ Y gY hgY fY hfY g hg O hO tO γO htO hγO Ω hΩaff hΩint
      hη a b hbη hab
    have h₁ := congrArg (toField j x) hxEq
    have h₂ := congrArg (toField j η) hηEq
    simp only [map_mul] at h₁ h₂
    rw [← hGerm a, ← hGerm b] at h₂
    exact mul_right_cancel₀ hbField (h₁.trans h₂.symm)
  refine ⟨n, V, hI, hA, hNo, σ, ?_⟩
  intro D
  let hIndex := integerDimensionIndex X N.source W D.1 k hW D.2
  have hD : D.1.dimension ≠ ⊥ := by rw [hIndex.2.2]; simp
  obtain ⟨Z, iZ, hClosed, e, he, z, hz⟩ :=
    exists_closed_atlas_genericPoint N.source D.1 hD U0 p0 hEt0 hSurj0
  obtain ⟨j, hj⟩ := hcover (iZ z)
  let y : V j := ⟨iZ z, hj⟩
  let localDVR := chart_local_dvr K X k.toNat W hIndex.2.1 N D.1 hIndex.2.2
    U0 p0 hEt0 hSurj0 Z iZ hClosed e he z hz
  let : IsDiscreteValuationRing (U0.presheaf.stalk ((A j).ι y)) := localDVR.choose_spec
  have hy : Order.coheight y = 1 := by
    have hdim := IsDiscreteValuationRing.ringKrullDim_eq_one (U0.presheaf.stalk ((A j).ι y))
    rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion (x := y) (A j).ι] at hdim
    exact_mod_cast hdim
  refine ⟨j, ⟨y, hy⟩, ?_⟩
  intro f
  have hσ (r : substackFunctionField X W) :
      σ j r = toField j y (ρ ((A j).ι y) (N.fieldIso r)) :=
    (DFunLike.congr_fun (hCompat j y) (N.fieldIso r)).symm
  have hOrd (r : substackFunctionField X W) :
      (intrinsicValuation_existsUnique K X W k hW N D.1 D.2).choose r =
        (V j).ordHom y hy (σ j r) := by
    have hv := (intrinsicValuation_existsUnique K X W k hW N D.1 D.2).choose_spec.1
      U0 p0 hEt0 hSurj0 Z iZ hClosed e he z hz
    rw [hv]
    change Ring.ordFrac (U0.presheaf.stalk ((A j).ι y)) (ρ ((A j).ι y) (N.fieldIso r)) = _
    rw [hσ]
    let : Ring.KrullDimLE 1 ((V j).presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
    exact (TauCeti.Ring.ordFrac_map_of_ringEquiv (stalkIso j y) (toField j y)
      (hToField j y) (ρ ((A j).ι y) (N.fieldIso r))).symm
  have hUnits :
      Units.map (intrinsicValuation_existsUnique K X W k hW N D.1 D.2).choose.toMonoidHom f =
        Units.map ((V j).ordHom y hy).toMonoidHom (Units.map (σ j).toMonoidHom f) := by
    apply Units.ext
    exact hOrd f
  rw [SchemeWeilDivisor.orderAt_apply]
  change _ = (V j).ord (σ j (f : substackFunctionField X W)) y
  have hf : σ j (f : substackFunctionField X W) ≠ 0 :=
    Units.ne_zero (Units.map (σ j).toMonoidHom f)
  rw [Scheme.ord_eq_unzero_ordHom hy hf]
  exact congrArg (fun a : (ℤᵐ⁰)ˣ => (WithZero.unitsWithZeroEquiv a).toAdd) hUnits

end HodgeAtoms.Stack.IntegralSubstack
