module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.weight_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.relative_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.scaled_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.semi_invariant_generators
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety

/-!
# The points without a limit over the good quotient

Let the rank-one torus act on a normal variety `B` with an affine invariant morphism to `Q`, a
scheme locally of finite type whose functions are the invariant functions. A point of the open set
`U` without a limit at infinity, with values in an algebraically closed field with a valuation ring,
whose image in `Q` extends to the valuation ring, has a translate that extends to a point of `U`. If
`U` is not empty, it maps onto `Q`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- Two morphisms to an affine scheme that agree after composition with `j` are equal, if pullback
of functions along `j` is injective. -/
theorem eq_of_comp_eq_of_injective {T T' S : Scheme} [IsAffine S] (j : T' ⟶ T)
    (hj : Function.Injective j.appTop) {a b : T ⟶ S} (h : j ≫ a = j ≫ b) : a = b := by
  refine ext_of_isAffine ?_
  ext s
  apply hj
  have h1 := congrArg (fun k : T' ⟶ S => k.appTop s) h
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h1

variable {B : Scheme} (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b]
  [LocallyOfFiniteType b] [QuasiCompact b]
  (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
  (Q : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType Q.hom] (q : Over.mk b ⟶ Q)

/-- An invariant morphism to a scheme locally of finite type sends a closed point and its limit to
the same point. -/
theorem OrbitLimits.map_eq_of_limit_of_finiteType
    (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q) (e : Bool) {x y : closedPoints B}
    (h : (OrbitLimits.construction b normal).val.2.2.2.2.2.1 e x y) :
    q.left y.val = q.left x.val := by
  obtain ⟨f, rfl⟩ := h
  let x₀ := (closedPointEquiv b).symm x
  let jN : 𝐆 ⟶ 𝐀 := (OrbitLimits.construction b normal).val.1 e
  let z : 𝟙_ (Over 𝐒) ⟶ 𝐀 := (OrbitLimits.construction b normal).val.2.1
  have hx₀ : x₀.left (IsLocalRing.closedPoint K) = x.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have horb : orbit b x ≫ q = toUnit 𝐆 ≫ x₀ ≫ q := by
    rw [orbit_def, ← Category.id_comp (TauCeti.orbitMap _ _), TauCeti.comp_orbitMap,
      Hom.smul_def, Category.assoc, hinv, lift_snd_assoc, Category.assoc]
  have h1 : jN ≫ f.1 ≫ q = toUnit 𝐆 ≫ x₀ ≫ q := by
    rw [← horb]
    exact congrArg (· ≫ q) f.2
  have hdom : DenseRange jN.left := (OrbitLimits.construction b normal).property.2.2.1 e
  have hx : IsClosed ({q.left x.val} : Set Q.left) :=
    Stacks.AlgebraicGeometry.isClosed_singleton_image_of_locallyOfFiniteType K q.left b Q.hom
      (Over.w q) x.val (mem_closedPoints_iff.mp x.2)
  have hsub : Subsingleton (𝟙_ (Over 𝐒)).left := inferInstanceAs (Subsingleton (Spec (.of K)))
  have h2 : ∀ g : (𝐆).left, (f.1 ≫ q).left (jN.left g) = q.left x.val := by
    intro g
    have h3 := congrArg (fun k : 𝐆 ⟶ Q => k.left g) h1
    refine h3.trans ?_
    change q.left (x₀.left ((toUnit 𝐆).left g)) = _
    rw [← hx₀]
    exact congrArg (fun s => q.left (x₀.left s)) (Subsingleton.elim _ _)
  have h3 : ∀ a : (𝐀).left, (f.1 ≫ q).left a = q.left x.val := by
    intro a
    have h4 : IsClosed ((f.1 ≫ q).left ⁻¹' {q.left x.val}) := hx.preimage (f.1 ≫ q).left.continuous
    have h5 : (f.1 ≫ q).left ⁻¹' {q.left x.val} = Set.univ :=
      hdom.closure_range ▸ h4.closure_subset_iff.mpr (Set.range_subset_iff.mpr h2) |>.antisymm'
        (Set.subset_univ _)
    exact h5.ge (Set.mem_univ a)
  have h4 : (closedPointEquiv b (z ≫ f.1)).val = (z ≫ f.1).left (IsLocalRing.closedPoint K) :=
    closedPointEquiv_val b _
  change q.left (closedPointEquiv b (z ≫ f.1)).val = q.left x.val
  rw [h4]
  exact h3 (z.left (IsLocalRing.closedPoint K))

/-- A point of the open set `U` without a limit at infinity, with values in an algebraically closed
field with a valuation ring, whose image in the affine open `T` of the target extends to the
valuation ring, has a translate that extends to a point of `U` over the given extension. -/
theorem exists_translate_extension_of_no_limit [IsAffineHom q.left]
    (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q)
    (hsec : ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
      ∀ (s : Γ(B, q.left ⁻¹ᵁ O)), SectionsAgree (γ[𝐆, Over.mk b]).left (snd 𝐆 (Over.mk b)).left s →
        ∃ t : Γ(Q.left, O), (q.left.app O) t = s)
    {U : B.Opens} (hU : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 true U)
    (stable : let := action b
      ∀ (u : Kˣ) (y : closedPoints B), y.val ∈ U → (u • y).val ∈ U)
    (T : Q.left.Opens) (hT : IsAffineOpen T)
    {F : Type} [Field F] [IsAlgClosed F] [Algebra K F] (O : ValuationSubring F)
    (φ : (Spec (CommRingCat.of F)).asOver 𝐒 ⟶ Over.mk (U.ι ≫ b))
    (g : Spec (CommRingCat.of O) ⟶ T.toScheme)
    (hg : Spec.map (CommRingCat.ofHom O.subtype) ≫ g ≫ T.ι = φ.left ≫ U.ι ≫ q.left) :
    ∃ (t : (Spec (CommRingCat.of F)).asOver 𝐒 ⟶ 𝔾) (ψ : Spec (CommRingCat.of O) ⟶ U.toScheme),
      ψ ≫ U.ι ≫ q.left = g ≫ T.ι ∧
      let := openAction b U stable
      let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (U.ι ≫ b))
      Spec.map (CommRingCat.ofHom O.subtype) ≫ ψ = (t • φ).left := by
  let j : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of O) :=
    Spec.map (CommRingCat.ofHom O.subtype)
  have hj : Function.Injective j.appTop :=
    appTop_specMap_injective (CommRingCat.ofHom O.subtype) Subtype.val_injective
  let V : B.Opens := q.left ⁻¹ᵁ T
  have hst := stable_preimage_of_invariant b Q q hinv T
  have hV : IsAffineOpen V := hT.preimage q.left
  have hlim : ∀ x y : closedPoints B,
      (OrbitLimits.construction b normal).val.2.2.2.2.2.1 true x y → x.val ∈ V → y.val ∈ V := by
    intro x y hxy hx
    change q.left y.val ∈ T
    rw [OrbitLimits.map_eq_of_limit_of_finiteType b normal Q q hinv true hxy]
    exact hx
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
  let actU := openAction b U stable
  let actU' := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (U.ι ≫ b))
  let actV := openAction b V hst
  let actV' := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (V.ι ≫ b))
  let iU : Over.mk (U.ι ≫ b) ⟶ Over.mk b := Over.homMk U.ι rfl
  let iV : Over.mk (V.ι ≫ b) ⟶ Over.mk b := Over.homMk V.ι rfl
  have hmU := openAction_equivariant b U stable
  have hmV := openAction_equivariant b V hst
  have hiU : IsModHom 𝔾 iU := Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _
  have hiV : IsModHom 𝔾 iV := Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _
  have i₁ : IsAffine (Over.mk (V.ι ≫ b)).left := hV
  have i₂ : LocallyOfFiniteType (Over.mk (V.ι ≫ b)).hom :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ b))
  have i₃ : IsAffine T.toScheme := hT
  -- the point in the preimage of `T`
  have hrange : Set.range (φ.left ≫ U.ι) ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change q.left ((φ.left ≫ U.ι) z) ∈ T
    have h1 := congrArg (fun k : Spec (CommRingCat.of F) ⟶ Q.left => k z) hg
    have h2 : q.left ((φ.left ≫ U.ι) z) = T.ι (g (j z)) := h1.symm
    rw [h2]
    exact (g (j z)).2
  let φ₀ : Spec (CommRingCat.of F) ⟶ V.toScheme := IsOpenImmersion.lift V.ι (φ.left ≫ U.ι) hrange
  have hφ₀ : φ₀ ≫ V.ι = φ.left ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  let φV : (Spec (CommRingCat.of F)).asOver 𝐒 ⟶ Over.mk (V.ι ≫ b) := Over.homMk φ₀ (by
    change φ₀ ≫ V.ι ≫ b = _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) hφ₀).trans
      ((Category.assoc _ _ _).trans (Over.w φ))))
  have hφV : φV ≫ iV = φ ≫ iU := Over.OverMorphism.ext hφ₀
  have hφg : φ₀ ≫ (q.left ∣_ T) = j ≫ g := by
    rw [← cancel_mono T.ι, Category.assoc, morphismRestrict_ι]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.left) hφ₀).trans
      ((Category.assoc _ _ _).trans (hg.symm.trans (Category.assoc _ _ _).symm)))
  have hKO : ∀ c : K, algebraMap K F c ∈ O := by
    intro c
    let k : CommRingCat.of K ⟶ CommRingCat.of O := Spec.preimage (g ≫ T.ι ≫ Q.hom)
    have h1 : k ≫ CommRingCat.ofHom O.subtype = CommRingCat.ofHom (algebraMap K F) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc g, ← Category.assoc, hg]
      have h2 : q.left ≫ Q.hom = b := Over.w q
      exact (Category.assoc _ _ _).trans ((congrArg (φ.left ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (U.ι ≫ ·) h2))).trans (Over.w φ))
    have h2 := congrArg (fun m : CommRingCat.of K ⟶ CommRingCat.of F => m c) h1
    have h3 : ((k c : O) : F) = algebraMap K F c := h2
    exact h3 ▸ (k c).2
  let ε := (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv
  -- the values of the invariant functions
  have h0 : ∀ a, IsWeightFunction K (Over.mk (V.ι ≫ b)) 0 a →
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom (φV.left.appTop a) ∈ O := by
    intro a ha
    obtain ⟨r, hr⟩ := exists_app_eq_of_weight_zero b Q q hinv hsec T hV hst ha
    have h1 : a = (q.left ∣_ T).appTop (T.topIso.inv r) := by
      rw [morphismRestrict_appTop_topIso_inv, hr]
      exact (ConcreteCategory.congr_hom V.topIso.hom_inv_id a).symm
    have h2 : φV.left.appTop a = j.appTop (g.appTop (T.topIso.inv r)) := by
      have h3 := congrArg (fun k : Spec (CommRingCat.of F) ⟶ T.toScheme =>
        k.appTop (T.topIso.inv r)) hφg
      rw [h1]
      have h4 : φ₀.appTop ((q.left ∣_ T).appTop (T.topIso.inv r)) =
          j.appTop (g.appTop (T.topIso.inv r)) := by
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h3
      exact h4
    rw [h2]
    have h3 := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom O.subtype)) (g.appTop (T.topIso.inv r))
    exact h3 ▸ ((Scheme.ΓSpecIso (CommRingCat.of O)).hom (g.appTop (T.topIso.inv r))).2
  -- a function of positive weight
  let z₀ : Spec (CommRingCat.of F) := IsLocalRing.closedPoint F
  have h1 : ∃ (d : ℤ) (a : Γ(V.toScheme, ⊤)), 0 < d ∧
      IsWeightFunction K (Over.mk (V.ι ≫ b)) d a ∧
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom (φV.left.appTop a) ≠ 0 := by
    have hzU : V.ι (φ₀ z₀) ∈ U := by
      rw [← Scheme.Hom.comp_apply, hφ₀]
      exact (φ.left z₀).2
    obtain ⟨d, a, hd, ha, hza⟩ := exists_isWeightFunction_of_no_limit b normal true hU hV hst hlim
      (φ₀ z₀).2 hzU
    refine ⟨d, a, hd, ha, fun h2 => ?_⟩
    have h3 : φ₀.appTop a = 0 := ε.injective (h2.trans (map_zero ε).symm)
    have h4 : z₀ ∈ φ₀ ⁻¹ᵁ V.toScheme.basicOpen a := hza
    rw [Scheme.preimage_basicOpen] at h4
    have h5 : (Spec (CommRingCat.of F)).basicOpen (φ₀.app ⊤ a) = ⊥ := by
      rw [show φ₀.app ⊤ a = 0 from h3, Scheme.basicOpen_zero]
    rw [h5] at h4
    exact h4
  obtain ⟨t, ψ₀, hψ₀, d, a, hd, ha, hψa⟩ := exists_translate_extension (Over.mk (V.ι ≫ b)) O hKO φV
    h0 h1
  -- the extension lies in `U`
  obtain ⟨-, ha1, ha2⟩ := semiInvariant_of_isWeightFunction b normal true hU hV hst hlim hd ha
  have hψU : Set.range (ψ₀ ≫ V.ι) ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply ha2
    have h2 : z ∈ ψ₀ ⁻¹ᵁ V.toScheme.basicOpen a := by
      have h3 : (Spec (CommRingCat.of O)).basicOpen (ψ₀.app ⊤ a) = ⊤ := by
        have h5 : ψ₀.app ⊤ a = 1 := hψa
        rw [h5]
        exact Scheme.basicOpen_of_isUnit _ isUnit_one
      exact (SetLike.ext_iff.mp ((Scheme.preimage_basicOpen ψ₀ a).trans h3) z).mpr trivial
    rw [← ha1] at h2
    exact h2
  let ψ : Spec (CommRingCat.of O) ⟶ U.toScheme := IsOpenImmersion.lift U.ι (ψ₀ ≫ V.ι) hψU
  have hψ : ψ ≫ U.ι = ψ₀ ≫ V.ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨t, ψ, ?_, ?_⟩
  · let qT : Over.mk (V.ι ≫ b) ⟶ Over.mk (T.ι ≫ Q.hom) := Over.homMk (q.left ∣_ T) (by
      change (q.left ∣_ T) ≫ T.ι ≫ Q.hom = V.ι ≫ b
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      exact congrArg (V.ι ≫ ·) (Over.w q))
    have hqT := restrict_invariant b Q q hinv T hst qT rfl
    have h2 : (t • φV) ≫ qT = φV ≫ qT := by
      rw [Hom.smul_def, Category.assoc, hqT, lift_snd_assoc]
    have h3 : ψ₀ ≫ (q.left ∣_ T) = g := by
      refine eq_of_comp_eq_of_injective j hj ?_
      rw [← Category.assoc, hψ₀, ← hφg]
      exact congrArg Over.Hom.left h2
    rw [← Category.assoc, hψ, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, h3]
  · intro _ _
    have h2 : (t • φV) ≫ iV = (t • φ) ≫ iU := by
      rw [IsModHom.map_smul, IsModHom.map_smul, hφV]
    exact (cancel_mono U.ι).mp ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hψ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.ι) hψ₀).trans
        (congrArg Over.Hom.left h2)))))

/-- If the open set without a limit at infinity is not empty, it maps onto the target. -/
theorem exists_mem_no_limit_over [IsAffineHom q.left]
    (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q)
    (hsec : ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
      ∀ (s : Γ(B, q.left ⁻¹ᵁ O)), SectionsAgree (γ[𝐆, Over.mk b]).left (snd 𝐆 (Over.mk b)).left s →
        ∃ t : Γ(Q.left, O), (q.left.app O) t = s)
    {U : B.Opens} (hU : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 true U)
    (hne : (U : Set B).Nonempty)
    (stable : let := action b
      ∀ (u : Kˣ) (y : closedPoints B), y.val ∈ U → (u • y).val ∈ U) (y : Q.left) :
    ∃ x ∈ U, q.left x = y := by
  obtain ⟨T, hT, hy, -⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Q.left.Opens) from trivial)
  obtain ⟨x, hx⟩ := (relative_quotient_chart b Q q hinv hsec T hT).1 y hy
  let ξ : B := genericPoint B
  have hξU : ξ ∈ U := ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
    (by simpa using hne)
  have hs : q.left ξ ⤳ y := by
    let x' : B := x
    have h1 : q.left ξ ⤳ q.left x' := (genericPoint_specializes x').map q.left.continuous
    have h2 : q.left x' = y := hx
    rwa [h2] at h1
  let F := AlgebraicClosure (B.residueField ξ)
  let r : Q.left.presheaf.stalk y ⟶ CommRingCat.of F :=
    Q.left.presheaf.stalkSpecializes hs ≫ q.left.stalkMap ξ ≫ B.residue ξ ≫
      CommRingCat.ofHom (algebraMap (B.residueField ξ) F)
  obtain ⟨O, hO, hloc⟩ := IsLocalRing.exists_factor_valuationRing r.hom
  let ρ : Q.left.presheaf.stalk y →+* O := r.hom.codRestrict O hO
  have hρ : IsLocalHom ρ := hloc
  let Φ : Spec (CommRingCat.of F) ⟶ B :=
    Spec.map (CommRingCat.ofHom (algebraMap (B.residueField ξ) F)) ≫ B.fromSpecResidueField ξ
  have hΦ : ∀ z, Φ z = ξ := fun z => Scheme.fromSpecResidueField_apply ξ _
  let Φ₀ : Spec (CommRingCat.of F) ⟶ U.toScheme := IsOpenImmersion.lift U.ι Φ (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, hΦ]
    exact hξU)
  have hΦ₀ : Φ₀ ≫ U.ι = Φ := IsOpenImmersion.lift_fac _ _ _
  let : Algebra K F := (Spec.preimage (Φ ≫ b)).hom.toAlgebra
  have halg : Spec.map (CommRingCat.ofHom (algebraMap K F)) = Φ ≫ b := Spec.map_preimage _
  let φ : (Spec (CommRingCat.of F)).asOver 𝐒 ⟶ Over.mk (U.ι ≫ b) := Over.homMk Φ₀ (by
    change Φ₀ ≫ U.ι ≫ b = Spec.map (CommRingCat.ofHom (algebraMap K F))
    rw [halg, ← Category.assoc, hΦ₀])
  let g : Spec (CommRingCat.of O) ⟶ T.toScheme :=
    Spec.map (CommRingCat.ofHom ρ) ≫ T.fromSpecStalkOfMem y hy
  have hgT : g ≫ T.ι = Spec.map (CommRingCat.ofHom ρ) ≫ Q.left.fromSpecStalk y := by
    rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
  have hg : Spec.map (CommRingCat.ofHom O.subtype) ≫ g ≫ T.ι = φ.left ≫ U.ι ≫ q.left := by
    have h1 : CommRingCat.ofHom ρ ≫ CommRingCat.ofHom O.subtype = r := rfl
    change _ = Φ₀ ≫ U.ι ≫ q.left
    rw [hgT, ← Category.assoc, ← Spec.map_comp, h1, ← Category.assoc Φ₀, hΦ₀]
    change _ = (_ ≫ _ ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hs]
    simp only [r, Spec.map_comp, Category.assoc]
    exact (congrArg (· ≫ _) (Spec.map_comp _ _)).trans (Category.assoc _ _ _)
  obtain ⟨-, ψ, hψ, -⟩ := exists_translate_extension_of_no_limit b normal Q q hinv hsec hU stable T
    hT O φ g hg
  let c : Spec (CommRingCat.of O) := IsLocalRing.closedPoint O
  refine ⟨(ψ c).1, (ψ c).2, ?_⟩
  have h1 := congrArg (fun k : Spec (CommRingCat.of O) ⟶ Q.left => k c) (hψ.trans hgT)
  have h2 : Spec.map (CommRingCat.ofHom ρ) c = IsLocalRing.closedPoint (Q.left.presheaf.stalk y) :=
    IsLocalRing.comap_closedPoint ρ
  refine Eq.trans h1 ?_
  change Q.left.fromSpecStalk y (Spec.map (CommRingCat.ofHom ρ) c) = y
  rw [h2, Q.left.fromSpecStalk_closedPoint]

end HodgeAtoms
