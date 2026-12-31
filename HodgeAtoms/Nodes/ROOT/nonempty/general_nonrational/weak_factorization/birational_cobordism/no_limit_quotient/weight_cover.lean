module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.limit_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.quotient_descent
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.GeneratingFamily
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Points without a limit are cut out by functions of nonzero weight

Over an affine stable open that contains the limits of its points, the points without a limit at
an end are covered by the nonvanishing loci of functions whose weight has a fixed sign.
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
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- A function on an open whose restriction to the open subscheme is multiplied by a constant under
an endomorphism of the subscheme is multiplied by that constant under any endomorphism of the
ambient scheme that restricts to it. -/
private theorem appLE_eq_of_restrict {S X : Scheme} (x : X ⟶ S) (O : X.Opens) (t : X ⟶ X)
    (tO : O.toScheme ⟶ O.toScheme) (ht : tO ≫ O.ι = O.ι ≫ t) (hle : O ≤ t ⁻¹ᵁ O) (c : Γ(S, ⊤))
    (h : Γ(X, O)) (hh : tO.appTop (O.topIso.inv h) = (O.ι ≫ x).appTop c * O.topIso.inv h) :
    t.appLE O O hle h = X.presheaf.map (homOfLE le_top).op (x.appTop c) * h := by
  have htop : (⊤ : O.toScheme.Opens) ≤ O.ι ⁻¹ᵁ O := by
    rw [Scheme.Opens.ι_preimage_self]
  have hι := Stacks.AlgebraicGeometry.Scheme.Opens.ι_appLE_top O htop
  apply O.topIso.symm.commRingCatIsoToRingEquiv.injective
  change O.topIso.inv (t.appLE O O hle h) = O.topIso.inv _
  rw [map_mul]
  have h1 : t.appLE O O hle ≫ O.ι.appLE O ⊤ htop = O.ι.appLE O ⊤ htop ≫ tO.appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.appLE_comp_appLE O.ι t O O ⊤ hle htop).trans
      ((appLE_congr_hom ht.symm _ _).trans
        (Scheme.Hom.appLE_comp_appLE tO O.ι O ⊤ ⊤ htop le_top).symm)
  have h2 : tO.appLE ⊤ ⊤ le_top = tO.appTop := Scheme.Hom.appLE_eq_app tO
  have h3 := ConcreteCategory.congr_hom h1 h
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h2, hι, hh] at h3
  refine h3.trans (congrArg (· * O.topIso.inv h) ?_)
  rw [← hι, ← ConcreteCategory.comp_apply (X.presheaf.map (homOfLE le_top).op),
    Scheme.Hom.map_appLE, ← ConcreteCategory.comp_apply x.appTop]
  refine ConcreteCategory.congr_hom (?_ : (O.ι ≫ x).appTop = _) c
  rw [Scheme.Hom.comp_appTop]
  exact congrArg (x.appTop ≫ ·) (Scheme.Hom.appLE_eq_app O.ι).symm

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v]
  [LocallyOfFiniteType v] [QuasiCompact v]
  (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]

/-- An invariant morphism to a separated scheme takes the same value at a point and at its
limits. -/
theorem OrbitLimits.map_eq_of_limit {Q : Over (Spec (CommRingCat.of K))} [IsSeparated Q.hom]
    (q : Over.mk v ⟶ Q) (hq : γ[𝐆, Over.mk v] ≫ q = snd 𝐆 (Over.mk v) ≫ q) (e : Bool)
    {x y : closedPoints V}
    (h : (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y) :
    q.left y.val = q.left x.val := by
  obtain ⟨f, rfl⟩ := h
  let x₀ := (closedPointEquiv v).symm x
  let jN : 𝐆 ⟶ 𝐀 := (OrbitLimits.construction v normal).val.1 e
  let z : 𝟙_ (Over 𝐒) ⟶ 𝐀 := (OrbitLimits.construction v normal).val.2.1
  have hx₀ : x₀.left (IsLocalRing.closedPoint K) = x.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have horb : orbit v x ≫ q = toUnit 𝐆 ≫ x₀ ≫ q := by
    rw [orbit_def, ← Category.id_comp (TauCeti.orbitMap _ _), TauCeti.comp_orbitMap,
      Hom.smul_def, Category.assoc, hq, lift_snd_assoc, Category.assoc]
  have h1 : jN ≫ f.1 ≫ q = jN ≫ toUnit 𝐀 ≫ x₀ ≫ q := by
    rw [← Category.assoc, ← Category.assoc jN (toUnit 𝐀), toUnit_unique (jN ≫ toUnit 𝐀)
      (toUnit 𝐆), ← horb]
    exact congrArg (· ≫ q) f.2
  have hdom : IsDominant jN.left := ⟨(OrbitLimits.construction v normal).property.2.2.1 e⟩
  have hred : IsReduced (𝐀).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of _)))
  have h2 : f.1 ≫ q = toUnit 𝐀 ≫ x₀ ≫ q := by
    apply Over.OverMorphism.ext
    exact ext_of_isDominant_of_isSeparated Q.hom
      ((Over.w (f.1 ≫ q)).trans (Over.w (toUnit 𝐀 ≫ x₀ ≫ q)).symm) jN.left
      (congrArg Over.Hom.left h1)
  have h3 : (z ≫ f.1) ≫ q = x₀ ≫ q := by
    rw [Category.assoc, h2, ← Category.assoc, toUnit_unique (z ≫ toUnit 𝐀) (𝟙 _),
      Category.id_comp]
  have h4 : (closedPointEquiv v (z ≫ f.1)).val = (z ≫ f.1).left (IsLocalRing.closedPoint K) :=
    closedPointEquiv_val v _
  change q.left (closedPointEquiv v (z ≫ f.1)).val = q.left x.val
  rw [h4, ← hx₀]
  exact congrArg (fun k : 𝟙_ (Over 𝐒) ⟶ Q => k.left (IsLocalRing.closedPoint K)) h3

/-- Let `O` be an affine stable open that contains the limits of its points, and let `U` be the open
set of points of `V` without a limit at the end `e`. A closed point of `V` in `O` is a closed point
of `O`, and it lies in `U` exactly when it has no limit in `O`. -/
private theorem exists_closedPoint_restrict (e : Bool) {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U) {O : V.Opens} [Nonempty O]
    [QuasiCompact (O.ι ≫ v)]
    (normalO : ∀ y : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk y))
    (hst : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ O → (u • y).val ∈ O)
    (hlim : ∀ x y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y → x.val ∈ O → y.val ∈ O)
    (x : closedPoints V) (hx : x.val ∈ O) :
    let := openAction v O hst
    ∃ y : closedPoints O.toScheme, y.val.1 = x.val ∧ (x.val ∈ U ↔
      ¬ Nonempty ((OrbitLimits.construction (O.ι ≫ v) normalO).val.2.2.2.1 e y)) := by
  let actO := openAction v O hst
  let iO : Over.mk (O.ι ≫ v) ⟶ Over.mk v := Over.homMk O.ι rfl
  let y : closedPoints O.toScheme := ⟨⟨x.val, hx⟩, by
    have h1 : IsClosed (O.ι ⁻¹' {x.val}) :=
      (mem_closedPoints_iff.mp x.2).preimage O.ι.continuous
    have h2 : O.ι ⁻¹' {x.val} = {(⟨x.val, hx⟩ : O.toScheme)} := by
      ext y
      exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
    rw [h2] at h1
    exact mem_closedPoints_iff.mpr h1⟩
  have hy : closedPointEquiv v ((closedPointEquiv (O.ι ≫ v)).symm y ≫ iO) = x := by
    apply Subtype.ext
    rw [closedPointEquiv_val]
    change O.ι (((closedPointEquiv (O.ι ≫ v)).symm y).left (IsLocalRing.closedPoint K)) = _
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
    rfl
  refine ⟨y, rfl, ?_⟩
  have h1 : x.val ∈ U ↔ ¬ Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 e x) :=
    (Set.ext_iff.mp hU x).symm
  rw [h1, OrbitLimits.orbitLimit_open_iff v normal O normalO hst e y, hy, not_iff_not]
  constructor
  · rintro ⟨f⟩
    exact ⟨_, ⟨f, rfl⟩, hlim x _ ⟨f, rfl⟩ hx⟩
  · rintro ⟨y, ⟨f, -⟩, -⟩
    exact ⟨f⟩

/-- The nonvanishing locus on an open subscheme `O` of a function on `O`. -/
private theorem preimage_basicOpen_topIso {X : Scheme} (O : X.Opens) (a : Γ(O, ⊤)) :
    O.ι ⁻¹ᵁ X.basicOpen (O.topIso.hom a) = O.toScheme.basicOpen a := by
  have htop : (⊤ : O.toScheme.Opens) ≤ O.ι ⁻¹ᵁ O := by
    rw [Scheme.Opens.ι_preimage_self]
  have h3 : O.ι.appLE O ⊤ htop (O.topIso.hom a) = a := by
    rw [Stacks.AlgebraicGeometry.Scheme.Opens.ι_appLE_top O htop]
    exact ConcreteCategory.congr_hom O.topIso.hom_inv_id a
  have h4 : O.toScheme.basicOpen (O.ι.appLE O ⊤ htop (O.topIso.hom a)) =
      O.ι ⁻¹ᵁ X.basicOpen (O.topIso.hom a) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res,
      Scheme.preimage_basicOpen, top_inf_eq]
  exact h4.symm.trans (congrArg _ h3)

omit [IsIntegral V] [IsSeparated v] [QuasiCompact v] in
/-- A function of weight `d` on a stable affine open is multiplied by `u ^ d` under the translation
by `u`. -/
theorem translation_appLE_of_isWeightFunction {O : V.Opens} (hO : IsAffineOpen O)
    (hst : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ O → (u • y).val ∈ O)
    {d : ℤ} {a : Γ(O, ⊤)}
    (ha : let := openAction v O hst
      let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (O.ι ≫ v))
      IsWeightFunction K (Over.mk (O.ι ≫ v)) d a) (u : Kˣ)
    (hle : O ≤ (translation v u).hom.left ⁻¹ᵁ O) :
    (translation v u).hom.left.appLE O O hle (O.topIso.hom a) =
      V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) *
        O.topIso.hom a := by
  have hOa : IsAffine O.toScheme := hO
  let actO := openAction v O hst
  have heq := openAction_equivariant v O hst
  let iO : Over.mk (O.ι ≫ v) ⟶ Over.mk v := Over.homMk O.ι rfl
  refine appLE_eq_of_restrict v O _ (translation (O.ι ≫ v) u).hom.left ?_ hle _ _ ?_
  · have h2 : (translation (O.ι ≫ v) u).hom ≫ iO = iO ≫ (translation v u).hom := by
      rw [translation_eq, translation_eq]
      exact TauCeti.translation_hom_comp _ _
    exact congrArg Over.Hom.left h2
  · have h2 : O.topIso.inv (O.topIso.hom a) = a :=
      ConcreteCategory.congr_hom O.topIso.hom_inv_id a
    rw [h2]
    exact translation_appTop_of_isWeightFunction K (O.ι ≫ v) u ha

/-- Let `U` be the open set of points of `V` without a limit at the end `e`, and let `O` be an
affine stable open that contains the limits of its points. A function `a` on `O` of weight `d`,
where `d` is positive for `e = true` and negative for `e = false`, is multiplied by `u ^ d` by every
translation by `u`, and its nonvanishing locus is contained in `U`. -/
theorem semiInvariant_of_isWeightFunction (e : Bool) {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U) {O : V.Opens}
    (hO : IsAffineOpen O)
    (hst : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ O → (u • y).val ∈ O)
    (hlim : ∀ x y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y → x.val ∈ O → y.val ∈ O)
    {d : ℤ} (hd : if e then 0 < d else d < 0) {a : Γ(O, ⊤)}
    (ha : let := openAction v O hst
      let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (O.ι ≫ v))
      IsWeightFunction K (Over.mk (O.ι ≫ v)) d a) :
    (∀ (u : Kˣ) (hle : O ≤ (translation v u).hom.left ⁻¹ᵁ O),
      (translation v u).hom.left.appLE O O hle (O.topIso.hom a) =
        V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) *
          O.topIso.hom a) ∧
      O.ι ⁻¹ᵁ V.basicOpen (O.topIso.hom a) = O.toScheme.basicOpen a ∧
      V.basicOpen (O.topIso.hom a) ≤ U := by
  have hOa : IsAffine O.toScheme := hO
  let actO := openAction v O hst
  have heq := openAction_equivariant v O hst
  let iO : Over.mk (O.ι ≫ v) ⟶ Over.mk v := Over.homMk O.ι rfl
  refine ⟨translation_appLE_of_isWeightFunction v hO hst ha, preimage_basicOpen_topIso O a,
    fun y hy => ?_⟩
  · by_contra hyU
    have hJ : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
    have hne : Nonempty O := ⟨⟨y, V.basicOpen_le _ hy⟩⟩
    have hqc : QuasiCompact (O.ι ≫ v) := by
      have : IsAffineHom (O.ι ≫ v) := inferInstance
      infer_instance
    have normalO : ∀ y : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk y) := fun y =>
      ((Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion O.ι y).mp
        ⟨inferInstance, normal _⟩).2
    obtain ⟨w, ⟨hwh, hwU⟩, hwc⟩ := nonempty_inter_closedPoints
      (Z := (V.basicOpen (O.topIso.hom a) : Set V) ∩ (U : Set V)ᶜ) ⟨y, hy, hyU⟩
      ((V.basicOpen _).isOpen.isLocallyClosed.inter U.isOpen.isClosed_compl.isLocallyClosed)
    obtain ⟨w', hw', h1⟩ := exists_closedPoint_restrict v normal e hU normalO hst hlim ⟨w, hwc⟩
      (V.basicOpen_le _ hwh)
    have h2 := not_not.mp (fun h => hwU (h1.mpr h))
    refine (nonempty_extension_iff (O.ι ≫ v) normalO e w').mp h2 d a ha hd ?_
    rw [← preimage_basicOpen_topIso]
    exact (congrArg (· ∈ V.basicOpen (O.topIso.hom a)) hw').mpr hwh

/-- Let `U` be the open set of points of `V` without a limit at the end `e`, and let `O` be an
affine stable open that contains the limits of its points. At every point of `U` in `O` some
function on `O` of weight `d` does not vanish, where `d` is positive for `e = true` and negative for
`e = false`. -/
theorem exists_isWeightFunction_of_no_limit (e : Bool) {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U) {O : V.Opens}
    (hO : IsAffineOpen O)
    (hst : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ O → (u • y).val ∈ O)
    (hlim : ∀ x y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y → x.val ∈ O → y.val ∈ O)
    {z : V} (hzO : z ∈ O) (hzU : z ∈ U) :
    let := openAction v O hst
    let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (O.ι ≫ v))
    ∃ (d : ℤ) (a : Γ(O, ⊤)), (if e then 0 < d else d < 0) ∧
      IsWeightFunction K (Over.mk (O.ι ≫ v)) d a ∧ (⟨z, hzO⟩ : O.toScheme) ∈
        O.toScheme.basicOpen a := by
  have hJ : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have : Nonempty O := ⟨⟨z, hzO⟩⟩
  have hOa : IsAffine O.toScheme := hO
  have hqc : QuasiCompact (O.ι ≫ v) := by
    have : IsAffineHom (O.ι ≫ v) := inferInstance
    infer_instance
  have normalO : ∀ y : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk y) := fun y =>
    ((Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion O.ι y).mp
      ⟨inferInstance, normal _⟩).2
  let actO := openAction v O hst
  obtain ⟨x, ⟨hxz, hxO, hxU⟩, hxc⟩ := nonempty_inter_closedPoints
    (Z := closure {z} ∩ ((O : Set V) ∩ (U : Set V))) ⟨z, subset_closure rfl, hzO, hzU⟩
    (isClosed_closure.isLocallyClosed.inter (O.isOpen.inter U.isOpen).isLocallyClosed)
  obtain ⟨x', hx', h1⟩ := exists_closedPoint_restrict v normal e hU normalO hst hlim ⟨x, hxc⟩ hxO
  have h2 := (not_congr (nonempty_extension_iff (O.ι ≫ v) normalO e x')).mp (h1.mp hxU)
  push Not at h2
  obtain ⟨d, a, ha, hd, hxa⟩ := h2
  refine ⟨d, a, hd, ha, ?_⟩
  rw [← preimage_basicOpen_topIso] at hxa ⊢
  exact (specializes_iff_mem_closure.mpr hxz).mem_open (V.basicOpen _).isOpen
    ((congrArg (· ∈ V.basicOpen (O.topIso.hom a)) hx').mp hxa)

/-- Let `U` be the open set of points of `V` without a limit at the end `e`, and let `O` be an
affine stable open that contains the limits of its points. Every point of `U` in `O` lies in the
nonvanishing locus of a function on `O` that every translation by `u` multiplies by `u ^ d`, where
`d` is positive for `e = true` and negative for `e = false`; and this locus is contained in `U`. -/
theorem exists_semiInvariant_of_no_limit (e : Bool) {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U) {O : V.Opens}
    (hO : IsAffineOpen O)
    (hst : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ O → (u • y).val ∈ O)
    (hlim : ∀ x y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y → x.val ∈ O → y.val ∈ O)
    {z : V} (hzO : z ∈ O) (hzU : z ∈ U) :
    ∃ (d : ℤ) (h : Γ(V, O)), (if e then 0 < d else d < 0) ∧
      (∀ (u : Kˣ) (hle : O ≤ (translation v u).hom.left ⁻¹ᵁ O),
        (translation v u).hom.left.appLE O O hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) ∧
      z ∈ V.basicOpen h ∧ V.basicOpen h ≤ U := by
  obtain ⟨d, a, hd, ha, hza⟩ :=
    exists_isWeightFunction_of_no_limit v normal e hU hO hst hlim hzO hzU
  obtain ⟨h1, h2, h3⟩ := semiInvariant_of_isWeightFunction v normal e hU hO hst hlim hd ha
  rw [← h2] at hza
  exact ⟨d, O.topIso.hom a, hd, h1, hza, h3⟩

end HodgeAtoms
