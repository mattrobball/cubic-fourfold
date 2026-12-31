module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.weight_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.quotient_over_chart
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-!
# The points without a limit in a chart of a quotient

Over an affine chart of an invariant affine morphism, the points without a limit at an end are
those at which some function of the right sign of weight does not vanish.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

variable {X : Scheme} (x : X ⟶ Spec (CommRingCat.of K)) [IsIntegral X] [IsSeparated x]
  [LocallyOfFiniteType x] [QuasiCompact x]
  (normal : ∀ z : X, IsIntegrallyClosed (X.presheaf.stalk z))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]

/-- The preimage of an open set under an invariant morphism to a separated scheme is stable and
contains the limits of its points. -/
private theorem stable_and_limit_of_preimage (Q : Over (Spec (CommRingCat.of K)))
    [IsSeparated Q.hom] (q : Over.mk x ⟶ Q) (hq : γ[𝐆, Over.mk x] ≫ q = snd 𝐆 (Over.mk x) ≫ q)
    (T : Q.left.Opens) (e : Bool) :
    (let := action x
      ∀ (u : Kˣ) (y : closedPoints X), y.val ∈ q.left ⁻¹ᵁ T → (u • y).val ∈ q.left ⁻¹ᵁ T) ∧
    ∀ y z : closedPoints X, (OrbitLimits.construction x normal).val.2.2.2.2.2.1 e y z →
      y.val ∈ q.left ⁻¹ᵁ T → z.val ∈ q.left ⁻¹ᵁ T := by
  refine ⟨?_, fun y z hyz hy => ?_⟩
  · intro _ u y hy
    rw [translation_apply]
    change q.left ((translation x u).hom.left y.val) ∈ T
    have h1 : q.left ((translation x u).hom.left y.val) = q.left y.val :=
      congrArg (fun g : X ⟶ Q.left => g y.val)
        (congrArg Over.Hom.left (translation_comp_of_invariant x q hq u))
    rw [h1]
    exact hy
  · change q.left z.val ∈ T
    rw [OrbitLimits.map_eq_of_limit x normal q hq e hyz]
    exact hy

/-- Two equivariant open immersions with the same image are isomorphic over the target. -/
private theorem exists_modHom_iso {S : Scheme.{0}} (G : Over S) [GrpObj G] {V V' W : Over S}
    [ModObj G V] [ModObj G V'] [ModObj G W] (i : V ⟶ W) [IsModHom G i] [IsOpenImmersion i.left]
    (k : V' ⟶ W) [IsModHom G k] [IsOpenImmersion k.left]
    (h : Set.range k.left = Set.range i.left) :
    ∃ (σ : V' ⟶ V) (τ : V ⟶ V'), IsModHom G σ ∧ IsModHom G τ ∧ σ ≫ i = k ∧ τ ≫ k = i ∧
      σ ≫ τ = 𝟙 V' ∧ τ ≫ σ = 𝟙 V := by
  obtain ⟨σ, hσ, h1⟩ := exists_modHom_lift_of_range_subset G i k h.le
  obtain ⟨τ, hτ, h2⟩ := exists_modHom_lift_of_range_subset G k i h.ge
  have m1 : Mono i := Over.mono_of_mono_left _
  have m2 : Mono k := Over.mono_of_mono_left _
  refine ⟨σ, τ, hσ, hτ, h1, h2, ?_, ?_⟩
  · rw [← cancel_mono k, Category.assoc, h2, h1, Category.id_comp]
  · rw [← cancel_mono i, Category.assoc, h1, h2, Category.id_comp]

variable (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom] (q : Over.mk x ⟶ Q)
  [IsAffineHom q.left]
  (hq : γ[Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)), Over.mk x] ≫ q =
    snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x) ≫ q)
  (V QV : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [IsAffine QV.left]
  [actV : ModObj (Grp.X (multiplicativeGroupScheme K)) V] (i : V ⟶ Over.mk x)
  [IsOpenImmersion i.left] (j : QV ⟶ Q) [IsOpenImmersion j.left] (π : V ⟶ QV)
  (hsq : IsPullback i.left π.left q.left j.left)

omit [IsIntegral X] [IsSeparated x] [QuasiCompact x] [IsSeparated Q.hom] [IsAffineHom q.left]
  [IsAffine V.left] [IsAffine QV.left] in
include hsq in
/-- The chart `V` as the open subscheme of `X` over the image of `QV`. -/
private theorem exists_modHom_iso_openAction
    (hi : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk x)
      IsModHom 𝔾 i)
    (hst : let := action x
      ∀ (u : Kˣ) (y : closedPoints X), y.val ∈ q.left ⁻¹ᵁ j.left.opensRange →
        (u • y).val ∈ q.left ⁻¹ᵁ j.left.opensRange) :
    let := openAction x (q.left ⁻¹ᵁ j.left.opensRange) hst
    let := Mod.scalarRestriction (gmHom).hom.hom
      (Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x))
    ∃ (σ : Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x) ⟶ V)
      (τ : V ⟶ Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x)), IsModHom 𝔾 σ ∧ IsModHom 𝔾 τ ∧
      σ.left ≫ i.left = (q.left ⁻¹ᵁ j.left.opensRange).ι ∧
      τ.left ≫ (q.left ⁻¹ᵁ j.left.opensRange).ι = i.left ∧ τ.left ≫ σ.left = 𝟙 V.left := by
  have hrange : i.left.opensRange = q.left ⁻¹ᵁ j.left.opensRange :=
    Stacks.Cech.opensRange_eq_preimage_of_isPullback hsq.flip
  let actX := Mod.scalarRestriction (gmHom).hom.hom (Over.mk x)
  let actO := openAction x (q.left ⁻¹ᵁ j.left.opensRange) hst
  have hO := openAction_equivariant x (q.left ⁻¹ᵁ j.left.opensRange) hst
  let iO : Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x) ⟶ Over.mk x :=
    Over.homMk (q.left ⁻¹ᵁ j.left.opensRange).ι rfl
  let actO' := Mod.scalarRestriction (gmHom).hom.hom
    (Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x))
  have hO' : IsModHom 𝔾 iO := Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _
  have oO : IsOpenImmersion iO.left :=
    inferInstanceAs (IsOpenImmersion (q.left ⁻¹ᵁ j.left.opensRange).ι)
  have hi' : IsModHom 𝔾 i := hi
  obtain ⟨σ, τ, hσ, hτ, h1, h2, -, h3⟩ := exists_modHom_iso 𝔾 i iO (by
    refine (Scheme.Opens.range_ι _).trans ?_
    rw [← hrange]
    rfl)
  exact ⟨σ, τ, hσ, hτ, congrArg Over.Hom.left h1, congrArg Over.Hom.left h2,
    congrArg Over.Hom.left h3⟩

omit [IsAffine V.left] in
include hq hsq in
/-- Let the affine chart `V` with an action of `𝔾ₘ` be the preimage of the affine open subscheme
`QV` under an invariant affine morphism `q : X ⟶ Q`, and let `U` be the open set of points of `X`
without a limit at the end `e`. A function `a` on `V` of weight `d`, positive for `e = true` and
negative for `e = false`, is the restriction of a function `h` on the preimage of `QV` that every
translation by `u` multiplies by `u ^ d`; its nonvanishing locus is contained in `U`. -/
theorem exists_semiInvariant_of_chart
    (hi : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk x)
      IsModHom 𝔾 i) (e : Bool) {U : X.Opens}
    (hU : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 e U) {d : ℤ}
    (hd : if e then 0 < d else d < 0) {a : Γ(V.left, ⊤)} (ha : IsWeightFunction K V d a) :
    ∃ h : Γ(X, q.left ⁻¹ᵁ j.left.opensRange),
      (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ j.left.opensRange ≤
          (translation x u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ j.left.opensRange),
        (translation x u).hom.left.appLE _ _ hle h =
          X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d : Kˣ) : K))) * h) ∧
      i.left ⁻¹ᵁ X.basicOpen h = V.left.basicOpen a ∧ X.basicOpen h ≤ U := by
  have hQa : IsAffineOpen j.left.opensRange := isAffineOpen_opensRange j.left
  obtain ⟨hst, hlim⟩ := stable_and_limit_of_preimage x normal Q q hq j.left.opensRange e
  let actO := openAction x (q.left ⁻¹ᵁ j.left.opensRange) hst
  let actO' := Mod.scalarRestriction (gmHom).hom.hom
    (Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x))
  obtain ⟨σ, τ, hσ, -, h1, h2, h3⟩ := exists_modHom_iso_openAction x Q q V QV i j π hsq hi hst
  have ha' : IsWeightFunction K (Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x)) d
      (σ.left.appTop a) := ha.pullback σ
  obtain ⟨h4, h5, h6⟩ := semiInvariant_of_isWeightFunction x normal e hU (hQa.preimage q.left)
    hst hlim hd ha'
  refine ⟨_, h4, ?_, h6⟩
  conv_lhs => rw [← h2]
  rw [Scheme.Hom.comp_preimage, h5]
  have h7 : (q.left ⁻¹ᵁ j.left.opensRange).toScheme.basicOpen (σ.left.appTop a) =
      σ.left ⁻¹ᵁ V.left.basicOpen a := (Scheme.preimage_basicOpen_top σ.left a).symm
  rw [h7, ← Scheme.Hom.comp_preimage, h3]
  rfl

omit [IsAffine V.left] in
include hq hsq in
/-- In the situation of `exists_semiInvariant_of_chart`, at every point of the chart that lies in
`U` some function of weight `d` does not vanish, with `d` positive for `e = true` and negative for
`e = false`. -/
theorem exists_isWeightFunction_of_chart
    (hi : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk x)
      IsModHom 𝔾 i) (e : Bool) {U : X.Opens}
    (hU : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 e U) {z : V.left}
    (hz : i.left z ∈ U) :
    ∃ (d : ℤ) (a : Γ(V.left, ⊤)), (if e then 0 < d else d < 0) ∧ IsWeightFunction K V d a ∧
      z ∈ V.left.basicOpen a := by
  have hQa : IsAffineOpen j.left.opensRange := isAffineOpen_opensRange j.left
  obtain ⟨hst, hlim⟩ := stable_and_limit_of_preimage x normal Q q hq j.left.opensRange e
  let actO := openAction x (q.left ⁻¹ᵁ j.left.opensRange) hst
  let actO' := Mod.scalarRestriction (gmHom).hom.hom
    (Over.mk ((q.left ⁻¹ᵁ j.left.opensRange).ι ≫ x))
  obtain ⟨σ, τ, -, hτ, h1, h2, h3⟩ := exists_modHom_iso_openAction x Q q V QV i j π hsq hi hst
  have h4 : (q.left ⁻¹ᵁ j.left.opensRange).ι (τ.left z) = i.left z := by
    rw [← Scheme.Hom.comp_apply, h2]
  have h5 : i.left z ∈ q.left ⁻¹ᵁ j.left.opensRange := h4 ▸ (τ.left z).2
  obtain ⟨d, a, hd, ha, hza⟩ := exists_isWeightFunction_of_no_limit x normal e hU
    (hQa.preimage q.left) hst hlim h5 hz
  refine ⟨d, τ.left.appTop a, hd, ha.pullback τ, ?_⟩
  have h6 : τ.left z = ⟨i.left z, h5⟩ := Subtype.ext h4
  have h7 : τ.left z ∈ (q.left ⁻¹ᵁ j.left.opensRange).toScheme.basicOpen a :=
    (congrArg (fun y => y ∈ (q.left ⁻¹ᵁ j.left.opensRange).toScheme.basicOpen a) h6).mpr hza
  rw [← Scheme.preimage_basicOpen_top]
  exact h7

end HodgeAtoms
