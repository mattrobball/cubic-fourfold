module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
import HodgeAtoms.Nodes.«def».gm_weight_function
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.limit_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.weight_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.proper_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed

/-!
# Varieties with an affine invariant morphism are quasi-elementary

Let the rank-one torus act on a normal variety with an invariant affine morphism to a separated
scheme. A closed point with a limit at both ends is fixed, since all functions of nonzero weight
vanish at it. Hence no two fixed components are related.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

omit [IsAlgClosed K] in
/-- A function whose nonvanishing locus does not contain the image of a point of the spectrum of a
field pulls back to zero. -/
private theorem appTop_eq_zero_of_notMem {X : Scheme} (g : Spec (CommRingCat.of K) ⟶ X)
    (a : Γ(X, ⊤)) (h : g (IsLocalRing.closedPoint K) ∉ X.basicOpen a) : g.appTop a = 0 := by
  rw [← basicOpen_eq_bot_iff]
  ext y
  have hy : y = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
  subst hy
  have h1 : g ⁻¹ᵁ X.basicOpen a = (Spec (CommRingCat.of K)).basicOpen (g.appTop a) :=
    Scheme.preimage_basicOpen_top g a
  rw [← h1]
  exact ⟨fun h2 => (h h2).elim, fun h2 => h2.elim⟩

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v]
  [LocallyOfFiniteType v] [QuasiCompact v]
  (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]

/-- A closed point of an affine scheme with a limit at both ends is fixed. -/
private theorem smul_eq_of_nonempty_extension [IsAffine V] (x : closedPoints V)
    (h : ∀ e, Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 e x)) (u : Kˣ) :
    let := action v
    u • x = x := by
  classical
  intro _
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
  have hV : IsAffine (Over.mk v).left := ‹IsAffine V›
  have hVlft : LocallyOfFiniteType (Over.mk v).hom := ‹LocallyOfFiniteType v›
  have hVint : IsIntegral (Over.mk v).left := ‹IsIntegral V›
  let x₀ := (closedPointEquiv v).symm x
  have hx₀ : x₀.left (IsLocalRing.closedPoint K) = x.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have hvan : ∀ (d : ℤ) (a : Γ(V, ⊤)), IsWeightFunction K (Over.mk v) d a → d ≠ 0 →
      x₀.left.appTop a = 0 := by
    intro d a ha hd
    apply appTop_eq_zero_of_notMem
    rw [hx₀]
    rcases lt_or_gt_of_ne hd with hd | hd
    · exact (nonempty_extension_iff v normal false x).mp (h false) d a ha (by simpa using hd)
    · exact (nonempty_extension_iff v normal true x).mp (h true) d a ha (by simpa using hd)
  have hweight : ∀ (d : ℤ) (a : Γ(V, ⊤)), IsWeightFunction K (Over.mk v) d a →
      x₀.left.appTop ((translation v u).hom.left.appTop a) = x₀.left.appTop a := by
    intro d a ha
    rw [translation_appTop_of_isWeightFunction K v u ha, map_mul]
    by_cases hd : d = 0
    · subst hd
      rw [zpow_zero, Units.val_one, map_one, map_one, map_one, one_mul]
    · rw [hvan d a ha hd, mul_zero]
  obtain ⟨Q, q, hinv, hQ, -, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine K (Over.mk v)
  let : Algebra Γ(Q.left, ⊤) Γ((Over.mk v).left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, -, h𝒜⟩ := exists_weight_grading K (Over.mk v) Q q hinv hgood fun r => rfl
  have hall : ∀ a : Γ(V, ⊤),
      x₀.left.appTop ((translation v u).hom.left.appTop a) = x₀.left.appTop a := by
    intro a
    have h1 : (∑ d ∈ (DirectSum.decompose 𝒜 a).support, (DirectSum.decompose 𝒜 a d).val) = a :=
      DirectSum.sum_support_decompose 𝒜 a
    rw [← h1]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      hweight d _ ((h𝒜 d _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 a d)))
  have h2 : x₀ ≫ (translation v u).hom = x₀ := by
    apply Over.OverMorphism.ext
    refine ext_of_isAffine ?_
    ext a
    exact hall a
  have h3 : pointsEquiv.symm u • x₀ = x₀ ≫ (translation v u).hom := by
    rw [translation_eq, TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp]
  rw [smul_eq, h3, h2, Equiv.apply_symm_apply]

/-- A closed point of a stable affine open with a limit in this open at both ends is fixed. -/
private theorem smul_eq_of_limits_mem {O : V.Opens} (hO : IsAffineOpen O)
    (hst : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ O → (u • y).val ∈ O)
    (x : closedPoints V) (hx : x.val ∈ O)
    (h : ∀ e, ∃ y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y ∧ y.val ∈ O) (u : Kˣ) :
    let := action v
    u • x = x := by
  intro _
  have : Nonempty O := ⟨⟨x.val, hx⟩⟩
  have hOa : IsAffine O.toScheme := hO
  have hqc : QuasiCompact (O.ι ≫ v) := by
    have : IsAffineHom (O.ι ≫ v) := inferInstance
    infer_instance
  have normalO : ∀ y : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk y) := fun y =>
    ((Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion O.ι y).mp
      ⟨inferInstance, normal _⟩).2
  let actO := openAction v O hst
  have heq := openAction_equivariant v O hst
  let iO : Over.mk (O.ι ≫ v) ⟶ Over.mk v := Over.homMk O.ι rfl
  let x' : closedPoints O.toScheme := ⟨⟨x.val, hx⟩,
    preimage_closedPoints_subset O.ι.isOpenEmbedding.injective O.ι.continuous x.2⟩
  have hx' : closedPointEquiv v ((closedPointEquiv (O.ι ≫ v)).symm x' ≫ iO) = x := by
    apply Subtype.ext
    rw [closedPointEquiv_comp_val, Equiv.apply_symm_apply]
    rfl
  have h1 := smul_eq_of_nonempty_extension (O.ι ≫ v) normalO x' (fun e => by
    rw [OrbitLimits.orbitLimit_open_iff v normal O normalO hst e x', hx']
    exact h e) u
  have h2 : iO.left x'.val = x.val := rfl
  have h3 := left_smul_closedPoint iO h2 u
  apply Subtype.ext
  rw [← h3, h1]
  exact h2

/-- A normal variety with an action of the rank-one split torus and an invariant affine morphism to
a separated scheme is quasi-elementary. -/
theorem quasiElementary_of_isAffineHom (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom]
    (q : Over.mk v ⟶ Q) [IsAffineHom q.left]
    (hq : γ[𝐆, Over.mk v] ≫ q = snd 𝐆 (Over.mk v) ≫ q) : quasiElementary v normal := by
  let := action v
  rw [quasiElementary_iff_no_precedes]
  intro F₁ F₂ hF
  have h1 : ∃ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) ∧
      ∀ e, ∃ y : closedPoints V, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y := by
    revert hF
    obtain ⟨dv, hdv, -⟩ := OrbitLimits.construction v normal
    subst hdv
    rintro ⟨x, hx, ⟨y₁, -, h₁⟩, ⟨y₂, -, h₂⟩⟩
    refine ⟨x, hx, fun e => ?_⟩
    cases e
    · exact ⟨_, h₁⟩
    · exact ⟨_, h₂⟩
  obtain ⟨x, hx, hlim⟩ := h1
  obtain ⟨T, hT, hxT, -⟩ := exists_isAffineOpen_mem_and_subset
    (show q.left x.val ∈ (⊤ : Q.left.Opens) from trivial)
  refine hx fun u => smul_eq_of_limits_mem v normal (hT.preimage q.left) ?_ x hxT ?_ u
  · intro _ u y hy
    rw [translation_apply]
    change q.left ((translation v u).hom.left y.val) ∈ T
    have h2 : q.left ((translation v u).hom.left y.val) = q.left y.val :=
      congrArg (fun g : V ⟶ Q.left => g y.val)
        (congrArg Over.Hom.left (translation_comp_of_invariant v q hq u))
    rw [h2]
    exact hy
  · intro e
    obtain ⟨y, hy⟩ := hlim e
    refine ⟨y, hy, ?_⟩
    change q.left y.val ∈ T
    rw [OrbitLimits.map_eq_of_limit v normal q hq e hy]
    exact hxT

end HodgeAtoms
