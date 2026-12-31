module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.proper_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import Mathlib.Topology.JacobsonSpace

/-!
# Points without limit in the complement of two ends

Let the rank-one torus act on a proper normal variety `Z` with an invariant open `D e` around each
of the two ends. On the open `V` obtained by removing the two ends, the points without a limit at
the end `e` are the points of `D e`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The local rings of the spectrum of a field are integrally closed. -/
private theorem isIntegrallyClosed_stalk_spec_field (F : Type) [Field F] (y : PrimeSpectrum F) :
    IsIntegrallyClosed ((Spec.structureSheaf F).presheaf.stalk y) := by
  have : IsLocalization.AtPrime ((Spec.structureSheaf F).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk F y
  exact isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl
    y.asIdeal.primeCompl_le_nonZeroDivisors

section

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v]
  [LocallyOfFiniteType v] [QuasiCompact v]
  (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]

/-- The orbit map of a closed point extends at an end exactly when the point has a limit there. -/
private theorem nonempty_extension_iff_exists_limit (e : Bool) (x : closedPoints V) :
    Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 e x) ↔
      ∃ y, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y := by
  obtain ⟨dv, hdv, -⟩ := OrbitLimits.construction v normal
  subst hdv
  exact ⟨fun ⟨f⟩ => ⟨_, f, rfl⟩, fun ⟨_, f, _⟩ => ⟨f⟩⟩

/-- If the limit of a closed point at an end lies in a stable open set, then the point lies in this
open set. -/
private theorem mem_of_limit_mem (D : V.Opens)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ D → (u • x).val ∈ D)
    (e : Bool) {x y : closedPoints V}
    (h : (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y) (hy : y.val ∈ D) :
    x.val ∈ D := by
  let := action v
  have h1 : ((orbit v x).left ⁻¹' (D : Set V)).Nonempty := by
    have hdense : DenseRange ((OrbitLimits.construction v normal).val.1 e).left :=
      (OrbitLimits.construction v normal).property.2.2.1 e
    obtain ⟨f, hf⟩ := h
    have h2 : f.1.left (((OrbitLimits.construction v normal).val.2.1).left
        (IsLocalRing.closedPoint K)) = y.val := by
      rw [← hf]
      rfl
    have hne : (f.1.left ⁻¹' (D : Set V)).Nonempty := ⟨_, (congrArg (· ∈ D) h2).mpr hy⟩
    obtain ⟨_, ho, t, rfl⟩ := hdense.inter_open_nonempty _
      (D.isOpen.preimage f.1.left.continuous) hne
    have h3 : f.1.left (((OrbitLimits.construction v normal).val.1 e).left t) =
        (orbit v x).left t := congrArg (fun φ : _ ⟶ Over.mk v => φ.left t) f.2
    exact ⟨t, (congrArg (· ∈ D) h3).mp ho⟩
  have hft : LocallyOfFiniteType (𝐆).hom := inferInstance
  have hjac : JacobsonSpace (𝐆).left := LocallyOfFiniteType.jacobsonSpace (𝐆).hom
  obtain ⟨t, htD, ht⟩ := nonempty_inter_closedPoints h1
    (D.isOpen.preimage (orbit v x).left.continuous).isLocallyClosed
  let g : 𝟙_ (Over 𝐒) ⟶ 𝐆 := (closedPointEquiv (𝐆).hom).symm ⟨t, ht⟩
  have hg : g.left (IsLocalRing.closedPoint K) = t := by
    have h2 := closedPointEquiv_val (𝐆).hom g
    rw [Equiv.apply_symm_apply] at h2
    exact h2.symm
  have h3 := orbit_evaluate v (pointsEquiv g) x
  rw [MulEquiv.symm_apply_apply] at h3
  have h4 : ((pointsEquiv g) • x).val ∈ D := by
    rw [← h3, closedPointEquiv_val]
    change (orbit v x).left (g.left (IsLocalRing.closedPoint K)) ∈ D
    rw [hg]
    exact htD
  have h5 := stable (pointsEquiv g)⁻¹ _ h4
  rwa [inv_smul_smul] at h5

/-- A closed point of a quasi-elementary variety with a limit at both ends is fixed. -/
private theorem smul_eq_of_quasiElementary (h : quasiElementary v normal) (x : closedPoints V)
    (hx : ∀ e, ∃ y, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y) :
    let := action v
    x ∈ MulAction.fixedPoints Kˣ (closedPoints V) := by
  intro _
  have h1 := (quasiElementary_iff_no_precedes v normal).mp h
  obtain ⟨y₁, h₁⟩ := hx false
  obtain ⟨y₂, h₂⟩ := hx true
  have f₁ := orbitLimit_fixed v normal false x y₁ h₁
  have f₂ := orbitLimit_fixed v normal true x y₂ h₂
  by_contra hn
  clear hx h
  revert h1 h₁ h₂
  obtain ⟨dv, hdv, -⟩ := OrbitLimits.construction v normal
  subst hdv
  intro h1 h₁ h₂
  exact h1 _ _ ⟨x, hn, ⟨⟨y₁, f₁⟩, rfl, h₁⟩, ⟨⟨y₂, f₂⟩, rfl, h₂⟩⟩

/-- A closed point whose limits at both ends lie in a quasi-elementary stable open containing the
point is fixed. -/
private theorem smul_eq_of_limits_mem_quasiElementary (D : V.Opens) [IsIntegral D.toScheme]
    [QuasiCompact (D.ι ≫ v)]
    (normalD : ∀ x : D.toScheme, IsIntegrallyClosed (D.toScheme.presheaf.stalk x))
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ D → (u • x).val ∈ D)
    (h : let := openAction v D stable
      quasiElementary (D.ι ≫ v) normalD) (x : closedPoints V) (hx : x.val ∈ D)
    (hl : ∀ e, ∃ y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y ∧ y.val ∈ D) :
    let := action v
    x ∈ MulAction.fixedPoints Kˣ (closedPoints V) := by
  intro _ u
  let actD := openAction v D stable
  have heq := openAction_equivariant v D stable
  let iD : Over.mk (D.ι ≫ v) ⟶ Over.mk v := Over.homMk D.ι rfl
  let x' : closedPoints D.toScheme := ⟨⟨x.val, hx⟩,
    preimage_closedPoints_subset D.ι.isOpenEmbedding.injective D.ι.continuous x.2⟩
  have hx' : closedPointEquiv v ((closedPointEquiv (D.ι ≫ v)).symm x' ≫ iD) = x := by
    apply Subtype.ext
    rw [closedPointEquiv_comp_val, Equiv.apply_symm_apply]
    rfl
  have h1 := smul_eq_of_quasiElementary (D.ι ≫ v) normalD h x' (fun e => by
    rw [← nonempty_extension_iff_exists_limit,
      OrbitLimits.orbitLimit_open_iff v normal D normalD stable e x', hx']
    exact hl e) u
  have h2 : iD.left x'.val = x.val := rfl
  have h3 := left_smul_closedPoint iD h2 u
  apply Subtype.ext
  rw [← h3, h1]
  exact h2

end

section

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsProper v]
  (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]

/-- On a proper variety every closed point has a limit at both ends. -/
private theorem exists_limit_of_isProper (e : Bool) (x : closedPoints V) :
    ∃ y, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y := by
  let act : ModObj 𝐆 (Over.mk (𝟙 𝐒)) := ModObj.trivialAction 𝐆 (Over.mk (𝟙 𝐒))
  let f : Over.mk v ⟶ Over.mk (𝟙 𝐒) := Over.homMk v (Category.comp_id v)
  have hterm : ∀ {A : Over 𝐒} (a b : A ⟶ Over.mk (𝟙 𝐒)), a = b := fun a b =>
    Over.mkIdTerminal.hom_ext a b
  have hf : IsModHom 𝐆 f := ⟨hterm _ _⟩
  have hp : IsProper f.left := ‹IsProper v›
  have hK : IsIntegral 𝐒 := inferInstance
  have normalK : ∀ y : 𝐒, IsIntegrallyClosed ((𝐒).presheaf.stalk y) := fun y =>
    isIntegrallyClosed_stalk_spec_field K y
  obtain ⟨y, hy⟩ := exists_closedPoint_eq f x
  have h := OrbitLimits.mem_no_limit_iff_of_isProper normalK normal f e hy
  rw [← nonempty_extension_iff_exists_limit]
  by_contra hx
  refine h.mp hx ?_
  clear h hx
  obtain ⟨dv, hdv, -⟩ := OrbitLimits.construction (𝟙 𝐒) normalK
  subst hdv
  exact ⟨⟨Over.homMk (Over.hom _) (Category.comp_id _), hterm _ _⟩⟩

/-- Let the rank-one torus act on a proper normal variety `V`. Let `O` be an open of `V` and let
`D e` be a quasi-elementary stable open for each end `e`, such that the points of `D e` have their
limit at `e` in `D e` outside `O` and every closed point outside `O` lies in one of the `D e`. Then
a closed point of `O` lies in `D e` exactly when it has no limit at `e` in `O`. -/
theorem mem_iff_not_exists_limit (O : V.Opens) (D : Bool → V.Opens)
    [∀ e, IsIntegral (D e).toScheme] [∀ e, QuasiCompact ((D e).ι ≫ v)]
    (normalD : ∀ e, ∀ x : (D e).toScheme, IsIntegrallyClosed ((D e).toScheme.presheaf.stalk x))
    (stable : ∀ e, let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ D e → (u • x).val ∈ D e)
    (hq : ∀ e, let := openAction v (D e) (stable e)
      quasiElementary ((D e).ι ≫ v) (normalD e))
    (hlim : ∀ e (x : closedPoints V), x.val ∈ D e → ∃ y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y ∧ y.val ∈ D e ∧ y.val ∉ O)
    (hcov : ∀ y : closedPoints V, y.val ∉ O → ∃ e, y.val ∈ D e)
    (e : Bool) (x : closedPoints V) (hx : x.val ∈ O) :
    x.val ∈ D e ↔ ¬∃ y : closedPoints V, y.val ∈ O ∧
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y := by
  have huniq := (OrbitLimits.construction v normal).property.2.2.2.2.2.2.2.2.1
  have hbool : ∀ a b c : Bool, ¬b = c → ¬a = b → a = c := by decide
  constructor
  · rintro hxD ⟨y, hyO, hy⟩
    obtain ⟨y', hy', -, hyO'⟩ := hlim e x hxD
    exact hyO' (huniq e x y y' hy hy' ▸ hyO)
  · intro hno
    obtain ⟨y, hy⟩ := exists_limit_of_isProper v normal e x
    have hyO : y.val ∉ O := fun h => hno ⟨y, h, hy⟩
    obtain ⟨e', hye'⟩ := hcov y hyO
    have hxe' := mem_of_limit_mem v normal (D e') (stable e') e hy hye'
    by_cases hee : e' = e
    · exact hee ▸ hxe'
    · refine (hyO ?_).elim
      have hfix := smul_eq_of_limits_mem_quasiElementary v normal (D e') (normalD e') (stable e')
        (hq e') x hxe' (fun e₁ => by
          by_cases h1 : e₁ = e'
          · subst h1
            obtain ⟨y', hy', hyD', -⟩ := hlim e₁ x hxe'
            exact ⟨y', hy', hyD'⟩
          · have h2 : e₁ = e := hbool e₁ e' e hee h1
            exact ⟨y, h2 ▸ hy, hye'⟩)
      have hself := fixedPoint_selfLimit v normal e x hfix
      exact huniq e x x y hself hy ▸ hx

/-- In the situation of `mem_iff_not_exists_limit`, the part of `D e` in `O` represents the points
of `O` without a limit at `e`. -/
theorem representative_complement_of_ends (O : V.Opens) (D : Bool → V.Opens)
    [IsIntegral O.toScheme] [QuasiCompact (O.ι ≫ v)]
    (normalO : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x))
    (stableO : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ O → (u • x).val ∈ O)
    [∀ e, IsIntegral (D e).toScheme] [∀ e, QuasiCompact ((D e).ι ≫ v)]
    (normalD : ∀ e, ∀ x : (D e).toScheme, IsIntegrallyClosed ((D e).toScheme.presheaf.stalk x))
    (stable : ∀ e, let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ D e → (u • x).val ∈ D e)
    (hq : ∀ e, let := openAction v (D e) (stable e)
      quasiElementary ((D e).ι ≫ v) (normalD e))
    (hlim : ∀ e (x : closedPoints V), x.val ∈ D e → ∃ y : closedPoints V,
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y ∧ y.val ∈ D e ∧ y.val ∉ O)
    (hcov : ∀ y : closedPoints V, y.val ∉ O → ∃ e, y.val ∈ D e) (e : Bool) :
    letI := openAction v O stableO
    (OrbitLimits.construction (O.ι ≫ v) normalO).val.2.2.2.2.2.2.2.1 e (O.ι ⁻¹ᵁ D e) := by
  have hW : O.ι ⁻¹ᵁ D e = O.ι ⁻¹ᵁ (O ⊓ D e) := by
    ext y
    exact ⟨fun h => ⟨y.property, h⟩, fun h => h.2⟩
  rw [hW]
  refine OrbitLimits.representative_of_open v normal O normalO stableO e (O ⊓ D e) fun x => ?_
  constructor
  · rintro ⟨hxO, hxD⟩
    exact ⟨hxO, (mem_iff_not_exists_limit v normal O D normalD stable hq hlim hcov e x hxO).mp hxD⟩
  · rintro ⟨hxO, hno⟩
    exact ⟨hxO, (mem_iff_not_exists_limit v normal O D normalD stable hq hlim hcov e x hxO).mpr hno⟩

end

end HodgeAtoms
