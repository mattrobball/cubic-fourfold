module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.extension_proper
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Orbit limits and equivariant morphisms

An equivariant morphism carries orbit limits to orbit limits. If it is proper, a closed point of
the source has a limit at an end exactly when its image has one.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction (closedPointEquiv orbit)

private instance isDomain_structureSheaf_stalk (R : Type) [CommRing R] [IsDomain R]
    (y : PrimeSpectrum R) : IsDomain ((Spec.structureSheaf R).presheaf.stalk y) :=
  have : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  IsLocalization.isDomain_of_le_nonZeroDivisors (R := R) (M := y.asIdeal.primeCompl) _
    y.asIdeal.primeCompl_le_nonZeroDivisors

/-- The local rings of the spectrum of a principal ideal domain are valuation rings. -/
private theorem valuationRing_structureSheaf_stalk (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (y : PrimeSpectrum R) :
    ValuationRing ((Spec.structureSheaf R).presheaf.stalk y) := by
  have : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  have : IsPrincipalIdealRing ((Spec.structureSheaf R).presheaf.stalk y) :=
    IsLocalization.isPrincipalIdealRing y.asIdeal.primeCompl _
  have : IsLocalRing ((Spec.structureSheaf R).presheaf.stalk y) :=
    IsLocalization.AtPrime.isLocalRing _ y.asIdeal
  have h : ValuationRing ((Spec.structureSheaf R).presheaf.stalk y) ↔
      IsLocalRing ((Spec.structureSheaf R).presheaf.stalk y) ∧
        IsBezout ((Spec.structureSheaf R).presheaf.stalk y) := (ValuationRing.tfae _).out 1 5
  exact h.mpr ⟨inferInstance, inferInstance⟩

/-- Let `j : G ⟶ X` be an open immersion of a nonempty scheme into an integral scheme whose local
rings are valuation rings and let `p : W ⟶ V` be a proper morphism of separated schemes. A lift
along `p` of the restriction of `g : X ⟶ V` to `G` extends to a lift of `g`. -/
private theorem exists_extension_of_isOpenImmersion {G X W V : Scheme.{0}} [IsIntegral X]
    [Nonempty G] [W.IsSeparated] [V.IsSeparated] (p : W ⟶ V) [IsProper p] (j : G ⟶ X)
    [IsOpenImmersion j] (hval : ∀ x, ValuationRing (X.presheaf.stalk x)) (g : X ⟶ V)
    (t : G ⟶ W) (h : t ≫ p = j ≫ g) : ∃ g' : X ⟶ W, j ≫ g' = t ∧ g' ≫ p = g := by
  obtain ⟨g', h1, h2⟩ := exists_extension_of_isProper p g (D := j.opensRange)
    (Set.range_nonempty _) (fun x _ => hval x) (j.isoOpensRange.inv ≫ t) (by
      rw [Category.assoc, h, Scheme.Hom.isoOpensRange_inv_comp_assoc])
  refine ⟨g', ?_, h2⟩
  rw [← Scheme.Hom.isoOpensRange_hom_ι j, Category.assoc, h1, Iso.hom_inv_id_assoc]

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- The charts at one end of the multiplicative group used in the orbit limits of two schemes with
an action are the same, and describe the points without limit and the limits. -/
private theorem OrbitLimits.exists_common_chart
    {V W : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (nv : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    (w : W ⟶ 𝐒) [IsIntegral W] [IsSeparated w] [LocallyOfFiniteType w]
    [QuasiCompact w] (nw : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk w)] (e : Bool) :
    ∃ (j : 𝐆 ⟶ 𝐀) (z : 𝟙_ (Over 𝐒) ⟶ 𝐀), IsOpenImmersion j.left ∧ DenseRange j.left ∧
      (∀ x, x ∈ (OrbitLimits.construction v nv).val.2.2.2.2.2.2.1 e ↔
        ¬ ∃ f : 𝐀 ⟶ Over.mk v, j ≫ f = orbit v x) ∧
      (∀ x y, (OrbitLimits.construction v nv).val.2.2.2.2.2.1 e x y ↔
        ∃ f : 𝐀 ⟶ Over.mk v, j ≫ f = orbit v x ∧ closedPointEquiv v (z ≫ f) = y) ∧
      (∀ x, x ∈ (OrbitLimits.construction w nw).val.2.2.2.2.2.2.1 e ↔
        ¬ ∃ f : 𝐀 ⟶ Over.mk w, j ≫ f = orbit w x) ∧
      (∀ x y, (OrbitLimits.construction w nw).val.2.2.2.2.2.1 e x y ↔
        ∃ f : 𝐀 ⟶ Over.mk w, j ≫ f = orbit w x ∧ closedPointEquiv w (z ≫ f) = y) := by
  obtain ⟨dv, hdv, hopen, hdense, -⟩ := OrbitLimits.construction v nv
  obtain ⟨dw, hdw, -⟩ := OrbitLimits.construction w nw
  subst hdv
  subst hdw
  exact ⟨_, _, hopen e, hdense e, fun x => not_congr nonempty_subtype,
    fun x y => ⟨fun ⟨f, hf⟩ => ⟨f.1, f.2, hf⟩, fun ⟨f, h1, h2⟩ => ⟨⟨f, h1⟩, h2⟩⟩,
    fun x => not_congr nonempty_subtype,
    fun x y => ⟨fun ⟨f, hf⟩ => ⟨f.1, f.2, hf⟩, fun ⟨f, h1, h2⟩ => ⟨⟨f, h1⟩, h2⟩⟩⟩

section Points

variable {V W : Scheme} {v : V ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of K)}
    [LocallyOfFiniteType v] [LocallyOfFiniteType w]

/-- The closed point of a rational point composed with a morphism is the image of its closed
point. -/
theorem closedPointEquiv_comp_val (g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk w)
    (f : Over.mk w ⟶ Over.mk v) :
    (closedPointEquiv v (g ≫ f)).val = f.left (closedPointEquiv w g).val := by
  rw [ClosedPointAction.closedPointEquiv_val, ClosedPointAction.closedPointEquiv_val]
  exact Scheme.Hom.comp_apply g.left f.left (IsLocalRing.closedPoint K)

/-- If a morphism over an algebraically closed field sends the closed point `x` to the closed
point `y`, then the rational point of `x` composed with the morphism is the rational point of
`y`. -/
theorem closedPointEquiv_symm_comp (f : Over.mk w ⟶ Over.mk v) {x : closedPoints W}
    {y : closedPoints V} (h : f.left x.val = y.val) :
    (closedPointEquiv w).symm x ≫ f = (closedPointEquiv v).symm y := by
  rw [Equiv.eq_symm_apply]
  apply Subtype.ext
  rw [closedPointEquiv_comp_val, Equiv.apply_symm_apply, h]

/-- A morphism between schemes locally of finite type over an algebraically closed field sends
closed points to closed points. -/
theorem exists_closedPoint_eq (f : Over.mk w ⟶ Over.mk v) (x : closedPoints W) :
    ∃ y : closedPoints V, f.left x.val = y.val := by
  refine ⟨closedPointEquiv v ((closedPointEquiv w).symm x ≫ f), ?_⟩
  rw [closedPointEquiv_comp_val, Equiv.apply_symm_apply]

variable [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk w)]

/-- An equivariant morphism commutes with the action of units on closed points. -/
theorem left_smul_closedPoint (f : Over.mk w ⟶ Over.mk v) [IsModHom 𝐆 f] {x : closedPoints W}
    {y : closedPoints V} (h : f.left x.val = y.val) (u : Kˣ) :
    let := ClosedPointAction.action v
    let := ClosedPointAction.action w
    f.left (u • x).val = (u • y).val := by
  intro _ _
  rw [ClosedPointAction.smul_eq, ClosedPointAction.smul_eq, ← closedPointEquiv_symm_comp f h,
    ← IsModHom.map_smul, closedPointEquiv_comp_val]

/-- An equivariant morphism carries the orbit morphism of a closed point to that of its image. -/
theorem orbit_comp_of_isModHom (f : Over.mk w ⟶ Over.mk v) [IsModHom 𝐆 f] {x : closedPoints W}
    {y : closedPoints V} (h : f.left x.val = y.val) : orbit w x ≫ f = orbit v y := by
  rw [ClosedPointAction.orbit_def, ClosedPointAction.orbit_def, ← closedPointEquiv_symm_comp f h]
  exact TauCeti.orbitMap_comp _ _ _

end Points

variable {V W : Scheme} {v : V ⟶ Spec (CommRingCat.of K)} [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (nv : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    {w : W ⟶ Spec (CommRingCat.of K)} [IsIntegral W] [IsSeparated w] [LocallyOfFiniteType w]
    [QuasiCompact w] (nw : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk w)] (f : Over.mk w ⟶ Over.mk v) 
    [IsModHom (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) f]

/-- An equivariant morphism carries limits of closed points to limits of their images. -/
theorem OrbitLimits.limit_of_isModHom (e : Bool) {x x' : closedPoints W} {y y' : closedPoints V}
    (h : f.left x.val = y.val) (h' : f.left x'.val = y'.val)
    (hL : (OrbitLimits.construction w nw).val.2.2.2.2.2.1 e x x') :
    (OrbitLimits.construction v nv).val.2.2.2.2.2.1 e y y' := by
  obtain ⟨j, z, -, -, -, hv, -, hw⟩ := OrbitLimits.exists_common_chart v nv w nw e
  obtain ⟨g, hg, hz⟩ := (hw x x').mp hL
  refine (hv y y').mpr ⟨g ≫ f, ?_, ?_⟩
  · rw [← Category.assoc, hg, orbit_comp_of_isModHom f h]
  · rw [← Category.assoc, ← Equiv.eq_symm_apply, ← closedPointEquiv_symm_comp f h', ← hz,
      Equiv.symm_apply_apply]

/-- For a proper equivariant morphism, a closed point of the source has no limit at an end exactly
when its image has none. -/
theorem OrbitLimits.mem_no_limit_iff_of_isProper [IsProper f.left] (e : Bool)
    {x : closedPoints W} {y : closedPoints V} (h : f.left x.val = y.val) :
    x ∈ (OrbitLimits.construction w nw).val.2.2.2.2.2.2.1 e ↔
      y ∈ (OrbitLimits.construction v nv).val.2.2.2.2.2.2.1 e := by
  obtain ⟨j, z, hj, hdense, hv, -, hw, -⟩ := OrbitLimits.exists_common_chart v nv w nw e
  rw [hv, hw, not_iff_not]
  have horb := orbit_comp_of_isModHom f h
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g ≫ f, by rw [← Category.assoc, hg, horb]⟩
  · rintro ⟨g, hg⟩
    have hA : IsIntegral (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).left :=
      inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Polynomial K))))
    have hG : Nonempty (𝐆).left := hdense.nonempty
    have hWs : W.IsSeparated := ⟨by rw [← Limits.terminal.comp_from w]; infer_instance⟩
    have hVs : V.IsSeparated := ⟨by rw [← Limits.terminal.comp_from v]; infer_instance⟩
    obtain ⟨g', h1, h2⟩ := exists_extension_of_isOpenImmersion (W := W) (V := V) f.left j.left
      (valuationRing_structureSheaf_stalk (Polynomial K)) g.left (orbit w x).left (by
        rw [← Over.comp_left, ← Over.comp_left, horb, hg])
    have h3 : g' ≫ w = (𝐀).hom := by
      have hf : f.left ≫ v = w := Over.w f
      have hg0 : g.left ≫ v = (𝐀).hom := Over.w g
      rw [← hf, ← Category.assoc, h2, hg0]
    exact ⟨Over.homMk g' h3, Over.OverMorphism.ext h1⟩

/-- For a proper equivariant morphism, the preimage of the open of points without limit at an end
is the open of points without limit at that end. -/
theorem OrbitLimits.representative_preimage_of_isProper [IsProper f.left] (e : Bool) (U : V.Opens)
    (hU : (OrbitLimits.construction v nv).val.2.2.2.2.2.2.2.1 e U) :
    (OrbitLimits.construction w nw).val.2.2.2.2.2.2.2.1 e (f.left ⁻¹ᵁ U) := by
  have hv : (OrbitLimits.construction v nv).val.2.2.2.2.2.2.1 e = {y | y.val ∈ U} := by
    obtain ⟨dv, hdv, -⟩ := OrbitLimits.construction v nv
    subst hdv
    exact hU
  have hw : (OrbitLimits.construction w nw).val.2.2.2.2.2.2.1 e =
      {x | x.val ∈ f.left ⁻¹ᵁ U} := by
    ext x
    obtain ⟨y, hy⟩ := exists_closedPoint_eq f x
    rw [OrbitLimits.mem_no_limit_iff_of_isProper nv nw f e hy, hv]
    change y.val ∈ U ↔ f.left x.val ∈ U
    rw [hy]
  clear hv hU
  obtain ⟨dw, hdw, -⟩ := OrbitLimits.construction w nw
  subst hdw
  exact hw

/-- The fixed component relation of the orbit limits in terms of points. -/
private theorem OrbitLimits.precedes_iff
    (F₁ F₂ : letI := ClosedPointAction.action v
      ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V))) :
    letI := ClosedPointAction.action v
    (OrbitLimits.construction v nv).val.2.2.2.2.2.2.2.2.2.2 F₁ F₂ ↔
      ∃ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) ∧
        (∃ y₁ : MulAction.fixedPoints Kˣ (closedPoints V), ConnectedComponents.mk y₁ = F₁ ∧
          (OrbitLimits.construction v nv).val.2.2.2.2.2.1 false x y₁.val) ∧
        (∃ y₂ : MulAction.fixedPoints Kˣ (closedPoints V), ConnectedComponents.mk y₂ = F₂ ∧
          (OrbitLimits.construction v nv).val.2.2.2.2.2.1 true x y₂.val) := by
  obtain ⟨dv, hdv, -⟩ := OrbitLimits.construction v nv
  subst hdv
  exact Iff.rfl

/-- Let `f` be an equivariant morphism such that every closed point over a fixed point is fixed.
If the target is quasi-elementary, so is the source. -/
theorem quasiElementary_of_isModHom
    (hfix : letI := ClosedPointAction.action v
      letI := ClosedPointAction.action w
      ∀ (x : closedPoints W) (y : closedPoints V), f.left x.val = y.val →
        y ∈ MulAction.fixedPoints Kˣ (closedPoints V) →
        x ∈ MulAction.fixedPoints Kˣ (closedPoints W))
    (h : quasiElementary v nv) : quasiElementary w nw := by
  let := ClosedPointAction.action v
  let := ClosedPointAction.action w
  rw [quasiElementary_iff_no_precedes] at h ⊢
  intro F₁ F₂ hF
  obtain ⟨x, hx, ⟨y₁, -, h₁⟩, ⟨y₂, -, h₂⟩⟩ := (OrbitLimits.precedes_iff nw F₁ F₂).mp hF
  have himage : ∀ (a : closedPoints W) (b : closedPoints V), f.left a.val = b.val →
      a ∈ MulAction.fixedPoints Kˣ (closedPoints W) →
      b ∈ MulAction.fixedPoints Kˣ (closedPoints V) := by
    intro a b hab ha u
    apply Subtype.ext
    rw [← left_smul_closedPoint f hab u, ha u, hab]
  obtain ⟨x', hx'⟩ := exists_closedPoint_eq f x
  obtain ⟨z₁, hz₁⟩ := exists_closedPoint_eq f y₁.val
  obtain ⟨z₂, hz₂⟩ := exists_closedPoint_eq f y₂.val
  exact h _ _ ((OrbitLimits.precedes_iff nv _ _).mpr ⟨x', fun hf => hx (hfix x x' hx' hf),
    ⟨⟨z₁, himage _ _ hz₁ y₁.property⟩, rfl,
      OrbitLimits.limit_of_isModHom nv nw f false hx' hz₁ h₁⟩,
    ⟨⟨z₂, himage _ _ hz₂ y₂.property⟩, rfl,
      OrbitLimits.limit_of_isModHom nv nw f true hx' hz₂ h₂⟩⟩)

end HodgeAtoms
