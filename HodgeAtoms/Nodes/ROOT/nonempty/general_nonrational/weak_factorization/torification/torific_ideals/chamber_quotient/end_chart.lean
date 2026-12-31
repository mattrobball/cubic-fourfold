module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.chart_toric_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.end_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.monomial_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.quotient_over_chart
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-!
# The quotient of the points without a limit is étale locally toric over the good quotient
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of ℂ))

private theorem signed_pos_iff (e : Bool) (d : ℤ) :
    0 < (if e then 1 else -1 : ℤ) * d ↔ if e then 0 < d else d < 0 := by
  cases e <;> simp

private theorem signed_neg_iff (e : Bool) (d : ℤ) :
    (if e then 1 else -1 : ℤ) * d < 0 ↔ if !e then 0 < d else d < 0 := by
  cases e <;> simp

variable {X : Scheme} (x : X ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X] [IsSeparated x]
  [LocallyOfFiniteType x] [QuasiCompact x]
  (normal : ∀ z : X, IsIntegrallyClosed (X.presheaf.stalk z))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk x)]
  [actX : ModObj (Grp.X (multiplicativeGroupScheme ℂ)) (Over.mk x)]
  (Q : Over (Spec (CommRingCat.of ℂ))) [IsSeparated Q.hom] (q : Over.mk x ⟶ Q)
  [IsAffineHom q.left]

/-- Let `X` be a normal variety over `ℂ` with an action of `𝔾ₘ` and an invariant affine morphism
to `Q`, and let `U` be the open set of points without a limit at the end `e`, with good quotient `P`
over `Q`, such that the nonvanishing loci in `U` of semi-invariant functions of the right sign on
the preimages of affine opens of `Q` are preimages of affine opens of `P`. Suppose that over the
open subscheme `QV` of `Q` the morphism from `X` is the base change along an étale morphism `κ₀` of
the spectrum of the algebra of a finitely generated saturated monoid `S` of integral vectors over
that of its submonoid of weight zero. Then over `QV` the morphism from `P` to `Q` is the base
change along an étale morphism `κ` of a toric morphism which is an isomorphism over the torus, and
the points of the chart over the torus are those where all monomials are invertible. The target of
the toric morphism is isomorphic to the spectrum of the algebra of the submonoid, compatibly with
`κ₀` and `κ`, and its torus is the locus where all monomials are invertible. -/
theorem exists_toric_square_of_end
    (hactX : actX = Mod.scalarRestriction (gmHom).hom.hom (Over.mk x))
    (hq : γ[𝐆, Over.mk x] ≫ q = snd 𝐆 (Over.mk x) ≫ q) (e : Bool) {U U' : X.Opens}
    (hU : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 e U)
    (hU' : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 (!e) U')
    (hne : (U : Set X).Nonempty) (hne' : (U' : Set X).Nonempty)
    (E P : Over 𝐒) [IsIntegral P.left] [actE : ModObj 𝔾 E] (iE : E ⟶ Over.mk x) [IsModHom 𝔾 iE]
    [IsOpenImmersion iE.left] (hE : iE.left.opensRange = U) (p : E ⟶ P)
    (hp : actE.smul ≫ p = snd 𝔾 E ≫ p) (hgood : affineGoodQuotient 𝔾 E P actE p hp)
    (r : P ⟶ Q) [IsSeparated r.left] (hr : p ≫ r = iE ≫ q)
    (hloc : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(X, q.left ⁻¹ᵁ O)),
      (if e then 0 < d else d < 0) →
      (∀ (u : ℂˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation x u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
        (translation x u).hom.left.appLE _ _ hle h =
          X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d : ℂˣ) : ℂ))) * h) →
      X.basicOpen h ≤ U →
        ∃ D : P.left.Opens, IsAffineOpen D ∧ p.left ⁻¹ᵁ D = iE.left ⁻¹ᵁ X.basicOpen h)
    (V QV : Over 𝐒) [IsAffine V.left] [Nonempty V.left] [IsAffine QV.left] [ModObj 𝔾 V]
    (i : V ⟶ Over.mk x) [IsModHom 𝔾 i] [IsOpenImmersion i.left] (j : QV ⟶ Q)
    [IsOpenImmersion j.left] (π : V ⟶ QV) (hsq : IsPullback i.left π.left q.left j.left)
    {n : ℕ} (w : Fin n → ℤ) (hw : ∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1)
    {S S₀ : AddSubmonoid (Fin n → ℤ)} (L : Finset (Fin n → ℤ))
    (hL : ∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) (hgen : ∀ x, ∃ a ∈ S, a + x ∈ S) (h₀ : S₀ ≤ S)
    (hS₀ : ∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0)
    (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))) [Etale κ₀]
    (hκ₀ : κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QV.hom)
    (hχS : χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = V.hom)
    (hχsq : IsPullback χ π.left (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₀)
    (hχ : ∀ x : S, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
      (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) :
    ∃ (P' : Over 𝐒) (a : P' ⟶ QV) (k : P' ⟶ P) (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X)
      (O : Y₂.X.left.Opens) (θ : P'.left ⟶ Y₁.X.left) (κ : QV.left ⟶ Y₂.X.left),
      IsPullback k.left a.left r.left j.left ∧
      @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧
      (O : Set Y₂.X.left) = Set.range Y₂.embedding.left ∧ IsIso (τ.left ∣_ O) ∧
      (∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O) ∧
      IsProper τ.left ∧ IsPullback θ a.left τ.left κ ∧ Etale κ ∧ κ ≫ Y₂.X.hom = QV.hom ∧
      (∀ v, κ (π.left v) ∈ O ↔
        ∀ x : S, v ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
      ∃ e : Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀)) ⟶ Y₂.X.left, IsIso e ∧ κ₀ ≫ e = κ ∧
        ∀ y, e y ∈ O ↔ ∀ x : S₀, y ∈ (Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))).basicOpen
          (weightedSpecPullback (𝟙 _) (AddMonoidAlgebra.single x 1)) := by
  subst hactX
  let actX' : ModObj 𝔾 (Over.mk x) := Mod.scalarRestriction (gmHom).hom.hom (Over.mk x)
  have hfV : LocallyOfFiniteType V.hom := by
    rw [← Over.w i]
    exact inferInstanceAs (LocallyOfFiniteType (i.left ≫ x))
  -- the two morphisms are invariant
  have hq' : actX'.smul ≫ q = snd 𝔾 (Over.mk x) ≫ q := by
    change ((gmHom).hom.hom ▷ Over.mk x ≫ γ[𝐆, Over.mk x]) ≫ q = _
    rw [Category.assoc, hq, whiskerRight_snd_assoc]
  have hmj : Mono j := Over.mono_of_mono_left _
  have hsqO : i ≫ q = π ≫ j := Over.OverMorphism.ext hsq.w
  have hπ : γ[𝔾, V] ≫ π = snd 𝔾 V ≫ π := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, ← hsqO, ← Category.assoc,
      IsModHom.smul_hom, Category.assoc]
    refine (congrArg ((𝔾 ◁ i) ≫ ·) hq').trans ?_
    rw [whiskerLeft_snd_assoc]
  -- monomials at a point of the chart without a limit
  have hmon : ∀ (e' : Bool) {U₁ : X.Opens},
      (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 e' U₁ → ∀ z : V.left, i.left z ∈ U₁ →
      ∃ s : S, (if e' then 0 < ∑ k, (s : Fin n → ℤ) k * w k else ∑ k, (s : Fin n → ℤ) k * w k < 0) ∧
        z ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s 1)) := by
    intro e' U₁ hU₁ z hz
    obtain ⟨d, b, hd, hb, hzb⟩ :=
      exists_isWeightFunction_of_chart x normal Q q hq V QV i j π hsq inferInstance e' hU₁ hz
    obtain ⟨s, rfl, hs⟩ := exists_monomial_of_isWeightFunction (AddSubmonoid.inclusion h₀)
      (fun s : S => ∑ k, (s : Fin n → ℤ) k * w k) V QV π hπ χ hχS κ₀ hχsq hχ hb hzb
    exact ⟨s, hd, hs⟩
  -- the chart meets both open sets
  have hmeet : ∀ {U₁ : X.Opens}, (U₁ : Set X).Nonempty → ∃ z : V.left, i.left z ∈ U₁ := by
    intro U₁ h1
    obtain ⟨_, hz, z, rfl⟩ := nonempty_preirreducible_inter U₁.isOpen
      i.left.isOpenEmbedding.isOpen_range h1 (Set.range_nonempty _)
    exact ⟨z, hz⟩
  obtain ⟨z₁, hz₁⟩ := hmeet hne
  obtain ⟨z₂, hz₂⟩ := hmeet hne'
  obtain ⟨s₁, hs₁, -⟩ := hmon e hU z₁ hz₁
  obtain ⟨s₂, hs₂, -⟩ := hmon (!e) hU' z₂ hz₂
  obtain ⟨V', P', actV', p', hp', i', e', a, k, hgood', hi', oi', ok, hk, hpa, hpk, hei, hrange⟩ :=
    exists_quotient_over_chart 𝔾 hsq iE p hp hgood r hr
  have hrange' : ∀ z, z ∈ Set.range i'.left ↔ i.left z ∈ U := fun z => by
    rw [hrange, ← hE]
    rfl
  have hsa : IsSeparated a.left := MorphismProperty.of_isPullback hk inferInstance
  have hneP : Nonempty P'.left := by
    obtain ⟨y, -⟩ := (hrange' z₁).2 hz₁
    exact ⟨p'.left y⟩
  have hintP : IsIntegral P'.left := isIntegral_of_isOpenImmersion k.left
  -- semi-invariant functions on the chart
  have hsemi := fun (s : S) (hs : 0 < (if e then 1 else -1 : ℤ) * ∑ k, (s : Fin n → ℤ) k * w k) =>
    exists_semiInvariant_of_chart x normal Q q hq V QV i j π hsq inferInstance e hU
      ((signed_pos_iff e _).1 hs) (hχ s)
  have hloci : i'.left.opensRange =
      ⨆ s : {s : S // 0 < (if e then 1 else -1 : ℤ) * ∑ k, (s : Fin n → ℤ) k * w k},
        V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s.1 1)) := by
    ext z
    refine (hrange' z).trans (Iff.trans ⟨fun hz => ?_, ?_⟩ TopologicalSpace.Opens.mem_iSup.symm)
    · obtain ⟨s, hs, hsz⟩ := hmon e hU z hz
      exact ⟨⟨s, (signed_pos_iff e _).2 hs⟩, hsz⟩
    · rintro ⟨⟨s, hs⟩, hz⟩
      obtain ⟨h, -, h2, h3⟩ := hsemi s hs
      rw [← h2] at hz
      exact h3 hz
  have hsurj : Function.Surjective p.left :=
    (affineGoodQuotient_surjective 𝔾 E P p (congrArg Over.Hom.left hp) hgood).surj
  have haff : ∀ s : S, 0 < (if e then 1 else -1 : ℤ) * ∑ k, (s : Fin n → ℤ) k * w k →
      ∃ D : P'.left.Opens, IsAffineOpen D ∧ p'.left ⁻¹ᵁ D = i'.left ⁻¹ᵁ
        V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s 1)) := by
    intro s hs
    obtain ⟨h, h1, h2, h3⟩ := hsemi s hs
    obtain ⟨D, hD, hpD⟩ := hloc _ (isAffineOpen_opensRange j.left) _ h
      ((signed_pos_iff e _).1 hs) h1 h3
    have hDk : D ≤ k.left.opensRange := by
      rw [Stacks.Cech.opensRange_eq_preimage_of_isPullback hk.flip]
      intro y hy
      obtain ⟨z, rfl⟩ := hsurj y
      have hz : z ∈ iE.left ⁻¹ᵁ X.basicOpen h := hpD ▸ hy
      have h4 : q.left (iE.left z) ∈ j.left.opensRange := X.basicOpen_le h hz
      have h5 : r.left (p.left z) = q.left (iE.left z) :=
        congrArg (fun f : E.left ⟶ Q.left => f z) (congrArg Over.Hom.left hr)
      exact (congrArg (· ∈ j.left.opensRange) h5).mpr h4
    refine ⟨k.left ⁻¹ᵁ D, hD.preimage_of_isOpenImmersion _ hDk, ?_⟩
    have h6 : p'.left ≫ k.left = e'.left ≫ p.left := congrArg Over.Hom.left hpk
    have h7 : e'.left ≫ iE.left = i'.left ≫ i.left := congrArg Over.Hom.left hei
    rw [← Scheme.Hom.comp_preimage, h6, Scheme.Hom.comp_preimage, hpD,
      ← Scheme.Hom.comp_preimage, h7, Scheme.Hom.comp_preimage, h2]
  obtain ⟨Y₁, Y₂, τ, O, θ, κ, H⟩ := exists_toric_square_of_chart w hw L hL hgen h₀ hS₀
    (ε := if e then 1 else -1) (by cases e <;> simp)
    ⟨s₁, s₁.2, (signed_pos_iff e _).2 hs₁⟩ ⟨s₂, s₂.2, (signed_neg_iff e _).2 hs₂⟩
    V QV V' P' π p' hp' hgood' i' a hpa χ κ₀ hκ₀ hχsq hχ hloci haff
  exact ⟨P', a, k, Y₁, Y₂, τ, O, θ, κ, hk, H⟩

end HodgeAtoms
