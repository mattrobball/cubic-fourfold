module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.affine_invariant_map
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.unique
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.dominant
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.good_quotient_lift
import HodgeAtoms.Nodes.«def».normalized_blow_up.invertible
import HodgeAtoms.Nodes.«def».normalized_blow_up.smooth_base_change
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.end_over_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.of_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.multiplicative_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The end quotients of a blown-up cobordism are normalized blow-ups

Let `B` be a normal variety with an action of the rank-one torus and affine good quotient `Q`, and
`B'` the equivariant normalized blow-up of the pullback of an ideal `J` on `Q`. The quotient of an
end of `B'` is the normalized blow-up, along the pullback of `J`, of the quotient of that end of `B`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- The equivariant normalized blow-up of the pullback of an ideal `J` on an affine good quotient
`Q` has the normalized blow-up of `Q` along `J` as affine good quotient. -/
private theorem exists_goodQuotient_blowUp (X Q X' : Over 𝐒) [IsIntegral X.left] [IsIntegral Q.left]
    [Stacks.AlgebraicGeometry.IsNormal X.left] [Stacks.AlgebraicGeometry.IsNormal Q.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Q.hom] [IsSeparated Q.hom]
    (actX : ModObj 𝔾 X) (actX' : ModObj 𝔾 X') (p : X ⟶ Q)
    (hp : actX.smul ≫ p = snd 𝔾 X ≫ p) (hgood : affineGoodQuotient 𝔾 X Q actX p hp)
    (f : X' ⟶ X) (hfe : IsModHom 𝔾 f) (J : Q.left.IdealSheafData)
    (hf : IsNormalizedBlowUp (J.comap p.left) f.left) :
    ∃ (N : Over 𝐒) (r : N ⟶ Q) (l : X' ⟶ N) (hl : actX'.smul ≫ l = snd 𝔾 X' ≫ l),
      IsSeparated N.hom ∧ LocallyOfFiniteType N.hom ∧ IsNormalizedBlowUp J r.left ∧
        l ≫ r = f ≫ p ∧ affineGoodQuotient 𝔾 X' N actX' l hl := by
  have hsurj : Surjective p.left := hgood.2.1
  obtain ⟨hX', hX'n, -⟩ := (isNormalizedBlowUp_iff _ _).mp hf
  obtain ⟨x₀, hx₀⟩ := hf.exists_notMem_support
  have hy₀ : p.left (f.left x₀) ∉ J.support := fun h =>
    hx₀ ((mem_support_comap p.left J (f.left x₀)).mpr h)
  obtain ⟨N, rN, hrN⟩ := exists_isNormalizedBlowUp Q.hom hy₀
  have hrNp : IsProper rN := hrN.isProper Q.hom
  have hfp : IsProper f.left := hf.isProper X.hom
  have hfd : IsDominant f.left := hf.isDominant
  have hgd : IsDominant (f.left ≫ p.left) := inferInstance
  have hX'ft : LocallyOfFiniteType X'.hom := by
    rw [← Over.w f]
    infer_instance
  have hX'N : IsLocallyNoetherian X'.left := LocallyOfFiniteType.isLocallyNoetherian X'.hom
  have hinvt : (J.comap (f.left ≫ p.left)).IsInvertible := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hf.isInvertible_comap
  obtain ⟨l, hl⟩ := hrN.exists_lift hX'n (f.left ≫ p.left) hinvt
  have hlw : l ≫ rN ≫ Q.hom = X'.hom := by
    rw [← Category.assoc, hl, Category.assoc, Over.w, Over.w]
  let r : Over.mk (rN ≫ Q.hom) ⟶ Q := Over.homMk rN rfl
  let l' : X' ⟶ Over.mk (rN ≫ Q.hom) := Over.homMk l hlw
  have hcomm : l' ≫ r = f ≫ p := Over.OverMorphism.ext hl
  obtain ⟨hl', hgood'⟩ := affineGoodQuotient_of_normalizedBlowUp_lift K X Q X' _ p hp hgood f J hf r
    hrN l' hcomm
  exact ⟨_, r, l', hl', inferInstanceAs (IsSeparated (rN ≫ Q.hom)),
    inferInstanceAs (LocallyOfFiniteType (rN ≫ Q.hom)), hrN, hcomm, hgood'⟩

omit [IsAlgClosed K] [CharZero K] in
/-- A morphism whose composite with an equivariant monomorphism is a composite of equivariant
morphisms is equivariant. -/
private theorem isModHom_of_comp_eq {G A B A' B' : Over 𝐒} [MonObj G] [ModObj G A] [ModObj G B]
    [ModObj G A'] [ModObj G B'] (g : A ⟶ B) (i : B ⟶ B') [Mono i] (hi : IsModHom G i) (j : A ⟶ A')
    (f : A' ⟶ B') (hj : IsModHom G j) (hf : IsModHom G f) (h : g ≫ i = j ≫ f) :
    IsModHom G g := by
  have h1 : ∀ {Y Z : Over 𝐒} [ModObj G Y] [ModObj G Z] (k : Y ⟶ Z), IsModHom G k →
      γ[G, Y] ≫ k = (G ◁ k) ≫ γ[G, Z] := fun k hk => hk.smul_hom
  refine ⟨(cancel_mono i).mp ?_⟩
  change (γ[G, A] ≫ g) ≫ i = ((G ◁ g) ≫ γ[G, B]) ≫ i
  rw [Category.assoc, h, ← Category.assoc, h1 j hj, Category.assoc, h1 f hf, Category.assoc,
    h1 i hi, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, h]

/-- The local rings of an open subscheme are integrally closed if those of the scheme are. -/
private theorem isNormal_opens {X : Scheme} [IsIntegral X] (U : X.Opens) [Nonempty U]
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegral U.toScheme ∧ ∀ z : U.toScheme, IsIntegrallyClosed (U.toScheme.presheaf.stalk z) :=
  ⟨isIntegral_of_isOpenImmersion U.ι, fun z =>
    have := h z.1
    IsIntegrallyClosed.of_equiv (U.stalkIso z).symm.commRingCatIsoToRingEquiv⟩

/-- A normalized blow-up precomposed with an isomorphism is a normalized blow-up. -/
private theorem IsNormalizedBlowUp.comp_isIso {X X' X'' : Scheme} [IsIntegral X]
    [Stacks.AlgebraicGeometry.IsNormal X] {I : X.IdealSheafData} {f : X' ⟶ X}
    (hf : IsNormalizedBlowUp I f) (e : X'' ⟶ X') [IsIso e] : IsNormalizedBlowUp I (e ≫ f) := by
  have h : IsPullback e (e ≫ f) f (𝟙 X) := IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have h1 := hf.of_isPullback h
  rwa [Scheme.IdealSheafData.comap_id] at h1

/-- Let `B` be a normal variety with an action of the rank-one torus and affine good quotient `Q`,
let `f : B' ⟶ B` be the equivariant normalized blow-up of the pullback of an ideal `J` on `Q`, and
let `P` and `P'` be geometric quotients of the sets of points without a limit at the end `e` in `B`
and in `B'`. Then `f` induces a unique morphism `P' ⟶ P`, and this morphism is the normalized blow-up
of the pullback of `J`. -/
theorem IsNormalizedBlowUp.exists_end_isNormalizedBlowUp {B B' : Scheme}
    (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b] (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
    (Q : Over (Spec (CommRingCat.of K))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] (p : Over.mk b ⟶ Q)
    (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      act.smul ≫ p = snd 𝔾 (Over.mk b) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk b) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)) p hp) (J : Q.left.IdealSheafData)
    {f : B' ⟶ B} (hf : IsNormalizedBlowUp (J.comap p.left) f) [IsIntegral B']
    [IsSeparated (f ≫ b)] [LocallyOfFiniteType (f ≫ b)] [QuasiCompact (f ≫ b)]
    (normal' : ∀ x : B', IsIntegrallyClosed (B'.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk (f ≫ b))]
    (hfe : IsModHom 𝐆 (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b)) (e : Bool)
    {U : B.Opens} (hU : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 e U)
    (stable : let := action b
      ∀ (u : Kˣ) (z : closedPoints B), z.val ∈ U → (u • z).val ∈ U)
    {P : Scheme} (y : P ⟶ Spec (CommRingCat.of K)) (π : Over.mk (U.ι ≫ b) ⟶ Over.mk y)
    (geometric : (quotients b normal).2.2.1 U stable y π) {U' : B'.Opens}
    (hU' : (OrbitLimits.construction (f ≫ b) normal').val.2.2.2.2.2.2.2.1 e U')
    (hUU' : U' = f ⁻¹ᵁ U)
    (stable' : let := action (f ≫ b)
      ∀ (u : Kˣ) (z : closedPoints B'), z.val ∈ U' → (u • z).val ∈ U')
    {P' : Scheme} (y' : P' ⟶ Spec (CommRingCat.of K)) (π' : Over.mk (U'.ι ≫ f ≫ b) ⟶ Over.mk y')
    (geometric' : (quotients (f ≫ b) normal').2.2.1 U' stable' y' π')
    (s : P ⟶ Q.left) (hs : π.left ≫ s = U.ι ≫ p.left) :
    ∃ fe : P' ⟶ P, (∀ g : P' ⟶ P,
      π'.left ≫ g = B'.homOfLE hUU'.le ≫ (f ∣_ U) ≫ π.left ↔ g = fe) ∧
        IsNormalizedBlowUp (J.comap s) fe := by
  subst hUU'
  obtain ⟨h𝔾s, h𝔾i⟩ := smooth_and_geometricallyIrreducible_gm K
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
  let act' := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (f ≫ b))
  have hfe' : IsModHom 𝔾 (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) :=
    Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _
  have hinv := invariant_of_gmToSplit p hp
  have haff : IsAffineHom p.left := hgood.1
  have i₁ : IsIntegral (Over.mk b).left := ‹IsIntegral B›
  have i₂ : LocallyOfFiniteType (Over.mk b).hom := ‹LocallyOfFiniteType b›
  have i₃ : Stacks.AlgebraicGeometry.IsNormal (Over.mk b).left := ⟨fun _ => inferInstance, normal⟩
  have i₄ : Stacks.AlgebraicGeometry.IsNormal Q.left := ⟨fun _ => inferInstance, fun z =>
    isIntegrallyClosed_stalk_of_affineGoodQuotient 𝔾 (Over.mk b) Q (act := act) normal p hp hgood z⟩
  have i₅ : Stacks.AlgebraicGeometry.IsNormal B := i₃
  -- the good quotient of the whole blow-up
  obtain ⟨Q', -, p', hp', hQ's, -, -, -, hgood'⟩ := exists_goodQuotient_blowUp (Over.mk b) Q
    (Over.mk (f ≫ b)) act act' p hp hgood (Over.homMk f rfl) hfe' J hf
  have haff' : IsAffineHom p'.left := hgood'.1
  -- the good quotients of the ends
  obtain ⟨⟨actU, hπ, hgoodU, hactU⟩, -⟩ :=
    affineGoodQuotient_of_geometricQuotient_of_no_limit b normal Q p hinv e hU stable y π geometric
  obtain ⟨⟨actU', hπ', hgoodU', hactU'⟩, -⟩ := affineGoodQuotient_of_geometricQuotient_of_no_limit
    (f ≫ b) normal' Q' p' (invariant_of_gmToSplit p' hp') e hU' stable' y' π' geometric'
  have j₁ : IsIntegral (Over.mk y).left := geometric.1
  have j₂ : IsSeparated (Over.mk y).hom := geometric.2.1
  have j₃ : LocallyOfFiniteType (Over.mk y).hom := geometric.2.2.1
  have j₄ : IsSeparated (Over.mk y').hom := geometric'.2.1
  have hne : Nonempty U := by
    obtain ⟨z⟩ : Nonempty (Over.mk y).left := inferInstance
    obtain ⟨x, -⟩ := hgoodU.2.1.surj z
    exact ⟨x⟩
  obtain ⟨hUi, hUn⟩ := isNormal_opens U normal
  have k₁ : IsIntegral (Over.mk (U.ι ≫ b)).left := hUi
  have k₂ : Stacks.AlgebraicGeometry.IsNormal (Over.mk (U.ι ≫ b)).left :=
    ⟨fun _ => inferInstance, hUn⟩
  have k₃ : LocallyOfFiniteType (Over.mk (U.ι ≫ b)).hom :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ b))
  have k₄ : LocallyOfFiniteType (Over.mk ((f ⁻¹ᵁ U).ι ≫ f ≫ b)).hom :=
    inferInstanceAs (LocallyOfFiniteType ((f ⁻¹ᵁ U).ι ≫ f ≫ b))
  have j₅ : Stacks.AlgebraicGeometry.IsNormal (Over.mk y).left := ⟨fun _ => inferInstance, fun z =>
    isIntegrallyClosed_stalk_of_affineGoodQuotient 𝔾 (Over.mk (U.ι ≫ b)) (Over.mk y) (act := actU)
      hUn π hπ hgoodU z⟩
  -- the restriction of the blow-up to the end
  let fE : Over.mk ((f ⁻¹ᵁ U).ι ≫ f ≫ b) ⟶ Over.mk (U.ι ≫ b) := Over.homMk (f ∣_ U) (by
    change (f ∣_ U) ≫ U.ι ≫ b = (f ⁻¹ᵁ U).ι ≫ f ≫ b
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc])
  let iE : Over.mk (U.ι ≫ b) ⟶ Over.mk b := Over.homMk U.ι rfl
  have hiE : Mono iE.left := inferInstanceAs (Mono U.ι)
  have hiE' : Mono iE := Over.mono_of_mono_left iE
  have hfE : IsModHom 𝔾 fE := isModHom_of_comp_eq fE iE hactU
    (Over.homMk (f ⁻¹ᵁ U).ι rfl : Over.mk ((f ⁻¹ᵁ U).ι ≫ f ≫ b) ⟶ Over.mk (f ≫ b))
    (Over.homMk f rfl) hactU' hfe' (Over.OverMorphism.ext (morphismRestrict_ι f U))
  have hblow : IsNormalizedBlowUp ((J.comap s).comap π.left) fE.left := by
    have h1 := hf.of_isPullback (isPullback_morphismRestrict f U).flip
    rw [← Scheme.IdealSheafData.comap_comp, ← hs, Scheme.IdealSheafData.comap_comp] at h1
    exact h1
  obtain ⟨N, r, l, hl, hNs, -, hr, hlr, hgoodN⟩ := exists_goodQuotient_blowUp (Over.mk (U.ι ≫ b))
    (Over.mk y) (Over.mk ((f ⁻¹ᵁ U).ι ≫ f ≫ b)) actU actU' π hπ hgoodU fE hfE (J.comap s) hblow
  obtain ⟨ε, hε⟩ := exists_iso_of_affineGoodQuotient K _ (Over.mk y') N actU' π' l hπ' hl hgoodU'
    hgoodN
  have hepi : Epi π'.left := epi_left_of_goodQuotient _ _ _ actU' π' hπ' hgoodU'
  have hfac : π'.left ≫ ε.hom.left ≫ r.left = B'.homOfLE le_rfl ≫ (f ∣_ U) ≫ π.left := by
    have h0 : B'.homOfLE (le_refl (f ⁻¹ᵁ U)) = 𝟙 _ := Scheme.homOfLE_rfl _ _
    have h1 : π' ≫ ε.hom ≫ r = fE ≫ π :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hε).trans hlr)
    exact (congrArg Over.Hom.left h1).trans
      ((congrArg (· ≫ (f ∣_ U) ≫ π.left) h0).trans (Category.id_comp _)).symm
  have hεiso : IsIso ε.hom.left := inferInstance
  exact ⟨ε.hom.left ≫ r.left, fun g => ⟨fun hg => (cancel_epi π'.left).mp (hg.trans hfac.symm),
    fun hg => hg ▸ hfac⟩, hr.comp_isIso ε.hom.left⟩

/-- Let `B` be a normal variety with an action of the rank-one torus and affine good quotient `Q`,
and let `P` be a geometric quotient of the set of points without a limit at the end `e`. The morphism
to `Q` induces a unique morphism `P ⟶ Q`. -/
theorem exists_end_morphism_to_goodQuotient {B : Scheme}
    (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b] (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
    (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom] (p : Over.mk b ⟶ Q)
    (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      act.smul ≫ p = snd 𝔾 (Over.mk b) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk b) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)) p hp) (e : Bool)
    {U : B.Opens} (hU : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 e U)
    (hne : (U : Set B).Nonempty)
    (stable : let := action b
      ∀ (u : Kˣ) (z : closedPoints B), z.val ∈ U → (u • z).val ∈ U)
    {P : Scheme} (y : P ⟶ Spec (CommRingCat.of K)) (π : Over.mk (U.ι ≫ b) ⟶ Over.mk y)
    (geometric : (quotients b normal).2.2.1 U stable y π) :
    ∃ s : P ⟶ Q.left, ∀ g : P ⟶ Q.left, π.left ≫ g = U.ι ≫ p.left ↔ g = s := by
  have haff : IsAffineHom p.left := hgood.1
  obtain ⟨r, -, hr⟩ := exists_comp_eq_of_geometricQuotient_of_no_limit b normal Q p hp hgood e hU hne
    stable y π geometric
  obtain ⟨⟨actU, hπ, hgoodU, -⟩, -⟩ := affineGoodQuotient_of_geometricQuotient_of_no_limit b normal Q
    p (invariant_of_gmToSplit p hp) e hU stable y π geometric
  have hepi : Epi π.left := epi_left_of_goodQuotient _ _ _ actU π hπ hgoodU
  have hr' : π.left ≫ r.left = U.ι ≫ p.left := congrArg Over.Hom.left hr
  exact ⟨r.left, fun g => ⟨fun hg => (cancel_epi π.left).mp (hg.trans hr'.symm),
    fun hg => hg ▸ hr'⟩⟩

end HodgeAtoms
