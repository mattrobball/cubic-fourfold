module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_torifying_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.glued_good_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.end_over_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.of_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_torifying_open.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.quotient_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.semi_invariant_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.tangent_characters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_cobordism.charts

/-!
# The canonical lift of an end of the lifted cobordism, from geometric quotients
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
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

/-- The restriction of a morphism to the preimage of an open set, followed by the inclusion. -/
private theorem homOfLE_restrict_ι {B B' : Scheme} (f : B' ⟶ B) (U : B.Opens) (U' : B'.Opens)
    (h : U' ≤ f ⁻¹ᵁ U) : (B'.homOfLE h ≫ (f ∣_ U)) ≫ U.ι = U'.ι ≫ f := by
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]

/-- The local rings of an open subscheme are integrally closed if those of the scheme are. -/
private theorem isIntegrallyClosed_stalk_opens {X : Scheme} (U : X.Opens)
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (z : U.toScheme) :
    IsIntegrallyClosed (U.toScheme.presheaf.stalk z) := by
  have := h z.1
  exact IsIntegrallyClosed.of_equiv (U.stalkIso z).symm.commRingCatIsoToRingEquiv

/-- The morphism to an affine good quotient of an integral scheme is an epimorphism. -/
private theorem epi_left_of_affineGoodQuotient {E P : Over 𝐒} (act : ModObj 𝔾 E) (p : E ⟶ P)
    (hp : act.smul ≫ p = snd 𝔾 E ≫ p) (hgood : affineGoodQuotient 𝔾 E P act p hp) : Epi p.left := by
  have h1 : Surjective p.left := hgood.2.1
  exact epi_of_surjective_of_injective_app p.left fun O =>
    (affineGoodQuotient_sectionwise 𝔾 E P p (congrArg Over.Hom.left hp) hgood O).1

/-- Two commutative squares can be composed. -/
private theorem comp_eq_of_squares {C : Type*} [Category C] {E' B' P' Q' B Q : C} {π' : E' ⟶ P'}
    {r' : P' ⟶ Q'} {i' : E' ⟶ B'} {p' : B' ⟶ Q'} {rQ : Q' ⟶ Q} {g : B' ⟶ B} {p : B ⟶ Q}
    (h₁ : π' ≫ r' = i' ≫ p') (h₂ : p' ≫ rQ = g ≫ p) : π' ≫ r' ≫ rQ = i' ≫ g ≫ p := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- Three commutative squares can be composed. -/
private theorem comp_eq_of_three_squares {C : Type*} [Category C] {E' E B' B P' P Q : C}
    {π' : E' ⟶ P'} {k : P' ⟶ P} {l : E' ⟶ E} {π : E ⟶ P} {r : P ⟶ Q} {i : E ⟶ B} {p : B ⟶ Q}
    {i' : E' ⟶ B'} {g : B' ⟶ B} (h₁ : π' ≫ k = l ≫ π) (h₂ : π ≫ r = i ≫ p)
    (h₃ : l ≫ i = i' ≫ g) : π' ≫ k ≫ r = i' ≫ g ≫ p := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, h₃, Category.assoc]

/-- Let `B` be a smooth variety with an effective action of the rank-one torus and good quotient
`Q`, let `J` be an ideal on `Q` whose pullback `I` is, over affine opens of `Q`, the product of the
ideals generated by the functions of weights `c j`, let `f : B' ⟶ B` be the equivariant normalized
blow-up of `I`, with good quotient `Q'`, and let `Q'` be the normalized blow-up of `Q` along `J`.
Let `P` and `P'` be geometric quotients of the sets of points without a limit at the end `e` in `B`
and in `B'`, such that the induced morphism `fe : P' ⟶ P` is the normalized blow-up along the
pullback of `J`. Then `P'` has a canonical toroidal lift `h : Z ⟶ P'` for the image of the points
outside the support of `I`, and `Z` is toroidal over `Q'` for these points and their image. -/
theorem IsNormalizedBlowUp.exists_lift_of_geometricQuotient {B B' : Scheme}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b] [Smooth b] (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk b)]
    (effective : ∀ u : ℂˣ, (translation b u).hom = 𝟙 (Over.mk b) → u = 1)
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] (p : Over.mk b ⟶ Q)
    (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      act.smul ≫ p = snd 𝔾 (Over.mk b) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk b) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)) p hp) {N : ℕ} (c : Fin N → ℤ)
    (hc : (torificIdeals ℂ).2.2.1 B b N c) (J : Q.left.IdealSheafData) {I : B.IdealSheafData}
    (hJI : J.comap p.left = I)
    (hideal : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      have : IsAffineHom p.left := hgood.1
      ∀ (T : Q.left.Opens) (hT : IsAffineOpen T) (V : Over 𝐒) [IsAffine V.left]
      [ModObj 𝔾 V] (i : V ⟶ Over.mk b) [IsModHom 𝔾 i] [IsOpenImmersion i.left]
      (_ : i.left ''ᵁ ⊤ = p.left ⁻¹ᵁ T) (h : ⊤ ≤ i.left ⁻¹ᵁ p.left ⁻¹ᵁ T),
      (I.ideal ⟨p.left ⁻¹ᵁ T, hT.preimage p.left⟩).map (i.left.appLE _ ⊤ h).hom =
        ∏ j, Ideal.span {a | IsWeightFunction ℂ V (c j) a})
    {f : B' ⟶ B} (hf : IsNormalizedBlowUp I f) [IsIntegral B'] [IsSeparated (f ≫ b)]
    [LocallyOfFiniteType (f ≫ b)] [QuasiCompact (f ≫ b)]
    (normal' : ∀ x : B', IsIntegrallyClosed (B'.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk (f ≫ b))]
    (hfe : IsModHom 𝐆 (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b))
    (Q' : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q'.left] [IsSeparated Q'.hom]
    [LocallyOfFiniteType Q'.hom] [QuasiCompact Q'.hom] (p' : Over.mk (f ≫ b) ⟶ Q')
    (hp' : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (f ≫ b))
      act.smul ≫ p' = snd 𝔾 (Over.mk (f ≫ b)) ≫ p')
    (hgood' : affineGoodQuotient 𝔾 (Over.mk (f ≫ b)) Q'
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk (f ≫ b))) p' hp')
    (hsat : have : IsAffineHom p.left := hgood.1
      ∀ (T : Q.left.affineOpens), ∀ m ∈ I.ideal ⟨p.left ⁻¹ᵁ T.1, T.2.preimage p.left⟩,
      (∀ (u : ℂˣ) (hle : p.left ⁻¹ᵁ T.1 ≤ (translation b u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ T.1),
        (translation b u).hom.left.appLE _ _ hle m =
          B.presheaf.map (homOfLE le_top).op (b.appTop (read ((u ^ (∑ j, c j) : ℂˣ) : ℂ))) * m) →
      ∃ D : Q'.left.Opens, IsAffineOpen D ∧ p'.left.base ⁻¹' (D : Set Q'.left) =
        generatorLocus I f ⟨p.left ⁻¹ᵁ T.1, T.2.preimage p.left⟩ m)
    (rQ : Q' ⟶ Q) (hrQ : IsNormalizedBlowUp J rQ.left)
    (hpQ : p' ≫ rQ = (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ p) (e : Bool)
    {U U₂ : B.Opens} (hU : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 e U)
    (hU₂ : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 (!e) U₂)
    (hne : (U : Set B).Nonempty) (hne₂ : (U₂ : Set B).Nonempty)
    (stable : let := action b
      ∀ (u : ℂˣ) (z : closedPoints B), z.val ∈ U → (u • z).val ∈ U)
    {P : Scheme} (y : P ⟶ Spec (CommRingCat.of ℂ)) (π : Over.mk (U.ι ≫ b) ⟶ Over.mk y)
    (geometric : (quotients b normal).2.2.1 U stable y π) {U' : B'.Opens}
    (hU' : (OrbitLimits.construction (f ≫ b) normal').val.2.2.2.2.2.2.2.1 e U')
    (hne' : (U' : Set B').Nonempty) (hUU' : U' = f ⁻¹ᵁ U)
    (stable' : let := action (f ≫ b)
      ∀ (u : ℂˣ) (z : closedPoints B'), z.val ∈ U' → (u • z).val ∈ U')
    {P' : Scheme} (y' : P' ⟶ Spec (CommRingCat.of ℂ)) (π' : Over.mk (U'.ι ≫ f ≫ b) ⟶ Over.mk y')
    (geometric' : (quotients (f ≫ b) normal').2.2.1 U' stable' y' π')
    (s : P ⟶ Q.left) (hs : π.left ≫ s = U.ι ≫ p.left) (fe : P' ⟶ P)
    (hfeπ : π'.left ≫ fe = B'.homOfLE hUU'.le ≫ (f ∣_ U) ≫ π.left)
    (hblow : IsNormalizedBlowUp (J.comap s) fe) [IsIntegral (Over.mk y').left]
    [IsSeparated (Over.mk y').hom] [LocallyOfFiniteType (Over.mk y').hom]
    [QuasiCompact (Over.mk y').hom] (Utor : (Over.mk y').left.Opens)
    (hUtor : (Utor : Set (Over.mk y').left) =
      π'.left '' {z : U'.toScheme | z.val ∈ canonicalTorifyingOpen I f}) :
    ∃ r' : Over.mk y' ⟶ Q',
      π' ≫ r' = (Over.homMk U'.ι rfl : Over.mk (U'.ι ≫ f ≫ b) ⟶ Over.mk (f ≫ b)) ≫ p' ∧
      ∃ (Y Z : Over 𝐒) (_ : IsIntegral Z.left) (_ : IsSeparated Z.hom)
        (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom) (rho : Y ⟶ Over.mk y)
        (r₀ : Z ⟶ Y) (h : Z ⟶ Over.mk y'), IsCanonicalToroidalLiftSide (W := Over.mk y)
          (fun X => (Hironaka.Resolution.BRFunctor ℂ).seq X.obj.left) s J fe Utor rho r₀ h ∧
        ∃ hQ : IsOpen (p'.left '' (canonicalTorifyingOpen I f : Set B')),
          IsToroidalMorphism (h.left ⁻¹ᵁ Utor) ⟨_, hQ⟩ (h ≫ r') := by
  subst hJI
  have haff : IsAffineHom p.left := hgood.1
  have haff' : IsAffineHom p'.left := hgood'.1
  have hsurj' : Surjective p'.left := hgood'.2.1
  obtain ⟨h𝔾s, h𝔾i⟩ := smooth_and_geometricallyIrreducible_multiplicativeGroupScheme
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
  let act' := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (f ≫ b))
  have hfe' : IsModHom 𝔾 (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) :=
    Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _
  have hinv := invariant_of_gmToSplit p hp
  have hinv' := invariant_of_gmToSplit p' hp'
  have j₁ : IsIntegral (Over.mk b).left := ‹IsIntegral B›
  have hQn : Stacks.AlgebraicGeometry.IsNormal Q.left :=
    isNormal_of_affineGoodQuotient_multiplicativeGroupScheme (Over.mk b) Q normal p hp hgood
  -- the two ends
  obtain ⟨⟨actU, hπ, hgoodU, hactU⟩, hlocU⟩ :=
    affineGoodQuotient_of_geometricQuotient_of_no_limit b normal Q p hinv e hU stable y π geometric
  obtain ⟨⟨actU', hπ', hgoodU', -⟩, -⟩ := affineGoodQuotient_of_geometricQuotient_of_no_limit
    (f ≫ b) normal' Q' p' hinv' e hU' stable' y' π' geometric'
  obtain ⟨r, hrsep, hr⟩ := exists_comp_eq_of_geometricQuotient_of_no_limit b normal Q p hp hgood e
    hU hne stable y π geometric
  obtain ⟨r', -, hr'⟩ := exists_comp_eq_of_geometricQuotient_of_no_limit (f ≫ b) normal' Q' p' hp'
    hgood' e hU' hne' stable' y' π' geometric'
  have hepi : Epi π.left := epi_left_of_affineGoodQuotient actU π hπ hgoodU
  have hepi' : Epi π'.left := epi_left_of_affineGoodQuotient actU' π' hπ' hgoodU'
  have hepiO : Epi π' := Over.epi_of_epi_left π'
  have hsurjπ' : Surjective π'.left := hgoodU'.2.1
  have hrs : r.left = s := (cancel_epi π.left).mp ((congrArg Over.Hom.left hr).trans hs.symm)
  subst hrs
  let iE : Over.mk (U.ι ≫ b) ⟶ Over.mk b := Over.homMk U.ι rfl
  let iE' : Over.mk (U'.ι ≫ f ≫ b) ⟶ Over.mk (f ≫ b) := Over.homMk U'.ι rfl
  have hiE : IsOpenImmersion iE.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hactU₂ : IsModHom 𝔾 iE := hactU
  have hι := homOfLE_restrict_ι f U U' hUU'.le
  let fE : Over.mk (U'.ι ≫ f ≫ b) ⟶ Over.mk (U.ι ≫ b) :=
    Over.homMk (B'.homOfLE hUU'.le ≫ (f ∣_ U)) (by
      change (B'.homOfLE hUU'.le ≫ (f ∣_ U)) ≫ U.ι ≫ b = U'.ι ≫ f ≫ b
      rw [← Category.assoc, hι, Category.assoc])
  have hfE : fE ≫ iE = iE' ≫ (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) :=
    Over.OverMorphism.ext hι
  have hfeπ' : π'.left ≫ fe = fE.left ≫ π.left := hfeπ.trans (Category.assoc _ _ _).symm
  let feO : Over.mk y' ⟶ Over.mk y := Over.homMk fe ((cancel_epi π'.left).mp (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y) hfeπ').trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (fE.left ≫ ·) (Over.w π)).trans ?_)
    exact (Over.w fE).trans (Over.w π').symm))
  have hfeO : π' ≫ feO = fE ≫ π := Over.OverMorphism.ext hfeπ'
  have hcomp : π' ≫ feO ≫ r = iE' ≫ (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ p :=
    comp_eq_of_three_squares hfeO hr hfE
  have hr'Q : r' ≫ rQ = feO ≫ r :=
    (cancel_epi π').mp ((comp_eq_of_squares hr' hpQ).trans hcomp.symm)
  -- the points outside the support
  have hkey : ∀ z : U'.toScheme,
      π'.left z ∈ Utor ↔ feO.left (π'.left z) ∉ (J.comap r.left).support := by
    have h1 : ∀ z : U'.toScheme, feO.left (π'.left z) ∉ (J.comap r.left).support ↔
        z.val ∈ canonicalTorifyingOpen (J.comap p.left) f := fun z => by
      have h2 : r.left (feO.left (π'.left z)) = p.left (f z.val) := by
        exact congrArg (fun g : Over.mk (U'.ι ≫ f ≫ b) ⟶ Q => g.left z) hcomp
      rw [mem_canonicalTorifyingOpen, mem_support_comap, mem_support_comap, h2]
    intro z
    rw [h1]
    constructor
    · intro hz
      obtain ⟨z', hz', hzz'⟩ := (Set.ext_iff.mp hUtor (π'.left z)).mp hz
      rw [← h1, ← hzz', h1]
      exact hz'
    · exact fun hz => (Set.ext_iff.mp hUtor (π'.left z)).mpr ⟨z, hz, rfl⟩
  have j₂ : IsIntegral (Over.mk y).left := geometric.1
  have j₃ : IsSeparated (Over.mk y).hom := geometric.2.1
  have j₄ : LocallyOfFiniteType (Over.mk y).hom := geometric.2.2.1
  have j₅ : QuasiCompact (Over.mk y).hom := geometric.2.2.2.1
  have j₆ : IsIntegral (Over.mk (U.ι ≫ b)).left := by
    have : Nonempty U := hne.to_subtype
    have h : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    exact h
  have hPn := isIntegrallyClosed_stalk_of_affineGoodQuotient 𝔾 (Over.mk (U.ι ≫ b)) (Over.mk y)
    (act := actU) (isIntegrallyClosed_stalk_opens U normal) π hπ hgoodU
  have hPn' : TauCeti.AlgebraicGeometry.IsNormalScheme (Over.mk y).left :=
    ⟨fun _ => inferInstance, hPn⟩
  have j₇ : IsLocallyNoetherian B' := LocallyOfFiniteType.isLocallyNoetherian (f ≫ b)
  have j₈ : QuasiCompact (Over.mk (U'.ι ≫ f ≫ b)).hom :=
    inferInstanceAs (QuasiCompact (U'.ι ≫ f ≫ b))
  have j₉ : LocallyOfFiniteType (Over.mk (U'.ι ≫ f ≫ b)).hom :=
    inferInstanceAs (LocallyOfFiniteType (U'.ι ≫ f ≫ b))
  have k₁ : IsIntegral (Over.mk (f ≫ b)).left := ‹IsIntegral B'›
  have k₂ : LocallyOfFiniteType (Over.mk (f ≫ b)).hom := ‹LocallyOfFiniteType (f ≫ b)›
  have k₃ : QuasiCompact (Over.mk (f ≫ b)).hom := ‹QuasiCompact (f ≫ b)›
  have hst := fun T : Q.left.Opens => stable_preimage_of_invariant b Q p hinv T
  exact ⟨r', hr', IsNormalizedBlowUp.exists_lift_end b normal Q p hp hgood
    (eq_one_of_translation_eq_id_of_gmToSplit b rfl effective) rfl hinv e hU hU₂ hne hne₂
    (Over.mk (U.ι ≫ b)) (Over.mk y) iE U.opensRange_ι π hπ hgoodU r hr
    (fun O hO d h _ ht hb => hlocU O hO d h ht hb) c J (Over.mk (f ≫ b)) Q' p' hp' hgood'
    (Over.homMk f rfl) hf hideal
    (fun T hT V _ _ i hi _ hiO h m hm hwt => hsat ⟨T, hT⟩ m hm fun u hle =>
      translation_appLE_of_chart b _ (hst T) V i hi hiO h hwt u hle)
    (fun V _ _ i hi _ n z w hz h _ hh hhz q k =>
      exists_zpow_eq_of_coversTangentCharacters b c hc V i hi z w hz h hh hhz q k)
    hPn rQ hrQ hpQ (Over.mk (U'.ι ≫ f ≫ b)) (Over.mk y') iE' π' fE hfE feO hfeO hblow r' hr' hr'Q
    (canonicalTorifyingOpen (J.comap p.left) f) (mem_canonicalTorifyingOpen _ _) Utor
    fun z => by
      obtain ⟨z, rfl⟩ := π'.left.surjective z
      exact hkey z⟩

end HodgeAtoms
