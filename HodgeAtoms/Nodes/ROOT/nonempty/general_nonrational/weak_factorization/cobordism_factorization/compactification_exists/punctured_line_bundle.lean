module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.punctured_chart
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.def.affine_good_quotient_gm.gluing.local_on_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.modObjRestrict_invariantOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.chart_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.punctured_line_bundle.weight_descent
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.Opens
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstant

public section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The punctured line bundle is a geometric quotient in the affine-good sense:
for a line bundle `p : L ⟶ X` with a section `s` (the zero section), a
`G`-action on `L` over `X` for which `p` is invariant, and an affine open
chart cover of `X` by affine-line charts over which the coordinate has
weight one and whose zero locus is the image of `s`, the restriction of `p`
to the complement of the zero section is an affine good quotient, and every
point of `X` has an affine neighbourhood over which a weight-one unit
function exists on the preimage, generating the preimage open. -/
theorem exists_unit_goodQuotient_puncturedLineBundle {L X : Over 𝐒} [ModObj 𝐆 L]
    (p : L ⟶ X) (hp : γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p)
    (s : X ⟶ L) (hs : s ≫ p = 𝟙 X)
    (charts : ∀ x : X.left, ∃ (D : X.left.Opens)
      (e : (p.left ⁻¹ᵁ D).toScheme ≅ AffineSpace PUnit D.toScheme),
      IsAffineOpen D ∧ x ∈ D ∧
      e.hom ≫ (AffineSpace PUnit D.toScheme ↘ D.toScheme) = p.left ∣_ D ∧
      (∃ (actD : ModObj 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)))
        (iD : Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom) ⟶ L),
        iD.left = (p.left ⁻¹ᵁ D).ι ∧
        (letI := actD;
          γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)] ≫ iD
            = (𝐆 ◁ iD) ≫ γ[𝐆, L]) ∧
        (letI := actD;
          (γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)]).left.appTop
              (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))
            = (fst 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
              * (snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)))) ∧
      ∀ (q : L.left) (hq : q ∈ p.left ⁻¹ᵁ D),
        q ∈ Set.range s.left ↔
          (⟨q, hq⟩ : (p.left ⁻¹ᵁ D).toScheme)
            ∉ (p.left ⁻¹ᵁ D).toScheme.basicOpen
              (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)))
    (O : L.left.Opens) (hO : (O : Set L.left) = (Set.range s.left)ᶜ)
    (actO : ModObj 𝐆 (Over.mk (O.ι ≫ L.hom)))
    (hactO : IsModHom 𝐆 (Over.homMk O.ι rfl : Over.mk (O.ι ≫ L.hom) ⟶ L)) :
    let p0 : Over.mk (O.ι ≫ L.hom) ⟶ X := Over.homMk O.ι rfl ≫ p
    ∃ hp0 : (letI := actO;
        γ[𝐆, Over.mk (O.ι ≫ L.hom)] ≫ p0
          = snd 𝐆 (Over.mk (O.ι ≫ L.hom)) ≫ p0),
      affineGoodQuotient 𝐆 (Over.mk (O.ι ≫ L.hom)) X actO p0 hp0 ∧
      ∀ x : X.left, ∃ (A : X.left.Opens) (h : Γ((Over.mk (O.ι ≫ L.hom)).left, p0.left ⁻¹ᵁ A)),
        x ∈ A ∧ IsAffineOpen A ∧ p0.left ⁻¹ᵁ A ≤ O.toScheme.basicOpen h ∧
        (letI := actO;
          (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left.appLE (p0.left ⁻¹ᵁ A)
              ((snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (p0.left ⁻¹ᵁ A))
              (le_of_eq (congrArg
                (fun f : (𝐆 ⊗ Over.mk (O.ι ≫ L.hom)).left ⟶ X.left =>
                  f ⁻¹ᵁ A) (congrArg Over.Hom.left hp0)).symm) h
            = (fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appLE ⊤
                ((snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (p0.left ⁻¹ᵁ A)) le_top
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
              * (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appLE (p0.left ⁻¹ᵁ A)
                ((snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (p0.left ⁻¹ᵁ A)) le_rfl h) := by
  classical
  intro p0
  letI := actO
  set iO : Over.mk (O.ι ≫ L.hom) ⟶ L := Over.homMk O.ι rfl with hiOdef
  have hiOleft : iO.left = O.ι := rfl
  have hp0def : p0 = iO ≫ p := rfl
  have hactOeq : γ[𝐆, Over.mk (O.ι ≫ L.hom)] ≫ iO = (𝐆 ◁ iO) ≫ γ[𝐆, L] :=
    IsModHom.smul_hom (f := iO)
  have hp0 : γ[𝐆, Over.mk (O.ι ≫ L.hom)] ≫ p0 = snd 𝐆 (Over.mk (O.ι ≫ L.hom)) ≫ p0 := by
    show γ[𝐆, Over.mk (O.ι ≫ L.hom)] ≫ (iO ≫ p) = snd 𝐆 (Over.mk (O.ι ≫ L.hom)) ≫ (iO ≫ p)
    rw [← Category.assoc, hactOeq, Category.assoc, hp, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
  have hOiff : ∀ q : L.left, q ∈ O ↔ q ∉ Set.range s.left := by
    intro q
    have h := congrArg (fun (T : Set L.left) => q ∈ T) hO
    simpa using h
  -- the chart data, fixed for every point of the base
  choose D e hDaff hxD heover hex hzeroD using charts
  choose actD iD hiDleft hequivD hweightD using hex
  set u : ∀ x, Γ((p.left ⁻¹ᵁ D x).toScheme, ⊤) := fun x =>
    (e x).hom.appTop (AffineSpace.coord (D x).toScheme PUnit.unit) with hudef
  set Ux : X.left → L.left.Opens := fun x => O ⊓ (p.left ⁻¹ᵁ D x) with hUxdef
  -- the punctured chart is contained in O
  have hbasicO : ∀ (x : X.left) (z : (p.left ⁻¹ᵁ D x).toScheme),
      z ∈ (p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x) → (p.left ⁻¹ᵁ D x).ι z ∈ O := by
    intro x z hz
    rw [hOiff]
    intro hzr
    have hq : (p.left ⁻¹ᵁ D x).ι z ∈ p.left ⁻¹ᵁ D x := by
      have h2 : z ∈ (p.left ⁻¹ᵁ D x).ι ⁻¹ᵁ (p.left ⁻¹ᵁ D x) := by
        rw [Scheme.Opens.ι_preimage_self]
        exact trivial
      exact h2
    exact (hzeroD x _ hq).mp hzr hz
  have hrangeU : ∀ x, Set.range (((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫
      (p.left ⁻¹ᵁ D x).ι) = (Ux x : Set L.left) := by
    intro x
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨hbasicO x z.val z.2, z.val.2⟩
    · rintro ⟨hqO, hqD⟩
      have hmem : (⟨q, hqD⟩ : (p.left ⁻¹ᵁ D x).toScheme) ∈
          (p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x) := by
        by_contra h
        exact (hOiff q).mp hqO ((hzeroD x q hqD).mpr h)
      exact ⟨⟨⟨q, hqD⟩, hmem⟩, rfl⟩
  have hrangeU' : ∀ x, Set.range (((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫
      (p.left ⁻¹ᵁ D x).ι) ⊆ Set.range O.ι := by
    intro x q hq
    rw [hrangeU x] at hq
    rw [Scheme.Opens.range_ι]
    exact hq.1
  -- the objects of the local chart cover
  set P : X.left → Over 𝐒 := fun x =>
    Over.mk (((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫ (p.left ⁻¹ᵁ D x).ι ≫ L.hom)
    with hPdef
  set N : X.left → Over 𝐒 := fun x => Over.mk ((D x).ι ≫ X.hom) with hNdef
  set jN : ∀ x, N x ⟶ X := fun x => Over.homMk (D x).ι rfl with hjNdef
  have hjNleft : ∀ x, (jN x).left = (D x).ι := fun x => rfl
  set pD : ∀ x, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom) ⟶ N x := fun x =>
    Over.homMk (p.left ∣_ D x) (by
      show p.left ∣_ D x ≫ (D x).ι ≫ X.hom = (p.left ⁻¹ᵁ D x).ι ≫ L.hom
      rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, p.w])
    with hpDdef
  have pDleft : ∀ x, (pD x).left = p.left ∣_ D x := fun x => rfl
  have hpDjN : ∀ x, pD x ≫ jN x = iD x ≫ p := by
    intro x
    apply Over.OverMorphism.ext
    show (p.left ∣_ D x) ≫ (D x).ι = (iD x).left ≫ p.left
    rw [hiDleft, AlgebraicGeometry.morphismRestrict_ι]
  -- the chart projection is invariant
  have hpD : ∀ x, (letI := actD x;
      γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)] ≫ pD x
        = snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)) ≫ pD x) := by
    intro x
    letI := actD x
    haveI : Mono (jN x) := Over.mono_of_mono_left (jN x)
    apply (cancel_mono (jN x)).mp
    calc γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)] ≫ pD x ≫ jN x
        = γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)] ≫ (iD x ≫ p) := by rw [hpDjN]
      _ = (γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)] ≫ iD x) ≫ p :=
          (Category.assoc _ _ _).symm
      _ = ((𝐆 ◁ iD x) ≫ γ[𝐆, L]) ≫ p := by rw [hequivD x]
      _ = (𝐆 ◁ iD x) ≫ (γ[𝐆, L] ≫ p) := Category.assoc _ _ _
      _ = (𝐆 ◁ iD x) ≫ (snd 𝐆 L ≫ p) := by rw [hp]
      _ = ((𝐆 ◁ iD x) ≫ snd 𝐆 L) ≫ p := (Category.assoc _ _ _).symm
      _ = (snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)) ≫ iD x) ≫ p := by
          rw [CartesianMonoidalCategory.whiskerLeft_snd]
      _ = snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)) ≫ (iD x ≫ p) :=
          Category.assoc _ _ _
      _ = snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)) ≫ pD x ≫ jN x := by rw [hpDjN]
      _ = snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)) ≫ pD x ≫ jN x := by rw [hpDjN]
  -- the punctured chart projection is an affine good quotient
  have hchart : ∀ x : X.left, ∃ (act0 : ModObj 𝐆 (P x))
      (iY : P x ⟶ Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom))
      (p0B : P x ⟶ N x) (hp0B : (letI := act0;
        γ[𝐆, P x] ≫ p0B = snd 𝐆 (P x) ≫ p0B)),
      iY.left = ((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ∧ p0B = iY ≫ pD x ∧
      (letI := act0;
        γ[𝐆, P x] ≫ iY = (𝐆 ◁ iY) ≫ γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)]) ∧
      affineGoodQuotient 𝐆 (P x) (N x) act0 p0B hp0B := by
    intro x
    letI := actD x
    exact affineGoodQuotient_puncturedChart (pD x) (hpD x) (e x) (heover x) (hweightD x)
  choose act0 iY p0B hp0B hiYleft hp0Beq hequivB hgoodB using hchart
  -- kappa: the inclusion of the punctured chart into O
  set κ : ∀ x, P x ⟶ Over.mk (O.ι ≫ L.hom) := fun x =>
    Over.homMk (IsOpenImmersion.lift O.ι
      (((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫ (p.left ⁻¹ᵁ D x).ι) (hrangeU' x))
      (by
        show IsOpenImmersion.lift O.ι _ _ ≫ (O.ι ≫ L.hom) =
          ((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫ (p.left ⁻¹ᵁ D x).ι ≫ L.hom
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
        exact Category.assoc _ _ _) with hκdef
  have hκleft : ∀ x, (κ x).left = IsOpenImmersion.lift O.ι
      (((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫ (p.left ⁻¹ᵁ D x).ι) (hrangeU' x) :=
    fun x => rfl
  have hκfac : ∀ x, (κ x).left ≫ O.ι =
      ((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫ (p.left ⁻¹ᵁ D x).ι := by
    intro x
    rw [hκleft x]
    exact IsOpenImmersion.lift_fac _ _ _
  have hκopen : ∀ x, IsOpenImmersion (κ x).left := fun x => by
    rw [hκleft x]
    infer_instance
  -- the action on kappa's source is the restriction of O's action
  have hκmod : ∀ x, (letI := act0 x; IsModHom 𝐆 (κ x)) := by
    intro x
    letI := act0 x
    haveI hmonoι : Mono O.ι := inferInstance
    haveI : Mono iO := Over.mono_of_mono_left iO
    have hκiO : κ x ≫ iO = iY x ≫ iD x := by
      apply Over.OverMorphism.ext
      show (κ x).left ≫ O.ι = (iY x).left ≫ (iD x).left
      rw [hκfac, hiYleft, hiDleft]
    have hκeqsmul : γ[𝐆, P x] ≫ κ x = (𝐆 ◁ κ x) ≫ γ[𝐆, Over.mk (O.ι ≫ L.hom)] := by
      apply (cancel_mono iO).mp
      calc (γ[𝐆, P x] ≫ κ x) ≫ iO
          = γ[𝐆, P x] ≫ (iY x ≫ iD x) := by rw [Category.assoc, hκiO]
        _ = (γ[𝐆, P x] ≫ iY x) ≫ iD x := (Category.assoc _ _ _).symm
        _ = ((𝐆 ◁ iY x) ≫ γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)]) ≫ iD x := by
            rw [hequivB x]
        _ = (𝐆 ◁ iY x) ≫ (γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)] ≫ iD x) :=
            Category.assoc _ _ _
        _ = (𝐆 ◁ iY x) ≫ ((𝐆 ◁ iD x) ≫ γ[𝐆, L]) := by rw [hequivD x]
        _ = ((𝐆 ◁ iY x) ≫ (𝐆 ◁ iD x)) ≫ γ[𝐆, L] := (Category.assoc _ _ _).symm
        _ = (𝐆 ◁ (iY x ≫ iD x)) ≫ γ[𝐆, L] := by rw [← MonoidalCategory.whiskerLeft_comp]
        _ = (𝐆 ◁ (κ x ≫ iO)) ≫ γ[𝐆, L] := by rw [hκiO]
        _ = ((𝐆 ◁ κ x) ≫ (𝐆 ◁ iO)) ≫ γ[𝐆, L] := by rw [MonoidalCategory.whiskerLeft_comp]
        _ = (𝐆 ◁ κ x) ≫ ((𝐆 ◁ iO) ≫ γ[𝐆, L]) := Category.assoc _ _ _
        _ = (𝐆 ◁ κ x) ≫ (γ[𝐆, Over.mk (O.ι ≫ L.hom)] ≫ iO) := by rw [hactOeq]
    exact ⟨hκeqsmul⟩
  -- the range of kappa is the intersection O ⊓ p⁻¹D
  have hκrangeSet : ∀ x (z : O.toScheme),
      z ∈ Set.range (κ x).left ↔ O.ι z ∈ ((Ux x : L.left.Opens) : Set L.left) := by
    intro x z
    constructor
    · rintro ⟨w, rfl⟩
      rw [show O.ι ((κ x).left w) = ((((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫
          (p.left ⁻¹ᵁ D x).ι) w) from congrArg (fun k => k w) (hκfac x)]
      exact (hrangeU x).le ⟨w, rfl⟩
    · intro hz
      rw [← hrangeU x] at hz
      obtain ⟨w, hw⟩ := hz
      refine ⟨w, ?_⟩
      apply O.isOpenEmbedding.injective
      calc O.ι ((κ x).left w) = ((((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫
            (p.left ⁻¹ᵁ D x).ι) w) := congrArg (fun k => k w) (hκfac x)
        _ = O.ι z := hw
  have hκU : ∀ x, (κ x).left.opensRange = p0.left ⁻¹ᵁ (D x) := by
    intro x
    ext z
    show z ∈ Set.range (κ x).left ↔ z ∈ p0.left ⁻¹ᵁ D x
    rw [show z ∈ Set.range (κ x).left ↔ O.ι z ∈ ((Ux x : L.left.Opens) : Set L.left)
      from hκrangeSet x z]
    show O.ι z ∈ ((Ux x : L.left.Opens) : Set L.left) ↔ p.left (O.ι z) ∈ D x
    exact ⟨fun h => h.2, fun h => ⟨by
      have h1 : O.ι z ∈ Set.range O.ι := ⟨z, rfl⟩
      rwa [Scheme.Opens.range_ι] at h1, h⟩⟩
  -- the pullback square of the chart cover
  haveI hjNopen : ∀ x, IsOpenImmersion (jN x).left := fun x => by
    rw [hjNleft x]
    infer_instance
  haveI hcopen : ∀ x, IsOpenImmersion (κ x).left := hκopen
  have hpull : ∀ x, IsPullback (p0B x).left (κ x).left (jN x).left p0.left := by
    intro x
    have hR : (p0B x).left ≫ (jN x).left = ((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫
        ((p.left ⁻¹ᵁ D x).ι ≫ p.left) := by
      rw [hp0Beq x, Over.comp_left, hiYleft x]
      show ((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫ (p.left ∣_ D x) ≫ (D x).ι = _
      rw [AlgebraicGeometry.morphismRestrict_ι]
    have hL : (κ x).left ≫ p0.left = ((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫
        ((p.left ⁻¹ᵁ D x).ι ≫ p.left) := by
      have h1 : p0.left = O.ι ≫ p.left := rfl
      rw [h1]
      calc (κ x).left ≫ (O.ι ≫ p.left)
          = ((κ x).left ≫ O.ι) ≫ p.left := (Category.assoc _ _ _).symm
        _ = (((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫ (p.left ⁻¹ᵁ D x).ι) ≫ p.left := by
            rw [hκfac]
        _ = ((p.left ⁻¹ᵁ D x).toScheme.basicOpen (u x)).ι ≫
              ((p.left ⁻¹ᵁ D x).ι ≫ p.left) := Category.assoc _ _ _
    refine IsOpenImmersion.isPullback (p0B x).left (κ x).left (D x).ι p0.left ?_ ?_
    · exact hL.trans hR.symm
    · rw [Scheme.Opens.opensRange_ι]
      exact (hκU x).symm
  -- assemble the good quotient on the whole of O
  have hmain : affineGoodQuotient 𝐆 (Over.mk (O.ι ≫ L.hom)) X actO p0 hp0 := by
    exact affineGoodQuotient_of_openCover (G := 𝐆) (W := Over.mk (O.ι ≫ L.hom)) (Y := X)
      p0 hp0 (I := X.left) P N act0 p0B hp0B hgoodB κ hκmod jN
      (fun z => ⟨z, ⟨z, hxD z⟩, rfl⟩) hpull
  -- the open on which the weight-one unit lives
  set U : ∀ x, O.toScheme.Opens := fun x => p0.left ⁻¹ᵁ (D x) with hUdef
  set j : ∀ x, (P x).left ≅ (U x).toScheme := fun x =>
    IsOpenImmersion.isoOfRangeEq (κ x).left (U x).ι
      (by rw [Scheme.Opens.range_ι]; exact congrArg SetLike.coe (hκU x)) with hjdef
  have jfac : ∀ x, (j x).hom ≫ (U x).ι = (κ x).left := fun x =>
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  set u0 : ∀ x, Γ((P x).left, ⊤) := fun x => (iY x).left.appTop (u x) with hu0def
  set hsec : ∀ x, Γ(O.toScheme, U x) := fun x =>
    (U x).topIso.hom ((j x).inv.appTop (u0 x)) with hhsecdef
  have hu0unit : ∀ x, IsUnit (u0 x) := by
    intro x
    show IsUnit ((iY x).left.appTop (u x))
    rw [hiYleft x]
    exact Stacks.Kummer.isUnit_ι_appTop_basicOpen ((p.left ⁻¹ᵁ D x).toScheme) (u x)
  have hsecUnit : ∀ x, IsUnit (hsec x) := by
    intro x
    have h1 : IsUnit ((j x).inv.appTop (u0 x)) := (hu0unit x).map (j x).inv.appTop.hom.toMonoidHom
    exact h1.map (U x).topIso.hom.hom.toMonoidHom
  have hsecBasic : ∀ x, O.toScheme.basicOpen (hsec x) = U x := fun x =>
    AlgebraicGeometry.Scheme.basicOpen_of_isUnit (X := O.toScheme) (f := hsec x) (hsecUnit x)
  -- the weight-one equation
  have hweight : ∀ x, (letI := actO;
      (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left.appLE (U x)
          ((snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (U x))
          (le_of_eq (congrArg
            (fun f : (𝐆 ⊗ Over.mk (O.ι ≫ L.hom)).left ⟶ X.left =>
              f ⁻¹ᵁ D x) (congrArg Over.Hom.left hp0)).symm) (hsec x)
        = (fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appLE ⊤
            ((snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (U x)) le_top
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
          * (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appLE (U x)
            ((snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (U x)) le_rfl (hsec x)) := by
    intro x
    letI := act0 x
    letI := actD x
    haveI hkop : IsOpenImmersion (κ x).left := hκopen x
    haveI : IsOpenImmersion (𝐆 ◁ κ x).left :=
      (whiskerLeft_isOpenImmersion_range 𝐆 (κ x)).1
    have hkU : (⊤ : (P x).left.Opens) ≤ (κ x).left ⁻¹ᵁ (U x) := by
      rw [show U x = (κ x).left.opensRange from (hκU x).symm]
      exact le_of_eq (Scheme.Hom.preimage_opensRange (κ x).left).symm
    -- the section `hsec` restricts to the chart coordinate `u0` along `κ`
    have hk : (κ x).left.appLE (U x) ⊤ hkU (hsec x) = u0 x := by
      have hcomp := Scheme.Hom.appLE_comp_appLE (j x).hom (U x).ι (U x) ⊤ ⊤
        (le_of_eq (Scheme.Opens.ι_preimage_self (U := U x)).symm) le_top
      have hm := congrArg (fun m => m (hsec x)) hcomp
      simp only [CategoryTheory.comp_apply] at hm
      rw [Stacks.Smooth.opens_ι_appLE_top] at hm
      rw [show (U x).topIso.inv (hsec x) = (j x).inv.appTop (u0 x) from by
        rw [hhsecdef]
        exact CategoryTheory.Iso.hom_inv_id_apply _ _] at hm
      rw [Stacks.Smooth.appLE_top_top] at hm
      rw [show (j x).hom.appTop ((j x).inv.appTop (u0 x)) = u0 x from by
        rw [← CategoryTheory.comp_apply,
          ← Scheme.Hom.comp_appTop (f := (j x).hom) (g := (j x).inv),
          Iso.hom_inv_id, Scheme.Hom.id_appTop]
        rfl] at hm
      refine (congrArg (fun m => m (hsec x))
        (Stacks.Smooth.appLE_congr (jfac x).symm hkU ?_)).trans hm.symm
      rw [jfac x]
      exact hkU
    have hfc : (𝐆 ◁ κ x).left ≫ (fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left
        = (fst 𝐆 (P x)).left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_fst 𝐆 (κ x))
    -- the chart weight equation, pulled back to the punctured chart
    have h1 : (γ[𝐆, P x]).left.appTop (u0 x)
        = (𝐆 ◁ iY x).left.appTop
            ((γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)]).left.appTop (u x)) := by
      have heq := congrArg Over.Hom.left (hequivB x)
      have hL : (γ[𝐆, P x] ≫ iY x).left.appTop (u x)
          = (γ[𝐆, P x]).left.appTop (u0 x) := by
        rw [Over.comp_left, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply,
          hu0def]
      have hR : ((𝐆 ◁ iY x) ≫ γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)]).left.appTop
            (u x)
          = (𝐆 ◁ iY x).left.appTop
              ((γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)]).left.appTop (u x)) := by
        rw [Over.comp_left, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
      rw [← hL, heq, hR]
    have hfst : (𝐆 ◁ iY x).left.appTop
          ((fst 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1))
        = (fst 𝐆 (P x)).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
      rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
        show (𝐆 ◁ iY x).left ≫ (fst 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom))).left
          = (fst 𝐆 (P x)).left from
          congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_fst 𝐆 (iY x))]
    have hsnd : (𝐆 ◁ iY x).left.appTop
          ((snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom))).left.appTop (u x))
        = (snd 𝐆 (P x)).left.appTop (u0 x) := by
      rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
        show (𝐆 ◁ iY x).left ≫ (snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom))).left
          = (snd 𝐆 (P x)).left ≫ (iY x).left from
          congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd 𝐆 (iY x)),
        Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, hu0def]
    have hP : (γ[𝐆, P x]).left.appTop (u0 x)
        = (fst 𝐆 (P x)).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
          * (snd 𝐆 (P x)).left.appTop (u0 x) := by
      calc (γ[𝐆, P x]).left.appTop (u0 x)
          = (𝐆 ◁ iY x).left.appTop
              ((γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom)]).left.appTop (u x)) := h1
        _ = (𝐆 ◁ iY x).left.appTop
              ((fst 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom))).left.appTop
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
                * (snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D x).ι ≫ L.hom))).left.appTop (u x)) := by
            rw [hweightD x]
        _ = (fst 𝐆 (P x)).left.appTop
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
              * (snd 𝐆 (P x)).left.appTop (u0 x) := by
            rw [map_mul, hfst, hsnd]
    have hV : ((𝐆 ◁ κ x).left).opensRange
        = (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (U x) := by
      rw [show U x = (κ x).left.opensRange from (hκU x).symm]
      have hpb := (isPullback_whiskerLeft_snd 𝐆 (κ x)).map (Over.forget 𝐒)
      change IsPullback (𝐆 ◁ κ x).left (snd 𝐆 (P x)).left
        (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left (κ x).left at hpb
      exact (AlgebraicGeometry.Scheme.preimage_opensRange_of_isPullback hpb.flip).symm
    have hVa : (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (U x)
        ≤ (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left ⁻¹ᵁ (U x) := by
      have heq : (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left ⁻¹ᵁ (U x)
          = (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (U x) := by
        rw [show U x = p0.left ⁻¹ᵁ D x from rfl,
          ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
          show (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left ≫ p0.left
              = (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ≫ p0.left from
            congrArg Over.Hom.left hp0,
          Scheme.Hom.comp_preimage]
      rw [heq]
    exact appLE_eq_mul_of_openImmersion
      (k := (κ x).left) (f := (𝐆 ◁ κ x).left)
      (ha := (congrArg Over.Hom.left (IsModHom.smul_hom (f := κ x))).symm)
      (hb := congrArg Over.Hom.left
        (CartesianMonoidalCategory.whiskerLeft_snd 𝐆 (κ x)))
      (aO := (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left)
      (bO := (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left)
      (aP := (γ[𝐆, P x]).left) (bP := (snd 𝐆 (P x)).left)
      (c := (fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left)
      (U := U x) (hU := hκU x)
      (V := (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ (U x))
      (hV := hV) (hVa := hVa) (hVb := le_rfl)
      (h := hsec x) (chi := rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
      (hk := hkU)
      (hw := by
        have hχ : ((𝐆 ◁ κ x).left
              ≫ (fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left).appTop
              (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
            = (fst 𝐆 (P x)).left.appTop
              (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) :=
          congrArg (fun m => m.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)) hfc
        rw [hk, hχ]
        exact hP)
  exact ⟨hp0, hmain, fun x => ⟨D x, hsec x, hxD x, hDaff x, (hsecBasic x).symm ▸ le_rfl, hweight x⟩⟩

end HodgeAtoms
