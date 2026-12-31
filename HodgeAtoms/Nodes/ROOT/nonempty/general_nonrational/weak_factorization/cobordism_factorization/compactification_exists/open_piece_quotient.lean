module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.local_on_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_of_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_of_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.translation_weight

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- Let `m : P ⟶ V` be an equivariant open immersion onto a stable open `U` of a normal variety, and
let `p : P ⟶ X` be an affine good quotient such that locally on `X` there is an invertible function
of weight one on `P`. Then `p` is a geometric quotient of `U`. -/
@[blueprint "geometric_quotient_of_open_immersion"]
theorem exists_geometricQuotient_of_openImmersion {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V]
    [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)) [ModObj 𝐆 (Over.mk v)]
    {P : Scheme} (w : P ⟶ 𝐒) [ModObj 𝐆 (Over.mk w)] (m : Over.mk w ⟶ Over.mk v) [IsModHom 𝐆 m]
    [IsOpenImmersion m.left] (U : V.Opens) (hU : (U : Set V) = Set.range m.left)
    (hne : (U : Set V).Nonempty)
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {X : Scheme} (x : X ⟶ 𝐒) [IsIntegral X] [IsSeparated x] [LocallyOfFiniteType x]
    [QuasiCompact x] (p : Over.mk w ⟶ Over.mk x)
    (hp : γ[𝐆, Over.mk w] ≫ p = snd 𝐆 (Over.mk w) ≫ p)
    (hgood : affineGoodQuotient 𝐆 (Over.mk w) (Over.mk x) inferInstance p hp)
    (H : ∀ y : X, ∃ (A : X.Opens) (h : Γ(P, p.left ⁻¹ᵁ A))
      (hle : (snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A) ≤
        (γ[𝐆, Over.mk w]).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)), y ∈ A ∧ IsAffineOpen A ∧
      p.left ⁻¹ᵁ A ≤ P.basicOpen h ∧
      (γ[𝐆, Over.mk w]).left.appLE (p.left ⁻¹ᵁ A)
          ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)) hle h =
        (fst 𝐆 (Over.mk w)).left.appLE ⊤ ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)) le_top
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk w)).left.appLE (p.left ⁻¹ᵁ A)
            ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)) le_rfl h) :
    ∃ p' : Over.mk (U.ι ≫ v) ⟶ Over.mk x,
      (quotients v normal).2.2.1 U stable x p' ∧
        ∀ {T : Scheme} (a : T ⟶ U.toScheme) (b : T ⟶ P), a ≫ U.ι = b ≫ m.left →
          a ≫ p'.left = b ≫ p.left := by
  let actU := openAction v U stable
  let iU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
  have hiU : IsModHom 𝐆 iU := openAction_equivariant v U stable
  have hUi : Nonempty U.toScheme := hne.to_subtype
  have hUint : IsIntegral U.toScheme := inferInstance
  let nl : U.toScheme ⟶ P := IsOpenImmersion.lift m.left U.ι (by
    rw [Scheme.Opens.range_ι, hU])
  have hnl : nl ≫ m.left = U.ι := IsOpenImmersion.lift_fac _ _ _
  let nr : P ⟶ U.toScheme := IsOpenImmersion.lift U.ι m.left (by
    rw [Scheme.Opens.range_ι, hU])
  have hnr : nr ≫ U.ι = m.left := IsOpenImmersion.lift_fac _ _ _
  have h12 : nl ≫ nr = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, hnr, hnl, Category.id_comp]
  have h21 : nr ≫ nl = 𝟙 _ := by
    rw [← cancel_mono m.left, Category.assoc, hnl, Category.id_comp]
    exact hnr
  let n : Over.mk (U.ι ≫ v) ⟶ Over.mk w := Over.homMk nl (by
    change nl ≫ w = U.ι ≫ v
    rw [← hnl, Category.assoc]
    exact congrArg (nl ≫ ·) (Over.w m).symm)
  let r : Over.mk w ⟶ Over.mk (U.ι ≫ v) := Over.homMk nr (by
    change nr ≫ U.ι ≫ v = w
    rw [← Category.assoc, hnr]
    exact Over.w m)
  have hrn : r ≫ n = 𝟙 _ := by ext1; exact h21
  have hnm : n ≫ m = iU := by ext1; exact hnl
  have hrU : r ≫ iU = m := by ext1; exact hnr
  have hmU : Mono iU := Over.mono_of_mono_left iU
  have hmm : Mono m := Over.mono_of_mono_left m
  have hm1 : γ[𝐆, Over.mk w] ≫ m = (𝐆 ◁ m) ≫ γ[𝐆, Over.mk v] := IsModHom.smul_hom
  have hm2 : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ iU = (𝐆 ◁ iU) ≫ γ[𝐆, Over.mk v] := IsModHom.smul_hom
  have hr : IsModHom 𝐆 r := ⟨by
    rw [← cancel_mono iU]
    refine (Category.assoc _ _ _).trans ?_
    rw [hrU]
    refine hm1.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((𝐆 ◁ r) ≫ ·) hm2.symm)
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hrU]⟩
  have hn1 : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ n = (𝐆 ◁ n) ≫ γ[𝐆, Over.mk w] := by
    rw [← cancel_mono m, Category.assoc, hnm, hm2, Category.assoc, hm1, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, hnm]
  have hp' : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ n ≫ p = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ n ≫ p := by
    rw [← Category.assoc, hn1, Category.assoc, hp, whiskerLeft_snd_assoc]
  have hisor : IsIso r.left := ⟨nl, h21, h12⟩
  have hgood' : affineGoodQuotient 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk x) actU (n ≫ p) hp' := by
    refine affineGoodQuotient_of_openCover 𝐆 (n ≫ p) hp' (I := PUnit) (fun _ => Over.mk w)
      (fun _ => Over.mk x) (fun _ => inferInstance) (fun _ => p) (fun _ => hp) (fun _ => hgood)
      (fun _ => r) (fun _ => hr) (fun _ => 𝟙 _) (fun z => ⟨⟨⟩, z, rfl⟩) fun _ => ?_
    refine IsPullback.of_vert_isIso ⟨?_⟩
    have h1 : r ≫ n ≫ p = p := by rw [← Category.assoc, hrn, Category.id_comp]
    exact (Category.comp_id _).trans (congrArg Over.Hom.left h1).symm
  refine ⟨n ≫ p, geometricQuotient_of_affineGoodQuotient_of_isUnit v normal U stable x (n ≫ p) hp'
    hgood' fun y => ?_, fun {T} a b hab => ?_⟩
  · obtain ⟨A, h, hle, hyA, hA, hbas, hh⟩ := H y
    refine ⟨A, 1, nl.appLE (p.left ⁻¹ᵁ A) ((n ≫ p).left ⁻¹ᵁ A) le_rfl h, hyA, hA, one_ne_zero,
      ?_, fun u hu => ?_⟩
    · intro z hz
      have h1 : nl z ∈ P.basicOpen h := hbas hz
      have h2 := Scheme.basicOpen_appLE nl ((n ≫ p).left ⁻¹ᵁ A) (p.left ⁻¹ᵁ A) le_rfl h
      exact h2.ge ⟨hz, h1⟩
    · have ht : (translation (U.ι ≫ v) u).hom ≫ n = n ≫ (translation w u).hom := by
        rw [translation_eq, translation_eq, TauCeti.comp_translation_hom,
          ← Category.id_comp (TauCeti.translation (Over.mk (U.ι ≫ v)) _).hom,
          TauCeti.comp_translation_hom, Hom.smul_def, Hom.smul_def, Category.assoc, hn1,
          lift_whiskerLeft_assoc, Category.id_comp]
      have hu' : p.left ⁻¹ᵁ A ≤ (translation w u).hom.left ⁻¹ᵁ (p.left ⁻¹ᵁ A) := by
        have h1 : (translation w u).hom ≫ p = p := by
          rw [translation_eq, ← Category.id_comp (TauCeti.translation (Over.mk w) _).hom,
            TauCeti.comp_translation_hom, Hom.smul_def, Category.assoc, hp, lift_snd_assoc,
            Category.id_comp]
        intro z hz
        have h2 : p.left ((translation w u).hom.left z) = p.left z :=
          (Scheme.Hom.comp_apply _ _ _).symm.trans
            (congrArg (fun f : Over.mk w ⟶ Over.mk x => f.left z) h1)
        exact (congrArg (· ∈ A) h2).mpr hz
      rw [zpow_one]
      exact appLE_appLE_of_comp w (U.ι ≫ v) nl (Over.w n) le_rfl (translation w u).hom.left
        (translation (U.ι ≫ v) u).hom.left (congrArg Over.Hom.left ht) hu' hu (read (u : K))
        (translation_appLE_of_weight_one w _ h hle hh u hu')
  · have h1 : a ≫ nl = b := by
      rw [← cancel_mono m.left, Category.assoc, hnl, hab]
    exact (Category.assoc a nl p.left).symm.trans (congrArg (· ≫ p.left) h1)

end HodgeAtoms
