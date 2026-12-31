module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.semi_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Good quotients from nonvanishing loci of semi-invariant functions

Let the rank-one torus act on `X` with an invariant morphism to a separated scheme `Q`. If `X` is
covered by affine nonvanishing loci of functions over affine opens of `Q` that have nonzero weights
of one sign, then `X` has an affine good quotient, separated over `Q`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- Let the rank-one torus act on `X` with an invariant morphism `ω : X ⟶ Q` to a separated
scheme. Let `h j` be functions over affine opens `T j` of `Q` that every translation by `u`
multiplies by `u ^ d j`, where the `d j` are nonzero and have the same sign, and whose
nonvanishing loci are affine and cover `X` in the sense that every point over `T i` lies in the
nonvanishing locus of some `h j` with `T j = T i`. Then `X` has an affine good quotient, separated
over `Q`, for which these loci are the preimages of affine opens. -/
theorem exists_affineGoodQuotient_of_semiInvariant (φ : 𝐆ₘ ⟶ 𝐆) [IsMonHom φ] {X : Scheme}
    (x : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType x] [IsReduced X]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]
    (Q : Over (Spec (CommRingCat.of K))) [Q.left.IsSeparated] (ω : Over.mk x ⟶ Q)
    (hω : γ[𝐆, Over.mk x] ≫ ω = snd 𝐆 (Over.mk x) ≫ ω) {J : Type}
    (T : J → Q.left.Opens) (hT : ∀ j, IsAffineOpen (T j)) (d : J → ℤ)
    (hd : ∀ i j, 0 < d i * d j) (h : ∀ j, Γ(X, ω.left ⁻¹ᵁ T j))
    (hh : ∀ j (u : Kˣ)
      (hle : ω.left ⁻¹ᵁ T j ≤ (translation x u).hom.left ⁻¹ᵁ ω.left ⁻¹ᵁ T j),
      (translation x u).hom.left.appLE _ _ hle (h j) =
        X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d j : Kˣ) : K))) * h j)
    (haff : ∀ j, IsAffineOpen (X.basicOpen (h j))) (hcov : ∀ z, ∃ j, z ∈ X.basicOpen (h j))
    (hcov' : ∀ i z, ω.left z ∈ T i → ∃ j, T j = T i ∧ z ∈ X.basicOpen (h j)) :
    let act : ModObj 𝐆ₘ (Over.mk x) := Mod.scalarRestriction φ (Over.mk x)
    ∃ (Y : Over (Spec (CommRingCat.of K))) (p : Over.mk x ⟶ Y)
      (hp : act.smul ≫ p = snd 𝐆ₘ (Over.mk x) ≫ p) (r : Y ⟶ Q),
      affineGoodQuotient 𝐆ₘ (Over.mk x) Y act p hp ∧ p ≫ r = ω ∧ IsSeparated r.left ∧
      LocallyOfFiniteType Y.hom ∧
      ∀ j, ∃ A : Y.left.Opens, IsAffineOpen A ∧ p.left ⁻¹ᵁ A = X.basicOpen (h j) := by
  intro act
  have hωact : act.smul ≫ ω = snd 𝐆ₘ (Over.mk x) ≫ ω := by
    have h1 : act.smul = φ ▷ Over.mk x ≫ γ[𝐆, Over.mk x] := rfl
    rw [h1, Category.assoc, hω, whiskerRight_snd_assoc]
  have hagree : ∀ {O : X.Opens} {s : Γ(X, O)},
      SectionsAgree (γ[𝐆, Over.mk x]).left (snd 𝐆 (Over.mk x)).left s →
        SectionsAgree act.smul.left (snd 𝐆ₘ (Over.mk x)).left s := by
    intro O s hs
    refine hs.precomp (φ ▷ Over.mk x).left rfl ?_
    rw [← Over.comp_left, whiskerRight_snd]
  have hωτ : ∀ u y, ω.left ((translation x u).hom.left y) = ω.left y := fun u y =>
    congrArg (fun g : X ⟶ Q.left => g y)
      (congrArg Over.Hom.left (translation_comp_of_invariant x ω hω u))
  have hV : ∀ (O : Q.left.Opens) (u : Kˣ),
      ω.left ⁻¹ᵁ O ≤ (translation x u).hom.left ⁻¹ᵁ ω.left ⁻¹ᵁ O := by
    intro O u y hy
    change ω.left ((translation x u).hom.left y) ∈ O
    rw [hωτ]
    exact hy
  let U : J → X.Opens := fun j => X.basicOpen (h j)
  have hUle : ∀ j, U j ≤ ω.left ⁻¹ᵁ T j := fun j => X.basicOpen_le (h j)
  have hUs : ∀ j u, U j ≤ (translation x u).hom.left ⁻¹ᵁ U j := fun j =>
    basicOpen_le_preimage_translation x (hV (T j)) fun u => hh j u _
  have hstab : ∀ j, let := action x
      ∀ (u : Kˣ) (y : closedPoints X), y.val ∈ U j → (u • y).val ∈ U j := by
    intro j this u y hy
    rw [translation_apply]
    exact hUs j u hy
  let actU : ∀ j, ModObj 𝐆ₘ (Over.mk ((U j).ι ≫ x)) := fun j =>
    let := openAction x (U j) (hstab j)
    Mod.scalarRestriction φ (Over.mk ((U j).ι ≫ x))
  have hactU : ∀ j, let := actU j
      IsModHom 𝐆ₘ (Over.homMk (U j).ι rfl : Over.mk ((U j).ι ≫ x) ⟶ Over.mk x) := by
    intro j
    let := openAction x (U j) (hstab j)
    have := openAction_equivariant x (U j) (hstab j)
    exact Mod.scalarRestriction_hom φ _ _ _
  have hNex : ∀ j, ∃ (N : Over (Spec (CommRingCat.of K))) (q : Over.mk ((U j).ι ≫ x) ⟶ N)
      (hq : (actU j).smul ≫ q = snd 𝐆ₘ (Over.mk ((U j).ι ≫ x)) ≫ q),
      IsAffine N.left ∧ LocallyOfFiniteType N.hom ∧
        affineGoodQuotient 𝐆ₘ (Over.mk ((U j).ι ≫ x)) N (actU j) q hq := by
    intro j
    let := actU j
    have h1 : IsAffine (Over.mk ((U j).ι ≫ x)).left := haff j
    have h2 : LocallyOfFiniteType (Over.mk ((U j).ι ≫ x)).hom := by
      change LocallyOfFiniteType ((U j).ι ≫ x)
      infer_instance
    obtain ⟨N, q, hinv, h3, h4, -, h5⟩ :=
      exists_affineGoodQuotient_of_isAffine K (Over.mk ((U j).ι ≫ x))
    exact ⟨N, q, _, h3, h4, h5⟩
  choose N q hq hNaff hNlft hNgood using hNex
  obtain ⟨Y, p, hp, r, jN, hY, hpr, hsepr, hopen, hpb, hcovY⟩ :=
    @exists_separated_affineGoodQuotient_of_charts _ 𝐆ₘ (Over.mk x) Q _ act _ ω hωact J
      T hT U hUle hcov hcov' actU hactU N hNaff q hq hNgood
      (by
        intro i j
        obtain ⟨s, -, hsO, hs⟩ := exists_invariant_ratio x (hV (T i)) (hV (T j)) (hd i j)
          (fun u => hh i u _) (fun u => hh j u _) (O := U i ⊓ ω.left ⁻¹ᵁ T j)
          inf_le_left inf_le_right fun u y hy => ⟨hUs i u hy.1, hV (T j) u hy.2⟩
        refine ⟨s, hagree hs, hsO.trans ?_⟩
        rw [inf_assoc, inf_eq_right.mpr (hUle j)])
      (by
        intro i j hij
        have hij' : U i ≤ ω.left ⁻¹ᵁ T j := hij ▸ hUle i
        have hji' : U j ≤ ω.left ⁻¹ᵁ T i := hij ▸ hUle j
        obtain ⟨s, hs, hsO, hsa⟩ := exists_invariant_ratio x (hV (T i)) (hV (T j)) (hd i j)
          (fun u => hh i u _) (fun u => hh j u _) (O := U i) le_rfl hij' (hUs i)
        obtain ⟨t, ht, -, hta⟩ := exists_invariant_ratio x (hV (T j)) (hV (T i)) (hd j i)
          (fun u => hh j u _) (fun u => hh i u _) (O := U j) le_rfl hji' (hUs j)
        refine ⟨s, t, hagree hsa, hagree hta, hsO, ?_⟩
        have hres : ∀ {A B C : X.Opens} (hBA : B ≤ A) (hCB : C ≤ B) (a : Γ(X, A)),
            X.presheaf.map (homOfLE hCB).op (X.presheaf.map (homOfLE hBA).op a) =
              X.presheaf.map (homOfLE (hCB.trans hBA)).op a := by
          intro A B C hBA hCB a
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
        have h1 := congrArg (X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) hs
        have h2 := congrArg (X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op) ht
        rw [map_mul, map_pow, map_pow, hres, hres] at h1 h2
        have h3 := (Scheme.isUnit_res_of_le_basicOpen X (h j)
          (inf_le_right : U i ⊓ U j ≤ U j)).pow (d i).natAbs
        refine h3.mul_right_cancel ?_
        exact (mul_assoc _ _ _).trans
          (((congrArg (HMul.hMul _) h2).trans h1).trans (one_mul _).symm))
  refine ⟨Y, p, hp, r, hY, hpr, hsepr, ?_, fun j => ?_⟩
  · let 𝒰 : Y.left.OpenCover := Scheme.Cover.mkOfCovers J (fun j => (N j).left)
      (fun j => (jN j).left) hcovY hopen
    have hloc : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) 𝒰).mpr
      fun j => ?_
    change LocallyOfFiniteType ((jN j).left ≫ Y.hom)
    rw [Over.w]
    exact hNlft j
  · have := hopen j
    refine ⟨(jN j).left.opensRange, isAffineOpen_opensRange (jN j).left, ?_⟩
    ext z
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback c z hc
      have h1 : (U j).ι ((hpb j).isoPullback.inv y) = z := by
        rw [← Scheme.Hom.comp_apply, (hpb j).isoPullback_inv_snd, hy]
      rw [← h1]
      exact ((hpb j).isoPullback.inv y).2
    · intro hz
      exact ⟨(q j).left ⟨z, hz⟩,
        congrArg (fun k : (U j).toScheme ⟶ Y.left => k ⟨z, hz⟩) (hpb j).w⟩

end HodgeAtoms
