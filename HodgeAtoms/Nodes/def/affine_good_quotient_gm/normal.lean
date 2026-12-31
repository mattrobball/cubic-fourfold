module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed

/-!
# A good quotient of a normal variety is normal
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- A subring of an integrally closed domain that contains every quotient of its elements lying in
the domain is integrally closed. -/
private theorem isIntegrallyClosed_of_mul_mem_range {R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (φ : R →+* A) (hφ : Function.Injective φ)
    (h : ∀ b c, b ≠ 0 → φ b * c ∈ φ.range → c ∈ φ.range) : IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr fun {x} hx => ?_
  let g : R →+* FractionRing A := (algebraMap A (FractionRing A)).comp φ
  have hg : Function.Injective g := (IsFractionRing.injective A (FractionRing A)).comp hφ
  let F : FractionRing R →+* FractionRing A := IsFractionRing.lift (A := R) (g := g) hg
  have hF : ∀ r : R, F (algebraMap R (FractionRing R) r) = algebraMap A (FractionRing A) (φ r) :=
    fun r => IsFractionRing.lift_algebraMap hg r
  have hxA : IsIntegral A (F x) := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map φ, hp.map _, ?_⟩
    have h1 : (algebraMap A (FractionRing A)).comp φ = F.comp (algebraMap R (FractionRing R)) :=
      RingHom.ext fun r => (hF r).symm
    rw [Polynomial.eval₂_map, h1, ← Polynomial.hom_eval₂, hpx, map_zero]
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp inferInstance hxA
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R (FractionRing R) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb0
  have hbz : φ b * z = φ a := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, hz, ← hF, ← hF, ← map_mul, mul_div_cancel₀ _ hbK]
  obtain ⟨r, rfl⟩ := h b z hb0 ⟨a, hbz.symm⟩
  refine ⟨r, ?_⟩
  rw [eq_div_iff hbK, ← map_mul, mul_comm r b]
  exact congrArg _ (hφ ((map_mul φ b r).trans hbz))

/-- A morphism with a section is injective on functions. -/
private theorem app_injective_of_section {A B : Scheme.{u}} (f : A ⟶ B) (e : B ⟶ A)
    (h : e ≫ f = 𝟙 B) (O : B.Opens) : Function.Injective (f.app O) := by
  have h1 : IsIso ((e ≫ f).app O) := by
    rw [Scheme.Hom.congr_app h O]
    infer_instance
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso ((e ≫ f).app O)).1
  have h2 : ∀ t, (e ≫ f).app O t = e.app (f ⁻¹ᵁ O) (f.app O t) := fun t =>
    congrArg (fun k => k.hom t) (Scheme.Hom.comp_app e f O)
  exact (h2 a).trans ((congrArg _ hab).trans (h2 b).symm)

/-- Functions pulled back along a morphism that equalizes `f` and `g` have the same pullbacks along
`f` and `g`. -/
private theorem app_eq_appLE_of_comp_eq {A B C : Scheme.{u}} {f g : A ⟶ B} {p : B ⟶ C}
    (h : f ≫ p = g ≫ p) (O : C.Opens) (hle : f ⁻¹ᵁ p ⁻¹ᵁ O ≤ g ⁻¹ᵁ p ⁻¹ᵁ O) (s : Γ(C, O)) :
    f.app (p ⁻¹ᵁ O) (p.app O s) = g.appLE (p ⁻¹ᵁ O) _ hle (p.app O s) := by
  have h1 : p.app O ≫ f.app (p ⁻¹ᵁ O) = p.app O ≫ g.appLE (p ⁻¹ᵁ O) _ hle := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [h]
  exact congrArg (fun k => k.hom s) h1

/-- An affine good quotient of a normal integral scheme by a smooth group scheme with geometrically
irreducible fibres is normal. -/
theorem isIntegrallyClosed_stalk_of_affineGoodQuotient {S : Scheme.{u}} (G W Y : Over S) [GrpObj G]
    [Smooth G.hom] [GeometricallyIrreducible G.hom] [act : ModObj G W] [IsIntegral W.left]
    (hW : ∀ x : W.left, IsIntegrallyClosed (W.left.presheaf.stalk x)) [IsIntegral Y.left]
    (p : W ⟶ Y) (hp : act.smul ≫ p = snd G W ≫ p) (hgood : affineGoodQuotient G W Y act p hp)
    (y : Y.left) : IsIntegrallyClosed (Y.left.presheaf.stalk y) := by
  have hinv : (γ[G, W]).left ≫ p.left = (snd G W).left ≫ p.left := congrArg Over.Hom.left hp
  have haff : IsAffineHom p.left := hgood.1
  have hsurj : Surjective p.left := hgood.2.1
  have hsec := affineGoodQuotient_sectionwise G W Y p hinv hgood
  have h1 : Smooth (Limits.pullback.snd G.hom W.hom) := inferInstance
  have h2 : IsReduced (Limits.pullback G.hom W.hom) :=
    (Limits.pullback.snd G.hom W.hom).isReduced_of_smooth
  have h3 : IrreducibleSpace (Limits.pullback G.hom W.hom : Scheme.{u}) := inferInstance
  have h4 : IsIntegral (G ⊗ W).left := by
    change IsIntegral (Limits.pullback G.hom W.hom)
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨h3, h2⟩
  have he : ((λ_ W).inv ≫ (η[G] ▷ W)).left ≫ (γ[G, W]).left = 𝟙 W.left := by
    have h5 : ((λ_ W).inv ≫ (η[G] ▷ W)) ≫ γ[G, W] = 𝟙 W := by
      have h6 : (η[G] ▷ W) ≫ γ[G, W] = (λ_ W).hom := ModObj.one_smul (M := G) W
      rw [Category.assoc, h6, Iso.inv_hom_id]
    exact congrArg Over.Hom.left h5
  obtain ⟨P, hP, hyP, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.left.Opens) from trivial)
  obtain ⟨x, rfl⟩ := p.left.surjective y
  have hne : Nonempty P := ⟨⟨_, hyP⟩⟩
  have hne' : Nonempty (p.left ⁻¹ᵁ P) := ⟨⟨x, hyP⟩⟩
  have hne'' : Nonempty ((γ[G, W]).left ⁻¹ᵁ p.left ⁻¹ᵁ P) := by
    refine ⟨⟨((λ_ W).inv ≫ (η[G] ▷ W)).left x, ?_⟩⟩
    have h5 : (γ[G, W]).left (((λ_ W).inv ≫ (η[G] ▷ W)).left x) = x :=
      congrArg (fun k : W.left ⟶ W.left => k x) he
    exact (congrArg (· ∈ p.left ⁻¹ᵁ P) h5).mpr hyP
  have hA : IsIntegrallyClosed Γ(W.left, p.left ⁻¹ᵁ P) :=
    (hP.preimage p.left).isIntegrallyClosed_iff_forall_stalk.mpr fun z _ => hW z
  refine hP.isIntegrallyClosed_iff_forall_stalk.mp ?_ _ hyP
  refine isIntegrallyClosed_of_mul_mem_range (p.left.app P).hom (hsec P).1 ?_
  rintro b c hb ⟨a, ha⟩
  refine (hsec P).2 c ?_
  have hle : (γ[G, W]).left ⁻¹ᵁ p.left ⁻¹ᵁ P ≤ (snd G W).left ⁻¹ᵁ p.left ⁻¹ᵁ P :=
    le_of_eq (congrArg (fun h : (G ⊗ W).left ⟶ Y.left => h ⁻¹ᵁ P) hinv)
  have hb' := app_eq_appLE_of_comp_eq hinv P hle b
  have ha' := app_eq_appLE_of_comp_eq hinv P hle a
  have hb0 : (γ[G, W]).left.app (p.left ⁻¹ᵁ P) (p.left.app P b) ≠ 0 := by
    refine (map_ne_zero_iff _ (app_injective_of_section _ _ he _)).mpr ?_
    exact (map_ne_zero_iff _ (hsec P).1).mpr hb
  refine mul_left_cancel₀ hb0 ?_
  have ha₁ : p.left.app P a = p.left.app P b * c := ha
  rw [ha₁, map_mul, map_mul, ← hb'] at ha'
  exact ha'

end HodgeAtoms
