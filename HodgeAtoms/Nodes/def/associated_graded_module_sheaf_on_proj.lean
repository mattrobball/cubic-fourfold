module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace TopCat AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

private theorem agms_smul_mem
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    {i j : ℕ} {r : R} {m : M}
    (hr : r ∈ 𝒜 i) (hm : m ∈ 𝓜 (j : ℤ)) :
    r • m ∈ 𝓜 ((i + j : ℕ) : ℤ) := by
  classical
  simpa only [Nat.cast_add, vadd_eq_add] using
    (SetLike.GradedSMul.smul_mem (standardHomogeneous_mem_integer i r hr) hm)

private theorem agms_res
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    {U V : Opens (ProjectiveSpectrum.top 𝒜)} (k : U ⟶ V)
    (f : ∀ y : V, LocalizedModule (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) M)
    (i : ℕ) (b : M) (t : R) (_hb : b ∈ 𝓜 (i : ℤ)) (_ht : t ∈ 𝒜 i)
    (h : ∀ y : V, t ∉ y.1.asHomogeneousIdeal)
    (w : ∀ y : V, f y = LocalizedModule.mk b ⟨t, h y⟩) :
    ∀ y : U, f (k y) = LocalizedModule.mk b ⟨t, h (k y)⟩ := by
  classical
  exact fun y => w (k y)

private theorem agms_zero_mem
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V)
      (j : V ⟶ U) (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
      (_ : t ∈ 𝒜 i) (h : ∀ y : V, t ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, ((0 : ∀ y : U, LocalizedModule (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) M)) (j y) = LocalizedModule.mk b ⟨t, h y⟩ := by
  classical
  intro x
  refine ⟨U, x.2, 𝟙 _, 0, 0, 1, zero_mem _,
    SetLike.one_mem_graded 𝒜, fun y => @Ideal.one_notMem R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime,
    fun y => ?_⟩
  exact (LocalizedModule.zero_mk _).symm


private theorem agms_add_mem
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a a' : ∀ y : U, LocalizedModule (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) M)
    (ha : ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V)
      (j : V ⟶ U) (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
      (_ : t ∈ 𝒜 i) (h : ∀ y : V, t ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, (a) (j y) = LocalizedModule.mk b ⟨t, h y⟩)
    (ha' : ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V)
      (j : V ⟶ U) (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
      (_ : t ∈ 𝒜 i) (h : ∀ y : V, t ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, (a') (j y) = LocalizedModule.mk b ⟨t, h y⟩) :
    ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V)
      (j : V ⟶ U) (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
      (_ : t ∈ 𝒜 i) (h : ∀ y : V, t ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, (fun y => a y + a' y) (j y) = LocalizedModule.mk b ⟨t, h y⟩ := by
  classical
  intro x
  obtain ⟨V, hxV, iV, i, b, t, hb, ht, h, w⟩ := ha x
  obtain ⟨V', hxV', iV', i', b', t', hb', ht', h', w'⟩ := ha' x
  have hb₁ : t' • b ∈ 𝓜 ((i + i' : ℕ) : ℤ) := by
    simpa only [Nat.add_comm] using agms_smul_mem 𝓜 ht' hb
  have hb₂ : t • b' ∈ 𝓜 ((i + i' : ℕ) : ℤ) := agms_smul_mem 𝓜 ht hb'
  refine ⟨V ⊓ V', ⟨hxV, hxV'⟩, homOfLE inf_le_left ≫ iV, i + i',
    t' • b + t • b', t * t', add_mem hb₁ hb₂, SetLike.mul_mem_graded ht ht',
    fun y => ((@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime).mul_mem
      (h ⟨y.1, y.2.1⟩) (h' ⟨y.1, y.2.2⟩)), fun y => ?_⟩
  have e := w ⟨y.1, y.2.1⟩
  have e' := w' ⟨y.1, y.2.2⟩
  change a (iV ⟨y.1, y.2.1⟩) = _ at e
  change a' (iV' ⟨y.1, y.2.2⟩) = _ at e'
  change a (iV ⟨y.1, y.2.1⟩) + a' (iV' ⟨y.1, y.2.2⟩) = _
  rw [e, e', LocalizedModule.mk_add_mk]
  congr 1


private theorem agms_smul
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (r : (Proj 𝒜).ringCatSheaf.obj.obj (op U))
    (a : ∀ y : U, LocalizedModule (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) M)
    (ha : ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V)
      (j : V ⟶ U) (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
      (_ : t ∈ 𝒜 i) (h : ∀ y : V, t ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, (a) (j y) = LocalizedModule.mk b ⟨t, h y⟩) :
    ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V)
      (j : V ⟶ U) (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
      (_ : t ∈ 𝒜 i) (h : ∀ y : V, t ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, (fun y => @SMul.smul _ _
      (LocalizedModule.smulOfIsLocalization
        (S := @Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)
        (T := Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime))
        (M := M))
      (((show (Proj.structureSheaf 𝒜).1.obj (op U) from r).1 y).val) (a y)) (j y) = LocalizedModule.mk b ⟨t, h y⟩ := by
  classical
  intro x
  obtain ⟨V, hxV, iV, i, b, t, hb, ht, h, w⟩ := ha x
  obtain ⟨V', hxV', iV', k, ⟨c, hc⟩, ⟨d, hd⟩, h', w'⟩ :=
    (show (Proj.structureSheaf 𝒜).1.obj (op U) from r).2 x
  refine ⟨V ⊓ V', ⟨hxV, hxV'⟩, homOfLE inf_le_left ≫ iV, k + i,
    c • b, d * t, agms_smul_mem 𝓜 hc hb, SetLike.mul_mem_graded hd ht,
    fun y => ((@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime).mul_mem
      (h' ⟨y.1, y.2.2⟩) (h ⟨y.1, y.2.1⟩)), fun y => ?_⟩
  have e := w ⟨y.1, y.2.1⟩
  have e' : (show (Proj.structureSheaf 𝒜).1.obj (op U) from r).1
      (iV ⟨y.1, y.2.1⟩) = _ := w' ⟨y.1, y.2.2⟩
  change a (iV ⟨y.1, y.2.1⟩) = _ at e
  change @SMul.smul _ _
    (LocalizedModule.smulOfIsLocalization
      (S := (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime))
      (T := Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)) (M := M))
    ((show (Proj.structureSheaf 𝒜).1.obj (op U) from r).1 (iV ⟨y.1, y.2.1⟩)).val
    (a (iV ⟨y.1, y.2.1⟩)) = _
  rw [e, e', HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  with_unfolding_all exact (LocalizedModule.mk'_smul_mk
    (T := Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime))
    c b ⟨d, h' ⟨y.1, y.2.2⟩⟩ ⟨t, h ⟨y.1, y.2.1⟩⟩)


private theorem agms_isSheaf
    {X : TopCat} {T : X → Type} (P : LocalPredicate T)
    (F : TopCat.Presheaf Ab X)
    (e : F ⋙ forget AddCommGrpCat ≅ (subsheafToTypes P).1) :
    TopCat.Presheaf.IsSheaf F := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) F).mpr ?_
  exact TopCat.Presheaf.isSheaf_of_iso e.symm (subsheafToTypes P).2

/-- The associated module sheaf on `Proj ℂ[x₀,…,x₅]`: sections are locally
homogeneous module fractions with numerator and denominator of equal degree.
The grading may have arbitrary negative pieces. Only nonnegative pieces enter a
single degree-zero fraction; clearing denominators recovers all standard charts.
This generalizes `Proj.twistingSheaf` from the shifts `R(n)` to arbitrary
internally graded modules. Chart localization and restriction are the existing
`associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization` and
`associatedGradedModuleSheafOnProjStandardOpenRestriction`; their descent is
`associatedGradedModuleSheafOnProjStandardOpenGluing`.

For a cubic quotient `A = R/(F)`, use the quotient map `Ideal.Quotient.mkₐ` and the mapped
grading `TauCeti.GradedAlgebra.quotientPiece` (a grading by
`TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece`). This applies
to `A` through its quotient `R`-action. Its interpretation as the pushforward of
`𝒪_{Proj A}` uses the existing `cubicHypersurfaceInclusion`; smoothness imposes
no additional condition on this construction. -/
@[blueprint "def.associated_graded_module_sheaf_on_proj"]
def associatedGradedModuleSheafOnProj
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜] : (Proj 𝒜).Modules := by
  classical
  let T : ProjectiveSpectrum.top 𝒜 → Type := fun x =>
    LocalizedModule (@Ideal.primeCompl R _ x.asHomogeneousIdeal.toIdeal x.isPrime) M
  let P₀ : PrelocalPredicate T :=
    { pred := fun {U} f => ∃ (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
          (_ : t ∈ 𝒜 i) (h : ∀ y : U, t ∉ y.1.asHomogeneousIdeal),
          ∀ y : U, f y = LocalizedModule.mk b ⟨t, h y⟩
      res := by
        intro _ _ k f hf
        obtain ⟨i, b, t, hb, ht, h, w⟩ := hf
        exact ⟨i, b, t, hb, ht, fun y => h (k y), agms_res 𝓜 k f i b t hb ht h w⟩ }
  let P : LocalPredicate T := P₀.sheafify
  let O := (Proj 𝒜).ringCatSheaf.obj
  -- a section `r` of `𝒪_X` over `U` acts through `y ↦ r(y) ∈ A_(y) ⊆ A_y`
  let φ : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ, O.obj U →+* (∀ y : U.unop, Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)) :=
    fun U =>
    { toFun := fun r y => ((show (Proj.structureSheaf 𝒜).1.obj U from r).1 y).val
      map_one' := funext fun _ => HomogeneousLocalization.val_one
      map_mul' := fun r r' => funext fun y =>
        HomogeneousLocalization.val_mul ((show (Proj.structureSheaf 𝒜).1.obj U from r).1 y)
          ((show (Proj.structureSheaf 𝒜).1.obj U from r').1 y)
      map_zero' := funext fun _ => HomogeneousLocalization.val_zero
      map_add' := fun r r' => funext fun y =>
        HomogeneousLocalization.val_add ((show (Proj.structureSheaf 𝒜).1.obj U from r).1 y)
          ((show (Proj.structureSheaf 𝒜).1.obj U from r').1 y) }
  letI : ∀ x : ProjectiveSpectrum.top 𝒜,
      Module (Localization (@Ideal.primeCompl R _ x.asHomogeneousIdeal.toIdeal x.isPrime)) (T x) :=
    fun x => LocalizedModule.moduleOfIsLocalization
  letI : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
      Module (∀ y : U.unop, Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime))
        (∀ y : U.unop, T y.1) := fun _ => Pi.module'
  letI : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ, Module (O.obj U) (∀ y : U.unop, T y.1) :=
    fun U => Module.compHom _ (φ U)
  -- Abstract the family and its module instances while constructing the presheaf.
  -- Otherwise nested-proof extraction repeatedly expands the local fraction data.
  let build (T : ProjectiveSpectrum.top 𝒜 → Type)
      [∀ x, AddCommGroup (T x)]
      [∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
        Module (O.obj U) (∀ y : U.unop, T y.1)]
      (hres : ∀ (U V : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
        (k : U ⟶ V) (r : O.obj U) (s : ∀ y : U.unop, T y.1) (y : V.unop),
        (r • s) (k.unop y) = (O.map k r • (fun z => s (k.unop z))) y)
      (Q : LocalPredicate T)
      (hz : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
        Q.pred (0 : ∀ y : U.unop, T y.1))
      (hadd : ∀ (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
        {a a' : ∀ y : U.unop, T y.1}, Q.pred a → Q.pred a' → Q.pred (a + a'))
      (hsmul : ∀ (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
        (r : O.obj U) (a : ∀ y : U.unop, T y.1), Q.pred a → Q.pred (r • a)) :
      (Proj 𝒜).Modules := by
      let N : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
          Submodule (O.obj U) (∀ y : U.unop, T y.1) := fun U =>
        { carrier := {f | Q.pred f}
          zero_mem' := hz U
          add_mem' := fun ha ha' => hadd U ha ha'
          smul_mem' := fun r {a} ha => hsmul U r a ha }
      let F : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ ⥤ Ab :=
        { obj := fun U => AddCommGrpCat.of (N U)
          map := fun {U V} k => AddCommGrpCat.ofHom
            { toFun := fun s => ⟨fun y => s.1 (k.unop y), Q.res k.unop s.1 s.2⟩
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      letI : ∀ U, Module (O.obj U) (F.obj U) :=
        fun U => inferInstanceAs (Module (O.obj U) (N U))
      let M : PresheafOfModules O := PresheafOfModules.ofPresheaf F (fun U V k r s => by
        apply Subtype.ext
        exact funext (hres U V k r s.1))
      exact ⟨M, by
        exact agms_isSheaf Q F
          (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))⟩
  exact build T (fun _ _ _ _ _ _ => rfl) P
    (fun U => by exact agms_zero_mem 𝓜 U.unop)
    (fun U {a a'} ha ha' => by exact agms_add_mem 𝓜 U.unop a a' ha ha')
    (fun U r a ha => by exact agms_smul 𝓜 U.unop r a ha)


end HodgeAtoms
