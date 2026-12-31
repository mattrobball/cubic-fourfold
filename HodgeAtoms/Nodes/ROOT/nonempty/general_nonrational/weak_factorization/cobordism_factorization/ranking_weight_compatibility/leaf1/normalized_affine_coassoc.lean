module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Oka.AlgebraicGeometry.Modules.QuasicoherentCover
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.pullback_cocycle_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_coassoc_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_cocycle_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_theta_delta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_scalar_coeff

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Opposite
open scoped MonObj TensorProduct

@[expose] public section

namespace HodgeAtoms

section
variable {R : Type} [CommRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))

/-- Pure triple-tensor step, extracted from the `hΘpure` checkpoint of run
opencode-1215-l4l4: applying the second tensor comparison and then the
canonical pullback-composition isomorphism to `κ (s ⊗ a) ⊗ b` gives the two
scalar sections (the second as given on `T`, the first mapped along `r`)
times the section pulled back along `r ≫ q`. -/
private theorem normalizedAffinePureTensor
    {X Y T : Scheme} (q : Y ⟶ X) (r : T ⟶ Y) (E : X.Modules) (U : X.Opens)
    {A : Type} [AddCommGroup A] [Module R A]
    [Module R Γ(E, U)]
    [Module R Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U)]
    [Module R Γ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E),
      r ⁻¹ᵁ (q ⁻¹ᵁ U))]
    (cY : A → Γ(Y, q ⁻¹ᵁ U)) (cT : A → Γ(T, r ⁻¹ᵁ (q ⁻¹ᵁ U)))
    (κ : (Γ(E, U) ⊗[R] A) ≃ₗ[R] Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U))
    (hκ : ∀ (s : Γ(E, U)) (a : A),
      κ (s ⊗ₜ[R] a) = cY a • q.pullbackSections E U s)
    (e_r : (Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U) ⊗[R] A) ≃ₗ[R]
      Γ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E),
        r ⁻¹ᵁ (q ⁻¹ᵁ U)))
    (he_r : ∀ (τ : Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U)) (b : A),
      e_r (τ ⊗ₜ[R] b) =
        cT b • r.pullbackSections ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) τ) :
    ∀ (s : Γ(E, U)) (a b : A),
      ((Scheme.Modules.pullbackComp r q).hom.app E).app (r ⁻¹ᵁ (q ⁻¹ᵁ U))
          (e_r (κ (s ⊗ₜ[R] a) ⊗ₜ[R] b)) =
        cT b • (r.app (q ⁻¹ᵁ U)).hom (cY a) •
          (r ≫ q).pullbackSectionsLE E U (r ⁻¹ᵁ (q ⁻¹ᵁ U)) le_rfl s := by
  intro s a b
  have e1sec : ((Scheme.Modules.pullbackComp r q).hom.app E).app (r ⁻¹ᵁ (q ⁻¹ᵁ U))
      (r.pullbackSections ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
        (q.pullbackSections E U s)) =
      (r ≫ q).pullbackSectionsLE E U (r ⁻¹ᵁ (q ⁻¹ᵁ U)) le_rfl s := by
    rw [← Scheme.Hom.pullbackSectionsLE_self]
    have hq : q.pullbackSections E U s =
        q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl s :=
      (Scheme.Hom.pullbackSectionsLE_self q E U s).symm
    rw [hq]
    show ((Scheme.Modules.pullbackComp r q).hom.app E).app (r ⁻¹ᵁ (q ⁻¹ᵁ U))
        ((r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
            (r ⁻¹ᵁ (q ⁻¹ᵁ U)) le_rfl)
          ((q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl) s)) = _
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom]
  have hsmul_app : ∀ (c : Γ(T, r ⁻¹ᵁ (q ⁻¹ᵁ U)))
      (x : Γ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E),
        r ⁻¹ᵁ (q ⁻¹ᵁ U))),
      ((Scheme.Modules.pullbackComp r q).hom.app E).app (r ⁻¹ᵁ (q ⁻¹ᵁ U)) (c • x) =
        c • (((Scheme.Modules.pullbackComp r q).hom.app E).app (r ⁻¹ᵁ (q ⁻¹ᵁ U)) x) :=
    fun c x => Scheme.Modules.Hom.app_smul _ c x
  have hinner : r.pullbackSections ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
        (cY a • q.pullbackSections E U s) =
      (r.app (q ⁻¹ᵁ U)).hom (cY a) •
        r.pullbackSections ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
          (q.pullbackSections E U s) :=
    map_smulₛₗ _ _ _
  rw [hκ s a, he_r, hinner]
  exact (hsmul_app _ _).trans
    ((congrArg (cT b • ·) (hsmul_app _ _)).trans
      (congrArg (cT b • (r.app (q ⁻¹ᵁ U)).hom (cY a) • ·) e1sec))

/-- Scalar product for the multiplication point: pulling a monomial back along
`m ≫ π` equals the product of its pullbacks along the two projections `pr1` and
`r ≫ π`, via `normalizedAffineScalarCoeff` at the two Over points whose product
is the multiplication point. -/
private theorem normalizedAffineScalM
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (pr1 : ((G ⊗ G) ⊗ Over.mk p).left ⟶ (G).left)
    (m r : ((G ⊗ G) ⊗ Over.mk p).left ⟶ (G ⊗ Over.mk p).left)
    (hpr1 : pr1 = ((fst (G ⊗ G) (Over.mk p) ≫ fst G G).left))
    (hmπ : m ≫ (fst G (Over.mk p)).left =
      ((μ[G] ▷ Over.mk p) ≫ fst G (Over.mk p)).left)
    (hr : r = ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)).left)
    (W : ((G ⊗ G) ⊗ Over.mk p).left.Opens)
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (c : R) :
    ((G ⊗ G) ⊗ Over.mk p).left.presheaf.map W.leTop.op
        ((m ≫ (fst G (Over.mk p)).left ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of H)).inv (MonoidAlgebra.single χ c))) =
      ((G ⊗ G) ⊗ Over.mk p).left.presheaf.map W.leTop.op
          ((pr1 ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of H)).inv (MonoidAlgebra.single χ c))) *
        ((G ⊗ G) ⊗ Over.mk p).left.presheaf.map W.leTop.op
          ((r ≫ (fst G (Over.mk p)).left ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of H)).inv (MonoidAlgebra.single χ 1))) := by
  have heqTopGen : ∀ {A B : Scheme} (h : A = B) (x : Γ(B, ⊤)),
      (eqToHom h).appTop x = h.symm ▸ x := by
    intro A B h x
    cases h
    simp [Scheme.Hom.id_appTop]
  let A : Over.mk ((G ⊗ G) ⊗ Over.mk p).hom ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R
        (TauCeti.SplitTorus.characterGroup (Fin 1))).X :=
    Over.homMk pr1 (by
      show pr1 ≫ (G).hom = ((G ⊗ G) ⊗ Over.mk p).hom
      rw [hpr1, Over.comp_left, Category.assoc, Over.w (fst G G),
        Over.w (fst (G ⊗ G) (Over.mk p))])
  let B : Over.mk ((G ⊗ G) ⊗ Over.mk p).hom ⟶
      (TauCeti.DiagonalizableGroup.groupScheme R
        (TauCeti.SplitTorus.characterGroup (Fin 1))).X :=
    Over.homMk (r ≫ (fst G (Over.mk p)).left) (by
      show (r ≫ (fst G (Over.mk p)).left) ≫ (G).hom = ((G ⊗ G) ⊗ Over.mk p).hom
      rw [hr, Category.assoc, Over.w (fst G (Over.mk p))]
      exact Over.w ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)))
  have hAB : A * B = Over.homMk (m ≫ (fst G (Over.mk p)).left) (by
      show (m ≫ (fst G (Over.mk p)).left) ≫ (G).hom = ((G ⊗ G) ⊗ Over.mk p).hom
      rw [hmπ, Over.comp_left, Category.assoc, Over.w (fst G (Over.mk p))]
      exact Over.w (μ[G] ▷ Over.mk p)) := by
    have hlift : CartesianMonoidalCategory.lift A B = fst (G ⊗ G) (Over.mk p) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
        apply Over.OverMorphism.ext
        exact hpr1
      · rw [CartesianMonoidalCategory.lift_snd]
        apply Over.OverMorphism.ext
        show (r ≫ (fst G (Over.mk p)).left) =
          ((fst (G ⊗ G) (Over.mk p)).left ≫ (snd G G).left)
        rw [hr, ← Over.comp_left, ← Over.comp_left]
        congr 1
        exact associator_hom_snd_fst G G (Over.mk p)
    rw [CategoryTheory.Hom.mul_def]
    apply Over.OverMorphism.ext
    show ((CartesianMonoidalCategory.lift A B).left ≫ (μ[G]).left) =
      m ≫ (fst G (Over.mk p)).left
    rw [hmπ, Over.comp_left, hlift, ← Over.comp_left, ← Over.comp_left]
    congr 1
    exact (whiskerRight_fst (μ[G]) (Over.mk p)).symm
  have key := normalizedAffineScalarCoeff (TauCeti.SplitTorus.characterGroup (Fin 1))
    A B χ c (W := W)
  rw [hAB] at key
  have heqTop : ∀ z : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)),
      (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z) =
        (TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
          ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z) :=
    fun z => heqTopGen _ _
  simp only [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply,
    heqTop]
  exact key

/-- The second affine tensor comparison along `r`: for the pullback square
`hrPB` of `r` over `Spec H`, sections of `F` over `q⁻¹U` tensor `H` identify
with sections of `r^*F` over `r⁻¹(q⁻¹U)`, by `τ ⊗ z ↦ z • r^*τ`. -/
private theorem normalizedAffineSecondComparison
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] (E : X.Modules)
    (q : (G ⊗ Over.mk p).left ⟶ X) (π : (G ⊗ Over.mk p).left ⟶ (G).left)
    (r : ((G ⊗ G) ⊗ Over.mk p).left ⟶ (G ⊗ Over.mk p).left)
    (pr1 : ((G ⊗ G) ⊗ Over.mk p).left ⟶ (G).left)
    (hpr1 : pr1 = ((fst (G ⊗ G) (Over.mk p) ≫ fst G G).left))
    (hr : r = ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)).left)
    (hGhom : (G).hom =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup (Fin 1))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (hPB : IsPullback q
      (π ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup (Fin 1)))) p
      (Spec.map (CommRingCat.ofHom (algebraMap R H))))
    (U : X.Opens) (hU : IsAffineOpen U)
    [E.IsQuasicoherent]
    :
    letI : ((G ⊗ G) ⊗ Over.mk p).left.Over (Spec (CommRingCat.of H)) :=
      ⟨pr1 ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup (Fin 1)))⟩
    letI : Module R Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U) :=
      Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
    letI : Module R Γ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E),
        r ⁻¹ᵁ (q ⁻¹ᵁ U)) :=
      Scheme.Modules.sectionsBaseModule R
        ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E))
        (r ⁻¹ᵁ (q ⁻¹ᵁ U))
    letI : Module H Γ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E),
        r ⁻¹ᵁ (q ⁻¹ᵁ U)) :=
      Scheme.Modules.sectionsBaseModule H
        ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E))
        (r ⁻¹ᵁ (q ⁻¹ᵁ U))
    ∃ e : (Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U) ⊗[R] H) ≃ₗ[R]
        Γ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback q).obj E),
          r ⁻¹ᵁ (q ⁻¹ᵁ U)),
      ∀ (τ : Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U)) (z : H),
        e (τ ⊗ₜ[R] z) =
          ((((G ⊗ G) ⊗ Over.mk p).left.baseRingToStructurePresheaf H).app
            (op (r ⁻¹ᵁ (q ⁻¹ᵁ U)))) z •
            r.pullbackSections ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) τ := by
  let hg : (G).left = Spec (CommRingCat.of H) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
  let T : Scheme := ((G ⊗ G) ⊗ Over.mk p).left
  letI : T.Over S := ⟨((G ⊗ G) ⊗ Over.mk p).hom⟩
  letI : T.Over (Spec (CommRingCat.of H)) := ⟨pr1 ≫ eqToHom hg⟩
  let F : (G ⊗ Over.mk p).left.Modules := (Scheme.Modules.pullback q).obj E
  letI : ((G ⊗ Over.mk p).left).Over S := ⟨(G ⊗ Over.mk p).hom⟩
  -- Iterated affine comparison along `r`.
  haveI : F.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback q E
  have hPBten : ∀ {S' : Scheme} (A B : Over S'),
      IsPullback (fst A B).left (snd A B).left A.hom B.hom := by
    intro S' A B
    refine ⟨⟨by rw [Over.w, Over.w]⟩, ⟨CategoryTheory.Limits.PullbackCone.isLimitAux' _ fun s => ?_⟩⟩
    let S'' : Over S' := Over.mk (s.fst ≫ A.hom)
    let fA : S'' ⟶ A := Over.homMk s.fst rfl
    let fB : S'' ⟶ B := Over.homMk s.snd s.condition.symm
    refine ⟨(CartesianMonoidalCategory.lift fA fB).left, ?_, ?_, ?_⟩
    · change (CartesianMonoidalCategory.lift fA fB).left ≫ (fst A B).left = s.fst
      rw [← Over.comp_left, lift_fst]; rfl
    · change (CartesianMonoidalCategory.lift fA fB).left ≫ (snd A B).left = s.snd
      rw [← Over.comp_left, lift_snd]; rfl
    · intro m₀ hm₁ hm₂
      have hm₁' : m₀ ≫ (fst A B).left = s.fst := hm₁
      have hm₂' : m₀ ≫ (snd A B).left = s.snd := hm₂
      let m' : S'' ⟶ A ⊗ B := Over.homMk m₀ (by
        have hw : (A ⊗ B).hom = (fst A B).left ≫ A.hom := (Over.w (fst A B)).symm
        rw [hw, ← Category.assoc, hm₁']; rfl)
      have heq : m' = CartesianMonoidalCategory.lift fA fB := by
        apply CartesianMonoidalCategory.hom_ext
        · apply Over.OverMorphism.ext; simpa [m', fA] using hm₁'
        · apply Over.OverMorphism.ext; simpa [m', fB] using hm₂'
      exact congrArg CommaMorphism.left heq
  have hrPB : IsPullback r (T ↘ Spec (CommRingCat.of H)) (((G ⊗ Over.mk p).left) ↘ S)
      (Spec.map (CommRingCat.ofHom (algebraMap R H))) := by
    refine (hPBten G (G ⊗ Over.mk p)).flip.of_iso
      ((Over.forget S).mapIso (α_ G G (Over.mk p))).symm (Iso.refl ((G ⊗ Over.mk p).left)) (eqToIso hg)
      (Iso.refl S) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [hr]
      show (snd G (G ⊗ Over.mk p)).left =
        ((α_ G G (Over.mk p)).inv ≫
          ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p))).left
      rw [Over.comp_left, Over.comp_left, ← Category.assoc, ← Over.comp_left,
        Iso.inv_hom_id]
      simp
    · show (fst G (G ⊗ Over.mk p)).left ≫ eqToHom hg =
        ((α_ G G (Over.mk p)).inv).left ≫ (pr1 ≫ eqToHom hg)
      rw [hpr1]
      simp only [← Over.comp_left, ← Category.assoc, ← associator_hom_fst,
        Iso.inv_hom_id, Category.id_comp]
    · exact Over.w (fst G (Over.mk p))
    · simp only [Iso.refl_hom, Category.comp_id]; exact hGhom
  have hrstruct : (T ↘ Spec (CommRingCat.of H)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R H)) = (T ↘ S) := by
    change (pr1 ≫ eqToHom hg) ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)) =
      ((G ⊗ G) ⊗ Over.mk p).hom
    rw [Category.assoc, ← hGhom, hpr1]
    simp only [Category.assoc, ← Over.comp_left, Over.w]
  haveI : IsAffineHom q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hPB.flip inferInstance
  have hrV : IsAffineOpen (q ⁻¹ᵁ U) := IsAffineOpen.preimage hU q
  letI : Module R Γ(F, q ⁻¹ᵁ U) := Scheme.Modules.sectionsBaseModule R F (q ⁻¹ᵁ U)
  letI : Module R Γ((Scheme.Modules.pullback r).obj F, r ⁻¹ᵁ (q ⁻¹ᵁ U)) :=
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback r).obj F)
      (r ⁻¹ᵁ (q ⁻¹ᵁ U))
  letI : Module H Γ((Scheme.Modules.pullback r).obj F, r ⁻¹ᵁ (q ⁻¹ᵁ U)) :=
    Scheme.Modules.sectionsBaseModule H ((Scheme.Modules.pullback r).obj F)
      (r ⁻¹ᵁ (q ⁻¹ᵁ U))
  let Vr : T.Opens := r ⁻¹ᵁ (q ⁻¹ᵁ U)
  let : Algebra R Γ(((G ⊗ Over.mk p).left), q ⁻¹ᵁ U) :=
    ((((G ⊗ Over.mk p).left).baseRingToStructurePresheaf R).app (op (q ⁻¹ᵁ U))).hom.toAlgebra
  let : Algebra H Γ(T, Vr) := ((T.baseRingToStructurePresheaf H).app (op Vr)).hom.toAlgebra
  have ht1 : IsScalarTower R Γ(((G ⊗ Over.mk p).left), q ⁻¹ᵁ U) Γ(F, q ⁻¹ᵁ U) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have ht2 : IsScalarTower H Γ(T, Vr) Γ((Scheme.Modules.pullback r).obj F, Vr) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have ht3 : IsScalarTower R H Γ((Scheme.Modules.pullback r).obj F, Vr) :=
    .of_algebraMap_smul fun r' s ↦ by
      change (T.baseRingToStructurePresheaf H).app (op Vr) (algebraMap R H r') • s =
        (T.baseRingToStructurePresheaf R).app (op Vr) r' • s
      rw [Scheme.baseRingToStructurePresheaf_app_algebraMap T hrstruct]
  have hb := r.isBaseChange_pullbackSections (R := R) («S» := H) F (q ⁻¹ᵁ U) hrPB hrV
  refine ⟨(TensorProduct.comm R Γ(F, q ⁻¹ᵁ U) H).trans (hb.equiv.restrictScalars R), ?_⟩
  intro τ z
  change hb.equiv (z ⊗ₜ[R] τ) = _
  refine (hb.equiv_tmul z τ).trans ?_
  have hs := r.pullbackSectionsBaseLinear_apply (R := R) («S» := H) F (q ⁻¹ᵁ U)
    hrPB.toCommSq τ
  exact congrArg (fun x : Γ((Scheme.Modules.pullback r).obj F, Vr) ↦
    ((T.baseRingToStructurePresheaf H).app (op Vr)) z • x) hs

/-- The coaction defined from a linearization by the tensor comparisons `κ` is
coassociative as a right `H`-coaction: `(assoc) ∘ (ρ₀ ⊗ id_H) ∘ ρ₀ =
(id ⊗ Δ) ∘ ρ₀`, where `assoc` lands in `M U ⊗[R] (H ⊗[R] H)` and
`Δ = Coalgebra.comul`. In Lean this is
`TensorProduct.assoc R (M U) H H ∘ₗ (ρ₀ U).rTensor H ∘ₗ ρ₀ U =
TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ ρ₀ U`. This is the cocycle-law step in the
construction of the affine character comodules. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_coassoc"]
theorem normalized_affine_coassoc
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p))) : 
    let Y : Scheme := (G ⊗ Over.mk p).left
    let q : Y ⟶ X := (Over.forget S).map (snd G (Over.mk p))
    let π : Y ⟶ (G).left := (Over.forget S).map (fst G (Over.mk p))
    let hG : (G).left = Spec (CommRingCat.of H) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over S := ⟨p⟩
    letI : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
    letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI : ∀ U : X.Opens,
        Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
      letI : Module Γ(Y, q ⁻¹ᵁ U)
          (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) :=
        (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))).isModule
      Module.compHom _ ((Y.baseRingToStructurePresheaf R).app (op (q ⁻¹ᵁ U))).hom
    let A := {U : X.Opens // IsAffineOpen U}
    let M := fun U : A => E.val.obj (op U.1)
    let N := fun U : A => ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1))
    letI : Y.Over (Spec (CommRingCat.of H)) := ⟨π ≫ eqToHom hG⟩
    ∀ (κ : (U : A) → (M U ⊗[R] H) ≃ₗ[R] N U)
      (hκ : ∀ (U : A) (s : M U) (z : H),
        κ U (s ⊗ₜ[R] z) =
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) •
              (q.pullbackSections E U.1 s))
      (hGhom : (G).hom = eqToHom hG ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)))
      (hPB : IsPullback q (π ≫ eqToHom hG) p (Spec.map (CommRingCat.ofHom (algebraMap R H))))
      (hscalar : ∀ (W : Y.Opens) (z : H),
        (Y.baseRingToStructurePresheaf H).app (op W) z =
          Y.presheaf.map W.leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z)))
      (ρ₀ : (U : A) → M U →ₗ[R] M U ⊗[R] H)
      (hρdef : ∀ (U : A) (s : M U), κ U (ρ₀ U s) =
        L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
          (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
            (q.pullbackSections E U.1 s)))
      (U : A),
    TensorProduct.assoc R (M U) H H ∘ₗ (ρ₀ U).rTensor H ∘ₗ ρ₀ U =
      TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ ρ₀ U := by
  have hraw := L.cocycle
  extract_lets a0 q0 m0 b0 r0 hma0 hbq0 hmq0 at hraw
  intro Y q π hG A M N κ hκ hGhom hPB hscalar ρ₀ hρdef U
  let : X.Over S := ⟨p⟩
  let : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
    Scheme.Modules.sectionsBaseModule R E U
  letI : ∀ U : X.Opens,
      Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
  haveI : SheafOfModules.IsCoherent E := L.isCoherent
  haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  let qC : Y ⟶ Spec (CommRingCat.of H) := π ≫ eqToHom hG
  letI : Y.Over (Spec (CommRingCat.of H)) := ⟨qC⟩
  let F : Y.Modules := (Scheme.Modules.pullback q).obj E
  let Λ : F ⟶ F := (Scheme.Modules.pullbackCongr haq).inv.app E ≫ L.pullbackIso.hom
  have hρ : ∀ (U : A) (s : M U),
      κ U (ρ₀ U s) = Λ.app (q ⁻¹ᵁ U.1) (q.pullbackSections E U.1 s) := hρdef
  -- The triple product `T = (G × G) × X` and the three maps to `Y = G × X`.
  let T : Scheme := ((G ⊗ G) ⊗ Over.mk p).left
  letI : T.Over S := ⟨((G ⊗ G) ⊗ Over.mk p).hom⟩
  let m : T ⟶ Y := (Over.forget S).map (μ[G] ▷ Over.mk p)
  let b : T ⟶ Y := (Over.forget S).map
    ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
  let r : T ⟶ Y := (Over.forget S).map
    ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p))
  let pr1 : T ⟶ (G).left :=
    (Over.forget S).map (fst (G ⊗ G) (Over.mk p) ≫ fst G G)
  let pr1H : T ⟶ Spec (CommRingCat.of H) := pr1 ≫ eqToHom hG
  let pr2H : T ⟶ Spec (CommRingCat.of H) := r ≫ π ≫ eqToHom hG
  letI : T.Over (Spec (CommRingCat.of H)) := ⟨pr1H⟩
  let qT : T ⟶ X := r ≫ q
  let W : T.Opens := qT ⁻¹ᵁ U.1
  have hmq : m ≫ q = r ≫ q := by
    change ((μ[G] ▷ Over.mk p) ≫ snd G (Over.mk p)).left =
      (((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)) ≫ snd G (Over.mk p)).left
    simp only [Category.assoc, whiskerRight_snd, associator_hom_snd_snd]
  have hma : m ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      b ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) := by
    change ((μ[G] ▷ Over.mk p) ≫ ModObj.smul (M := G) (X := Over.mk p)).left =
      (((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) ≫
        ModObj.smul (M := G) (X := Over.mk p)).left
    rw [ModObj.mul_smul_self, Category.assoc]
  have hbq : b ≫ q =
      r ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) := by
    change (((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) ≫
        snd G (Over.mk p)).left =
      (((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)) ≫
        ModObj.smul (M := G) (X := Over.mk p)).left
    simp only [Category.assoc, whiskerLeft_snd]
  have haq' : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) = q := haq
  have hma_q : m ≫ q = b ≫ q := by rw [← haq']; exact hma
  have hbq_q : b ≫ q = r ≫ q := hbq.trans (congrArg (r ≫ ·) haq')
  have hbπ : b ≫ π = pr1 := by
    change ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)) ≫
        fst G (Over.mk p)).left =
      (fst (G ⊗ G) (Over.mk p) ≫ fst G G).left
    simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst]
  have hWm : W ≤ m ⁻¹ᵁ (q ⁻¹ᵁ U.1) := by
    change (r ≫ q) ⁻¹ᵁ U.1 ≤ (m ≫ q) ⁻¹ᵁ U.1; rw [hmq]
  have hWb : W ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U.1) := by
    change (r ≫ q) ⁻¹ᵁ U.1 ≤ (b ≫ q) ⁻¹ᵁ U.1; rw [hbq_q]
  have hWr : W ≤ r ⁻¹ᵁ (q ⁻¹ᵁ U.1) := le_rfl
  -- Scalar sections on `T` pulled from `Spec H`.
  let scal : (T ⟶ Spec (CommRingCat.of H)) → H → Γ(T, W) := fun φ z =>
    T.presheaf.map W.leTop.op (φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z))
  let scal1 : H → Γ(T, W) := scal pr1H
  let scal2 : H → Γ(T, W) := scal pr2H
  let scalM : H → Γ(T, W) := scal (m ≫ π ≫ eqToHom hG)
  haveI : F.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback q E
  letI : Module R Γ(F, q ⁻¹ᵁ U.1) := Scheme.Modules.sectionsBaseModule R F (q ⁻¹ᵁ U.1)
  letI : Module R Γ((Scheme.Modules.pullback r).obj F, r ⁻¹ᵁ (q ⁻¹ᵁ U.1)) :=
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback r).obj F)
      (r ⁻¹ᵁ (q ⁻¹ᵁ U.1))
  letI : Module H Γ((Scheme.Modules.pullback r).obj F, r ⁻¹ᵁ (q ⁻¹ᵁ U.1)) :=
    Scheme.Modules.sectionsBaseModule H ((Scheme.Modules.pullback r).obj F)
      (r ⁻¹ᵁ (q ⁻¹ᵁ U.1))
  obtain ⟨e_r, he_r⟩ := normalizedAffineSecondComparison p E q π r pr1 rfl rfl hGhom hPB
    U.1 U.2
  let Θe : (M U ⊗[R] (H ⊗[R] H)) ≃ₗ[R]
      Γ((Scheme.Modules.pullback r).obj F, r ⁻¹ᵁ (q ⁻¹ᵁ U.1)) :=
    (TensorProduct.assoc R (M U) H H).symm.trans
      ((TensorProduct.congr (κ U) (LinearEquiv.refl R H)).trans e_r)
  letI : Module R Γ((Scheme.Modules.pullback qT).obj E, W) :=
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback qT).obj E) W
  let Θfun : (M U ⊗[R] (H ⊗[R] H)) → Γ((Scheme.Modules.pullback qT).obj E, W) := fun x =>
    (((Scheme.Modules.pullbackComp r q).hom.app E).app W) (Θe x)
  have hΘinj : Function.Injective Θfun :=
    (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackComp r q).hom.app E).app W)).injective.comp Θe.injective
  have hscalA : ∀ (φ : T ⟶ Y) (U' : Y.Opens) (V : T.Opens) (hV : V ≤ φ ⁻¹ᵁ U')
      (ψ : Y ⟶ Spec (CommRingCat.of H)) (z : H),
      (φ.appLE U' V hV).hom (Y.presheaf.map U'.leTop.op
        (ψ.appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) =
        T.presheaf.map V.leTop.op ((φ ≫ ψ).appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z)) := by
    intro φ U' V hV ψ z
    have hmor : Y.presheaf.map U'.leTop.op ≫ φ.appLE U' V hV =
        φ.appTop ≫ T.presheaf.map V.leTop.op := by
      rw [Scheme.Hom.appLE, ← Category.assoc, Scheme.Hom.naturality, Category.assoc,
        ← Functor.map_comp]
      congr 1
    have happ : (Y.presheaf.map U'.leTop.op ≫ φ.appLE U' V hV)
        (ψ.appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z)) =
        (φ.appTop ≫ T.presheaf.map V.leTop.op)
        (ψ.appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z)) := by rw [hmor]
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at happ
    refine happ.trans ?_
    rw [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply]
  have heqTopGen : ∀ {A B : Scheme} (h : A = B) (x : Γ(B, ⊤)),
      (eqToHom h).appTop x = h.symm ▸ x := by
    intro A B h x
    cases h
    simp [Scheme.Hom.id_appTop]
  have heqTop : ∀ z : H, (eqToHom hG).appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z) =
      hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z :=
    fun z => heqTopGen hG _
  have hcompTop : ∀ {Z : Scheme} (φ : Z ⟶ (G).left) (x : Γ(Spec (CommRingCat.of H), ⊤)),
      φ.appTop ((eqToHom hG).appTop x) = (φ ≫ eqToHom hG).appTop x := by
    intro Z φ x
    rw [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply]
  have hscalπ : ∀ (φ : T ⟶ Y) (V : T.Opens) (hV : V ≤ φ ⁻¹ᵁ (q ⁻¹ᵁ U.1)) (z : H),
      (φ.appLE (q ⁻¹ᵁ U.1) V hV).hom (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
        (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) =
        T.presheaf.map V.leTop.op ((φ ≫ π ≫ eqToHom hG).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z)) := by
    intro φ V hV z
    rw [← heqTop z, hcompTop π]
    exact hscalA φ (q ⁻¹ᵁ U.1) V hV (π ≫ eqToHom hG) z
  have hscalR : ∀ z : H, (r.app (q ⁻¹ᵁ U.1)).hom (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
        (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) =
      scal2 z := by
    intro z
    rw [Scheme.Hom.app_eq_appLE]
    exact hscalπ r (r ⁻¹ᵁ (q ⁻¹ᵁ U.1)) le_rfl z
  have hscalB : ∀ z : H, (T.baseRingToStructurePresheaf H).app (op (r ⁻¹ᵁ (q ⁻¹ᵁ U.1))) z =
      scal1 z := by
    intro z
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    simp only [CategoryTheory.ConcreteCategory.comp_apply, Scheme.Hom.appLE,
      CategoryTheory.ConcreteCategory.comp_apply]
    rfl
  have hΘpure : ∀ (s : M U) (a b : H),
      Θfun (s ⊗ₜ[R] (a ⊗ₜ[R] b)) =
        scal1 b • scal2 a • (qT.pullbackSectionsLE E U.1 W le_rfl s) := by
    intro s a b
    have e1 : Θe (s ⊗ₜ[R] (a ⊗ₜ[R] b)) = e_r (κ U (s ⊗ₜ[R] a) ⊗ₜ[R] b) := rfl
    letI : Module R Γ(E, U.1) := Scheme.Modules.sectionsBaseModule R E U.1
    letI : Module R Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U.1) :=
      Scheme.Modules.sectionsBaseModule R _ _
    letI : Module R Γ((Scheme.Modules.pullback r).obj
        ((Scheme.Modules.pullback q).obj E), r ⁻¹ᵁ (q ⁻¹ᵁ U.1)) :=
      Scheme.Modules.sectionsBaseModule R _ _
    have hpure := normalizedAffinePureTensor q r E U.1
      (fun z => Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
        (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z)))
      (fun z => (T.baseRingToStructurePresheaf H).app (op (r ⁻¹ᵁ (q ⁻¹ᵁ U.1))) z)
      (κ U) (fun s a => hκ U s a) e_r (fun τ b => he_r τ b) s a b
    show ((Scheme.Modules.pullbackComp r q).hom.app E).app W
        (Θe (s ⊗ₜ[R] (a ⊗ₜ[R] b))) = _
    rw [e1]
    exact hpure.trans (by rw [hscalB b, hscalR a]; rfl)
  have hΘadd' : ∀ x y, Θfun (x + y) = Θfun x + Θfun y := by
    intro x y
    show ((Scheme.Modules.pullbackComp r q).hom.app E).app W (Θe (x + y)) =
      ((Scheme.Modules.pullbackComp r q).hom.app E).app W (Θe x) +
        ((Scheme.Modules.pullbackComp r q).hom.app E).app W (Θe y)
    exact (congrArg (fun t => ((Scheme.Modules.pullbackComp r q).hom.app E).app W t)
      (map_add Θe x y)).trans (map_add _ _ _)
  have hscalM0 : scalM 0 = 0 := by
    show T.presheaf.map W.leTop.op ((m ≫ π ≫ eqToHom hG).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of H)).inv 0)) = 0
    simp
  have hscalMadd : ∀ x y, scalM (x + y) = scalM x + scalM y := by
    intro x y
    show T.presheaf.map W.leTop.op ((m ≫ π ≫ eqToHom hG).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of H)).inv (x + y))) =
      T.presheaf.map W.leTop.op ((m ≫ π ≫ eqToHom hG).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of H)).inv x)) +
      T.presheaf.map W.leTop.op ((m ≫ π ≫ eqToHom hG).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of H)).inv y))
    simp [map_add]
  have hscal : ∀ (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (c : R),
      scalM (MonoidAlgebra.single χ c) =
        scal1 (MonoidAlgebra.single χ c) * scal2 (MonoidAlgebra.single χ 1) :=
    fun χ c => normalizedAffineScalM p pr1 m r rfl rfl rfl W χ c
  have hΘΔ : ∀ (s : M U) (z : H),
      Θfun (s ⊗ₜ[R] Coalgebra.comul z) =
        scalM z • (qT.pullbackSectionsLE E U.1 W le_rfl s) := by
    intro s z
    exact normalizedAffineThetaDelta Θfun
      (by show ((Scheme.Modules.pullbackComp r q).hom.app E).app W (Θe 0) = 0; exact (congrArg (fun t => ((Scheme.Modules.pullbackComp r q).hom.app E).app W t) (map_zero Θe)).trans (map_zero _))
      hΘadd' (fun s => qT.pullbackSectionsLE E U.1 W le_rfl s)
      scal1 scal2 scalM hscalM0 hscalMadd hΘpure hscal s z
  have hΘΔ' : ∀ (s : M U) (z : H),
      Θfun (s ⊗ₜ[R] Coalgebra.comul z) =
        (m.appLE (q ⁻¹ᵁ U.1) W hWm).hom
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) •
          (r ≫ q).pullbackSectionsLE E U.1 W le_rfl s := by
    intro s z
    rw [hΘΔ s z]
    exact congrArg (fun c => c • (qT.pullbackSectionsLE E U.1 W le_rfl s))
      (hscalπ m W hWm z).symm
  have hΘassoc' : ∀ (v : M U ⊗[R] H) (z : H),
      Θfun (TensorProduct.assoc R (M U) H H (v ⊗ₜ[R] z)) =
        (b.appLE (q ⁻¹ᵁ U.1) W hWb).hom
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) •
          (((Scheme.Modules.pullbackComp r q).hom.app E).app W
            (r.pullbackSectionsLE F (q ⁻¹ᵁ U.1) W hWr (κ U v))) := by
    intro v z
    have hsc : ∀ w : H, (b.appLE (q ⁻¹ᵁ U.1) W hWb).hom
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv w))) =
        (T.baseRingToStructurePresheaf H).app (op (r ⁻¹ᵁ (q ⁻¹ᵁ U.1))) w := by
      intro w
      rw [hscalB w]
      show (b.appLE _ _ _).hom _ =
        T.presheaf.map W.leTop.op ((pr1 ≫ eqToHom hG).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of H)).inv w))
      rw [← hbπ]
      exact hscalπ b W hWb w
    have e1 : Θe (TensorProduct.assoc R (M U) H H (v ⊗ₜ[R] z)) =
        e_r (κ U v ⊗ₜ[R] z) := by
      show e_r ((TensorProduct.congr (κ U) (LinearEquiv.refl R H))
        ((TensorProduct.assoc R (M U) H H).symm
          (TensorProduct.assoc R (M U) H H (v ⊗ₜ[R] z)))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    show ((Scheme.Modules.pullbackComp r q).hom.app E).app W
        (Θe (TensorProduct.assoc R (M U) H H (v ⊗ₜ[R] z))) = _
    rw [e1, he_r (κ U v) z]
    refine (Scheme.Modules.Hom.app_smul _ _ _).trans ?_
    rw [hsc z]
    congr 1
    congr 1
    exact (Scheme.Hom.pullbackSectionsLE_self r F (q ⁻¹ᵁ U.1) (κ U v)).symm
  have hcocsec' : ∀ s : M U,
      ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
        (((Scheme.Modules.pullbackComp m q).hom.app E).app W
          (m.pullbackSectionsLE F (q ⁻¹ᵁ U.1) W hWm
            (Λ.app (q ⁻¹ᵁ U.1) (q.pullbackSections E U.1 s)))) =
      (((Scheme.Modules.pullbackCongr hbq_q).hom.app E ≫
          (Scheme.Modules.pullbackComp r q).inv.app E ≫
          (Scheme.Modules.pullback r).map Λ ≫
          (Scheme.Modules.pullbackComp r q).hom.app E).app W)
        (((Scheme.Modules.pullbackComp b q).hom.app E).app W
          (b.pullbackSectionsLE F (q ⁻¹ᵁ U.1) W hWb
            (Λ.app (q ⁻¹ᵁ U.1) (q.pullbackSections E U.1 s)))) := by
    intro s
    have haq' : a0 = q0 := haq
    have hma_q0 : m0 ≫ q0 = b0 ≫ q0 :=
      (congrArg (m0 ≫ ·) haq').symm.trans
        (hma0.trans (congrArg (b0 ≫ ·) haq'))
    have hbq_q0 : b0 ≫ q0 = r0 ≫ q0 :=
      hbq0.trans (congrArg (r0 ≫ ·) haq')
    have hWm0 : W ≤ m0 ⁻¹ᵁ (q0 ⁻¹ᵁ U.1) := by
      change (r0 ≫ q0) ⁻¹ᵁ U.1 ≤ (m0 ≫ q0) ⁻¹ᵁ U.1; rw [hmq0]
    have hWb0 : W ≤ b0 ⁻¹ᵁ (q0 ⁻¹ᵁ U.1) := by
      change (r0 ≫ q0) ⁻¹ᵁ U.1 ≤ (b0 ≫ q0) ⁻¹ᵁ U.1; rw [hbq_q0]
    let hφ : (Scheme.Modules.pullback a0).obj E ≅ (Scheme.Modules.pullback q0).obj E :=
      L.pullbackIso
    have hraw' : (Scheme.Modules.pullbackComp m0 a0).inv.app E ≫
          (Scheme.Modules.pullback m0).map hφ.hom ≫
          (Scheme.Modules.pullbackComp m0 q0).hom.app E ≫
          (Scheme.Modules.pullbackCongr hmq0).hom.app E =
        (Scheme.Modules.pullbackCongr hma0).hom.app E ≫
          (Scheme.Modules.pullbackComp b0 a0).inv.app E ≫
          (Scheme.Modules.pullback b0).map hφ.hom ≫
          (Scheme.Modules.pullbackComp b0 q0).hom.app E ≫
          (Scheme.Modules.pullbackCongr hbq0).hom.app E ≫
          (Scheme.Modules.pullbackComp r0 a0).inv.app E ≫
          (Scheme.Modules.pullback r0).map hφ.hom ≫
          (Scheme.Modules.pullbackComp r0 q0).hom.app E := hraw
    have hWm0 : W ≤ m0 ⁻¹ᵁ (q0 ⁻¹ᵁ U.1) := by
      change (r0 ≫ q0) ⁻¹ᵁ U.1 ≤ (m0 ≫ q0) ⁻¹ᵁ U.1; rw [hmq0]
    have hWb0 : W ≤ b0 ⁻¹ᵁ (q0 ⁻¹ᵁ U.1) := by
      change (r0 ≫ q0) ⁻¹ᵁ U.1 ≤ (b0 ≫ q0) ⁻¹ᵁ U.1; rw [hbq_q0]
    have key := normalizedAffineCocycleSections hma0 hbq0 hmq0 hφ hraw' haq' hma_q0 hbq_q0
      U.1 W hWm0 hWb0 s
    convert key using 2
  exact normalizedAffineCoassocAssembly E q m b r hmq hbq_q Λ U.1 W hWm hWb hWr le_rfl
    (κ U)
    (fun z => Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
      (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z)))
    (fun s z => hκ U s z) (ρ₀ U) (fun s => hρ U s) Θfun hΘinj hΘadd' hΘΔ' hΘassoc' hcocsec'

end

end HodgeAtoms
