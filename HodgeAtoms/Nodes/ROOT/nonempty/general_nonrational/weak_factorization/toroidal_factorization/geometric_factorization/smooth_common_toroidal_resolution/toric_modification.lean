module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.action_lift_of_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.split_torus_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.eq_of_dense
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth

/-!
# Equivariant modifications of toric varieties are toric
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The split torus over `ℂ` is smooth. -/
theorem smooth_splitTorusOver (r : ℕ) :
    Smooth (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X.hom := by
  let eT : (splitTorusOver 𝐒 (ULift.{0} (Fin r))).X ≅
      (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))).X :=
    (Grp.forget (Over 𝐒)).mapIso (splitTorusOverSpecIso ℂ (ULift.{0} (Fin r)))
  have : Smooth (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))).X.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  have : IsIso eT.hom.left := ((Over.forget 𝐒).mapIso eT).isIso_hom
  rw [← Over.w eT.hom]
  infer_instance

/-- The action of a toric variety maps the points over its torus to its torus. -/
theorem ToricVarietyOver.action_mem_range_embedding (X : ToricVarietyOver 𝐒)
    (z : ((splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X ⊗ X.X).left)
    (hz : (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left z ∈
      Set.range X.embedding.left) :
    X.action.smul.left z ∈ Set.range X.embedding.left := by
  let T := (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X
  have hemb : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  let O : (T ⊗ X.X).left.Opens := (snd T X.X).left ⁻¹ᵁ X.embedding.left.opensRange
  have hO : Set.range (O.ι ≫ (snd T X.X).left) ⊆ Set.range X.embedding.left := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  let j := IsOpenImmersion.lift X.embedding.left (O.ι ≫ (snd T X.X).left) hO
  have hj : j ≫ X.embedding.left = O.ι ≫ (snd T X.X).left := IsOpenImmersion.lift_fac _ _ _
  let OO : Over 𝐒 := Over.mk (O.ι ≫ (T ⊗ X.X).hom)
  let i : OO ⟶ T ⊗ X.X := Over.homMk O.ι rfl
  let k : OO ⟶ T := Over.homMk j (by
    change j ≫ T.hom = O.ι ≫ (T ⊗ X.X).hom
    rw [← Over.w X.embedding, ← Category.assoc, hj, Category.assoc, Over.w (snd T X.X)])
  have hik : i ≫ snd T X.X = k ≫ X.embedding := Over.OverMorphism.ext hj.symm
  have hi : i = lift (i ≫ fst T X.X) k ≫ (T ◁ X.embedding) := by
    ext1
    · simp
    · simp [hik]
  have hact : i ≫ X.action.smul = (lift (i ≫ fst T X.X) k ≫ μ[T]) ≫ X.embedding := by
    rw [hi, Category.assoc, X.action_extends_multiplication]
    simp
  refine ⟨(lift (i ≫ fst T X.X) k ≫ μ[T]).left ⟨z, hz⟩, ?_⟩
  exact (congrArg (fun f : OO ⟶ X.X => f.left (⟨z, hz⟩ : O.toScheme)) hact).symm

/-- Let `π₀ : Z ⟶ X` be a separated morphism of finite type to a complex toric variety from a normal
integral scheme that is an isomorphism over the torus. If the torus acts on `Z` such that `π₀` is
equivariant, then `Z` is a toric variety with the same torus. -/
theorem ToricVarietyOver.exists_of_action (X : ToricVarietyOver 𝐒) {Z : Scheme}
    (π₀ : Z ⟶ X.X.left) [IsSeparated π₀] [LocallyOfFiniteType π₀] [QuasiCompact π₀]
    [AlgebraicGeometry.IsIntegral Z] [TauCeti.AlgebraicGeometry.IsNormalScheme Z]
    (R : X.X.left.Opens) (hR : (R : Set X.X.left) = Set.range X.embedding.left)
    [IsIso (π₀ ∣_ R)]
    (act : ModObj (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X (Over.mk (π₀ ≫ X.X.hom)))
    (hsmul : act.smul ≫ (Over.homMk π₀ rfl : Over.mk (π₀ ≫ X.X.hom) ⟶ X.X) =
      (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X ◁
        (Over.homMk π₀ rfl : Over.mk (π₀ ≫ X.X.hom) ⟶ X.X) ≫ X.action.smul) :
    ∃ (Y : ToricVarietyOver 𝐒) (i : Y.X.left ≅ Z) (ρ : Y.X ⟶ X.X)
      (g : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
      (_ : IsIso g),
      ρ.left = i.hom ≫ π₀ ∧ Y.embedding ≫ ρ = (Grp.forget (Over 𝐒)).map g ≫ X.embedding ∧
      ((Grp.forget (Over 𝐒)).map g ⊗ₘ ρ) ≫ X.action.smul = Y.action.smul ≫ ρ ∧
      ∀ y : Y.X.left,
        ρ.left y ∈ Set.range X.embedding.left ↔ y ∈ Set.range Y.embedding.left := by
  have : AlgebraicGeometry.IsIntegral X.X.left := X.integral
  have : IsSeparated X.X.hom := X.separated
  have : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  have : QuasiCompact X.X.hom := X.quasiCompact
  let T := splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))
  have hTsm : Smooth T.X.hom := smooth_splitTorusOver X.rank
  have : Nonempty T.X.left :=
    ⟨(1 : 𝟙_ (Over 𝐒) ⟶ T.X).left (IsLocalRing.closedPoint ℂ)⟩
  let π : Over.mk (π₀ ≫ X.X.hom) ⟶ X.X := Over.homMk π₀ rfl
  have hsl : ∀ s : T.X.left, X.embedding.left s ∈ R := fun s => by
    change X.embedding.left s ∈ (R : Set X.X.left)
    rw [hR]
    exact ⟨s, rfl⟩
  -- the torus lifts to the modification
  have hemb : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  have hrange : Set.range X.embedding.left ⊆ Set.range R.ι := by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hsl s
  let emb0 := IsOpenImmersion.lift R.ι X.embedding.left hrange
  have hemb0 : emb0 ≫ R.ι = X.embedding.left := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (emb0 ≫ R.ι) := by rw [hemb0]; exact hemb
  have : IsOpenImmersion emb0 := IsOpenImmersion.of_comp emb0 R.ι
  let emb1 : T.X.left ⟶ Z := emb0 ≫ inv (π₀ ∣_ R) ≫ (π₀ ⁻¹ᵁ R).ι
  have hemb1 : emb1 ≫ π₀ = X.embedding.left := by
    simp only [emb1, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hemb0]
  have : IsOpenImmersion emb1 := by
    dsimp only [emb1]
    infer_instance
  let emb : T.X ⟶ Over.mk (π₀ ≫ X.X.hom) :=
    Over.homMk emb1 (by
      change emb1 ≫ π₀ ≫ X.X.hom = T.X.hom
      rw [← Category.assoc, hemb1]
      exact Over.w X.embedding)
  have hembπ : emb ≫ π = X.embedding := Over.OverMorphism.ext hemb1
  have hext : (T.X ◁ emb) ≫ act.smul = μ[T.X] ≫ emb := by
    have hc : ((T.X ◁ emb) ≫ act.smul) ≫ π = (μ[T.X] ≫ emb) ≫ π := by
      rw [Category.assoc, hsmul, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        hembπ, X.action_extends_multiplication, Category.assoc, hembπ]
    apply Over.OverMorphism.ext
    have : Smooth (T.X ⊗ T.X).hom := by
      simp only [Over.tensorObj_hom]
      infer_instance
    have : AlgebraicGeometry.IsReduced (T.X ⊗ T.X).left := (T.X ⊗ T.X).hom.isReduced_of_smooth
    refine eq_of_comp_eq_of_dense π₀ R _ _ (congrArg CommaMorphism.left hc) ?_
    have h1 : (((T.X ◁ emb) ≫ act.smul).left ≫ π₀) =
        (μ[T.X]).left ≫ X.embedding.left := by
      exact (congrArg CommaMorphism.left hc).trans
        ((Category.assoc (μ[T.X]).left emb1 π₀).trans (congrArg _ hemb1))
    have h3 : (((T.X ◁ emb) ≫ act.smul).left ≫ π₀) ⁻¹ᵁ R = ⊤ := by
      rw [h1]
      ext x
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      exact hsl _
    rw [h3]
    exact dense_univ
  have hdense : DenseRange emb.left := by
    change DenseRange (emb1 : T.X.left → Z)
    exact (emb1.isOpenEmbedding.isOpen_range).dense (Set.range_nonempty _)
  let Y : ToricVarietyOver 𝐒 :=
    { rank := X.rank
      X := Over.mk (π₀ ≫ X.X.hom)
      integral := ‹AlgebraicGeometry.IsIntegral Z›
      separated := inferInstanceAs (IsSeparated (π₀ ≫ X.X.hom))
      locallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType (π₀ ≫ X.X.hom))
      quasiCompact := inferInstanceAs (QuasiCompact (π₀ ≫ X.X.hom))
      normal := ‹TauCeti.AlgebraicGeometry.IsNormalScheme Z›
      embedding := emb
      embedding_isOpenImmersion := ‹IsOpenImmersion emb1›
      embedding_dense := hdense
      action := act
      action_extends_multiplication := hext }
  have h1 : (Grp.forget (Over 𝐒)).map (𝟙 T) = 𝟙 T.X := CategoryTheory.Functor.map_id _ _
  refine ⟨Y, Iso.refl _, π, 𝟙 T, inferInstance, (Category.id_comp _).symm, ?_, ?_, ?_⟩
  · rw [h1]
    exact hembπ.trans (Category.id_comp _).symm
  · rw [h1]
    exact (congrArg (fun k => k ≫ X.action.smul) (MonoidalCategory.id_tensorHom _ _)).trans
      hsmul.symm
  · intro y
    constructor
    · rintro ⟨s, hs⟩
      have hy : y ∈ π₀ ⁻¹ᵁ R := by
        change π₀ y ∈ R
        rw [show π₀ y = X.embedding.left s from hs.symm]
        exact hsl s
      have ht' : emb1 s ∈ π₀ ⁻¹ᵁ R := by
        change (emb1 ≫ π₀) s ∈ R
        rw [hemb1]
        exact hsl s
      have h1 : (π₀ ∣_ R) ⟨emb1 s, ht'⟩ = (π₀ ∣_ R) ⟨y, hy⟩ := by
        apply Subtype.ext
        refine (morphismRestrict_base_coe π₀ R _).trans
          (Eq.trans ?_ (morphismRestrict_base_coe π₀ R _).symm)
        change (emb1 ≫ π₀) s = π₀ y
        rw [hemb1]
        exact hs
      have h4 := (π₀ ∣_ R).isOpenEmbedding.injective h1
      exact ⟨s, congrArg Subtype.val h4⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [← hs, ← hemb1]
      rfl

/-- Let `π₀ : Z ⟶ X` be a separated morphism of finite type to a complex toric variety from a normal
integral scheme that is an isomorphism over the torus. If the pullbacks of `π₀` along the torus
action and along the projection are the same, then `Z` is a toric variety with the same torus and
`π₀` is equivariant. -/
theorem ToricVarietyOver.exists_of_isPullback (X : ToricVarietyOver 𝐒) {Z : Scheme}
    (π₀ : Z ⟶ X.X.left) [IsSeparated π₀] [LocallyOfFiniteType π₀] [QuasiCompact π₀]
    [AlgebraicGeometry.IsIntegral Z] [TauCeti.AlgebraicGeometry.IsNormalScheme Z]
    (R : X.X.left.Opens) (hR : (R : Set X.X.left) = Set.range X.embedding.left)
    [IsIso (π₀ ∣_ R)] {P : Scheme}
    (t : P ⟶ ((splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X ⊗ X.X).left) {La Lq : P ⟶ Z}
    (hLa : IsPullback La t π₀ X.action.smul.left)
    (hLq : IsPullback Lq t π₀ (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left) :
    ∃ (Y : ToricVarietyOver 𝐒) (i : Y.X.left ≅ Z) (ρ : Y.X ⟶ X.X)
      (g : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
      (_ : IsIso g),
      ρ.left = i.hom ≫ π₀ ∧ Y.embedding ≫ ρ = (Grp.forget (Over 𝐒)).map g ≫ X.embedding ∧
      ((Grp.forget (Over 𝐒)).map g ⊗ₘ ρ) ≫ X.action.smul = Y.action.smul ≫ ρ ∧
      ∀ y : Y.X.left,
        ρ.left y ∈ Set.range X.embedding.left ↔ y ∈ Set.range Y.embedding.left := by
  let T := splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))
  have hTsm : Smooth T.X.hom := smooth_splitTorusOver X.rank
  let s : T.X.left := (1 : 𝟙_ (Over 𝐒) ⟶ T.X).left (IsLocalRing.closedPoint ℂ)
  have hs : X.embedding.left s ∈ R := by
    change X.embedding.left s ∈ (R : Set X.X.left)
    rw [hR]
    exact ⟨s, rfl⟩
  have hd0 : Dense ((π₀ ⁻¹ᵁ R : Z.Opens) : Set Z) :=
    (π₀ ⁻¹ᵁ R).isOpen.dense ⟨_, ((inv (π₀ ∣_ R)) ⟨_, hs⟩).2⟩
  let : ModObj T.X (Over.mk X.X.hom) := X.action
  obtain ⟨act, hact⟩ := exists_action_lift_of_isPullback T.X X.X.hom π₀ R hd0
    (fun z hz => by
      have h := X.action_mem_range_embedding z (hR.subset hz)
      exact hR.symm.subset h) t hLa hLq
  exact X.exists_of_action π₀ R hR act hact.smul_hom

end HodgeAtoms
