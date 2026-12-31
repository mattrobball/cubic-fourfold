module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.RingTheory.FiniteType.Tensor.PointSeparation
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open scoped MonObj MonoidalCategory TensorProduct

@[expose] public section

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]

local notation "S" => Spec (CommRingCat.of K)
local notation "G" => Grp.X (C := Over S)
  (TauCeti.SplitTorus.groupScheme K (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- SGA 3, Exposé XII, Proposition 9.2, for the rank-one split torus over `Spec K` for an
algebraically closed field `K`: for a separated finite-type `K`-scheme `X` with a `G_m`-action,
the fixed-point subfunctor is represented by a closed subscheme `i : F ⟶ X`, of finite
presentation, quasi-compact, and quasi-separated over `Spec K`. For every `K`-scheme `T`
(reduced or not), the composition with `i` is injective on `T`-points and its image is exactly
the fixed `T`-points of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_representability_alg_closed"]
theorem fixedPointFunctor_representable_algClosed (X : Over S) [ModObj G X]
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    ∃ (F : Over S) (i : F ⟶ X),
      IsClosedImmersion i.left ∧ LocallyOfFinitePresentation F.hom ∧
        QuasiCompact F.hom ∧ QuasiSeparated F.hom ∧
        CategoryTheory.Functor.IsRepresentable
          (fixedPointFunctor G X).toFunctor ∧
        ∀ T : Over S,
          Function.Injective (fun g : T ⟶ F => g ≫ i) ∧
            ∀ f : T ⟶ X, f ∈ (fixedPointFunctor G X).obj (Opposite.op T) ↔
              ∃ g : T ⟶ F, g ≫ i = f := by
  classical
  -- Each rational translation is an actual endomorphism of the original X.
  let τ (g : 𝟙_ (Over S) ⟶ G) : X ⟶ X :=
    CartesianMonoidalCategory.lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X)
  -- Sum the equalizer ideals in X, retaining all nilpotents in the quotient.
  let I : X.left.IdealSheafData :=
    ⨆ g : 𝟙_ (Over S) ⟶ G, (Limits.equalizer.ι (τ g) (𝟙 X)).left.ker
  let F : Over S := Over.mk (I.subschemeι ≫ X.hom)
  let i : F ⟶ X := Over.homMk I.subschemeι
  have hclosed : IsClosedImmersion i.left := by
    change IsClosedImmersion I.subschemeι
    infer_instance
  have hker (T : Over S) (f : T ⟶ X) :
      I ≤ f.left.ker ↔ ∀ g : 𝟙_ (Over S) ⟶ G, f ≫ τ g = f := by
    constructor
    · intro h g
      have hle : (Limits.equalizer.ι (τ g) (𝟙 X)).left.ker ≤ f.left.ker :=
        (le_iSup (fun g : 𝟙_ (Over S) ⟶ G =>
          (Limits.equalizer.ι (τ g) (𝟙 X)).left.ker) g).trans h
      let l := IsClosedImmersion.lift (Limits.equalizer.ι (τ g) (𝟙 X)).left f.left hle
      have hl : l ≫ (Limits.equalizer.ι (τ g) (𝟙 X)).left = f.left :=
        IsClosedImmersion.lift_fac _ _ _
      apply Over.OverMorphism.ext
      change f.left ≫ (τ g).left = f.left
      rw [← hl, Category.assoc, ← Over.comp_left, Limits.equalizer.condition,
        Over.comp_left, Over.id_left, Category.comp_id]
    · intro h
      refine iSup_le fun g => ?_
      have he : f ≫ τ g = f ≫ 𝟙 X := by simpa using h g
      have hfac := congrArg Over.Hom.left (Limits.equalizer.lift_ι f he)
      rw [← hfac]
      exact Scheme.Hom.le_ker_comp _ _
  have hforward (T : Over S) (f : T ⟶ X)
      (hf : f ∈ (fixedPointFunctor G X).obj (Opposite.op T)) :
      ∀ g : 𝟙_ (Over S) ⟶ G, f ≫ τ g = f := by
    intro g
    change MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := X) =
      snd G T ≫ f at hf
    have h := congrArg
      (fun a => CartesianMonoidalCategory.lift (toUnit T ≫ g) (𝟙 T) ≫ a) hf
    simpa [τ, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_whiskerLeft] using h
  have h_tensor_closed (B A : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
      [IsReduced B] [CommRing A] [Algebra K A]
      (E : Scheme) (j : E ⟶ Spec (CommRingCat.of (B ⊗[K] A))) [IsClosedImmersion j]
      (h : ∀ p : B →ₐ[K] K, ∃ l : Spec (CommRingCat.of A) ⟶ E,
        l ≫ j = Spec.map (CommRingCat.ofHom
          (((Algebra.TensorProduct.lid K A).toAlgHom.comp
            (Algebra.TensorProduct.map p (AlgHom.id K A))).toRingHom))) : IsIso j := by
    let R := B ⊗[K] A
    let e (p : B →ₐ[K] K) : R →+* A :=
      ((Algebra.TensorProduct.lid K A).toAlgHom.comp
        (Algebra.TensorProduct.map p (AlgHom.id K A))).toRingHom
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply Scheme.IdealSheafData.ext_of_isAffine
    apply le_antisymm _ bot_le
    intro x hx
    have hxzero : (Scheme.ΓSpecIso (CommRingCat.of R)).hom x = 0 := by
      apply TauCeti.tensor_eq_of_forall_map_algHom_eq (K := K)
      intro p
      apply (Algebra.TensorProduct.lid K A).injective
      change e p ((Scheme.ΓSpecIso (CommRingCat.of R)).hom x) = 0
      obtain ⟨l, hl⟩ := h p
      have hle : j.ker ≤ (Spec.map (CommRingCat.ofHom (e p))).ker := by
        rw [← hl]
        exact Scheme.Hom.le_ker_comp _ _
      have hx' := hle ⟨⊤, isAffineOpen_top _⟩ hx
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hx'
      change (Spec.map (CommRingCat.ofHom (e p))).appTop x = 0 at hx'
      have hn := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (e p))) x
      calc
        e p ((Scheme.ΓSpecIso (CommRingCat.of R)).hom x) =
            (Scheme.ΓSpecIso (CommRingCat.of A)).hom
              ((Spec.map (CommRingCat.ofHom (e p))).appTop x) := hn.symm
        _ = 0 := by rw [hx']; exact map_zero _
    have : x = 0 := by
      exact (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective (by simpa using hxzero)
    simpa only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] using this
  have h_affine_density (B A : Type) [CommRing B] [Algebra K B]
      [Algebra.FiniteType K B] [IsReduced B] [CommRing A] [Algebra K A]
      (X : Over (Spec (CommRingCat.of K))) [IsSeparated X.hom]
      (u v : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)) ⊗
        (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) ⟶ X)
      (h : ∀ g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
          (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)),
        CartesianMonoidalCategory.lift (toUnit _ ≫ g) (𝟙 _) ≫ u =
          CartesianMonoidalCategory.lift (toUnit _ ≫ g) (𝟙 _) ≫ v) : u = v := by
    let H := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K))
    let T := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K))
    let k : (H ⊗ T).left ≅ Spec (CommRingCat.of (B ⊗[K] A)) :=
      pullbackSpecIso K B A
    let j := Limits.equalizer.ι u v
    have hj : IsIso (j.left ≫ k.hom) := by
      apply h_tensor_closed B A
      intro p
      let g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H :=
        Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom)) (by
          change Spec.map _ ≫ Spec.map _ = 𝟙 _
          rw [← Spec.map_comp]
          have hp : CommRingCat.ofHom (algebraMap K B) ≫ CommRingCat.ofHom p.toRingHom =
              𝟙 (CommRingCat.of K) := by ext x; exact p.commutes x
          rw [hp, Spec.map_id])
      let s : T ⟶ H ⊗ T := CartesianMonoidalCategory.lift (toUnit T ≫ g) (𝟙 T)
      refine ⟨(Limits.equalizer.lift s (h g)).left, ?_⟩
      change (Limits.equalizer.lift s (h g) ≫ Limits.equalizer.ι u v).left ≫ k.hom = _
      rw [Limits.equalizer.lift_ι]
      change s.left ≫ k.hom = _
      rw [← cancel_mono k.inv, Category.assoc, k.hom_inv_id, Category.comp_id]
      apply Limits.pullback.hom_ext
      · change s.left ≫ Limits.pullback.fst _ _ = _
        simp only [s, Over.lift_left, Limits.pullback.lift_fst, Over.comp_left]
        change T.hom ≫ Spec.map (CommRingCat.ofHom p.toRingHom) = _
        change Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫ _ =
          _ ≫ (pullbackSpecIso K B A).inv ≫
            Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K B)))
              (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        rw [pullbackSpecIso_inv_fst, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext b
        simp [Algebra.algebraMap_eq_smul_one]
      · change s.left ≫ Limits.pullback.snd _ _ = _
        simp only [s, Over.lift_left, Limits.pullback.lift_snd, Over.id_left]
        change 𝟙 (Spec (CommRingCat.of A)) =
          _ ≫ (pullbackSpecIso K B A).inv ≫
            Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K B)))
              (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
        rw [← Spec.map_id]
        congr 1
        ext a
        simp
    have : IsIso j.left := IsIso.of_isIso_comp_right j.left k.hom
    apply Over.OverMorphism.ext
    apply (cancel_epi j.left).mp
    exact congrArg Over.Hom.left (Limits.equalizer.condition u v)
  have h_scheme_density (B : Type) [CommRing B] [Algebra K B]
      [Algebra.FiniteType K B] [IsReduced B]
      (X T : Over (Spec (CommRingCat.of K))) [IsSeparated X.hom]
      (u v : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)) ⊗ T ⟶ X)
      (h : ∀ g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
          (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)),
        CartesianMonoidalCategory.lift (toUnit T ≫ g) (𝟙 T) ≫ u =
          CartesianMonoidalCategory.lift (toUnit T ≫ g) (𝟙 T) ≫ v) : u = v := by
    let H := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K))
    let U := T.left.affineOpenCover
    let V := Scheme.Pullback.openCoverOfRight U.openCover H.hom T.hom
    apply Over.OverMorphism.ext
    apply V.hom_ext
    intro a
    let A := U.X a
    let α : CommRingCat.of K ⟶ A :=
      (Spec.fullyFaithful.preimage (U.f a ≫ T.hom)).unop
    let : Algebra K A := α.hom.toAlgebra
    let TA : Over (Spec (CommRingCat.of K)) := Over.mk (U.f a ≫ T.hom)
    let f : TA ⟶ T := Over.homMk (U.f a)
    let e : TA ≅ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) :=
      Over.isoMk (Iso.refl _) (by
        change Spec.map α = U.f a ≫ T.hom
        exact Spec.fullyFaithful.map_preimage _)
    have hres : MonoidalCategory.whiskerLeft H e.inv ≫
        (MonoidalCategory.whiskerLeft H f ≫ u) =
        MonoidalCategory.whiskerLeft H e.inv ≫
          (MonoidalCategory.whiskerLeft H f ≫ v) := by
      apply h_affine_density B A X
      intro g
      have heq := congrArg (fun m => e.inv ≫ f ≫ m) (h g)
      simpa only [H, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
        CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id,
        comp_toUnit] using heq
    have hres' : MonoidalCategory.whiskerLeft H f ≫ u =
        MonoidalCategory.whiskerLeft H f ≫ v :=
      (cancel_epi (MonoidalCategory.whiskerLeft H e.inv)).mp hres
    change (MonoidalCategory.whiskerLeft H f ≫ u).left =
      (MonoidalCategory.whiskerLeft H f ≫ v).left
    exact congrArg Over.Hom.left hres'
  -- Universal schematic density includes arbitrary nonreduced T.
  -- Constant torus sections detect morphisms G ×_S T → X.
  have hdensity (T : Over S) (u v : MonoidalCategory.tensorObj G T ⟶ X)
      (h : ∀ g : 𝟙_ (Over S) ⟶ G,
        CartesianMonoidalCategory.lift (toUnit T ≫ g) (𝟙 T) ≫ u =
          CartesianMonoidalCategory.lift (toUnit T ≫ g) (𝟙 T) ≫ v) : u = v := by
    let B := MonoidAlgebra K (TauCeti.SplitTorus.characterGroup (Fin 1))
    let H := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K))
    let eG : (TauCeti.SplitTorus.groupScheme K (Fin 1)).X ≅ H := by
      rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
      refine Over.isoMk (eqToIso (TauCeti.hopfSpec_obj_X_left K
        (TauCeti.DiagonalizableGroup.coordinateRing K
          (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)) ?_
      change eqToHom (TauCeti.hopfSpec_obj_X_left K
        (TauCeti.DiagonalizableGroup.coordinateRing K
          (TauCeti.SplitTorus.characterGroup (Fin 1))).obj) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K B)) = _
      exact (TauCeti.hopfSpec_obj_X_hom K
        (TauCeti.DiagonalizableGroup.coordinateRing K
          (TauCeti.SplitTorus.characterGroup (Fin 1))).obj).symm
    apply (cancel_epi (MonoidalCategory.whiskerRight eG.inv T)).mp
    apply h_scheme_density B X T
    intro g
    simpa only [CartesianMonoidalCategory.lift_whiskerRight_assoc, Category.assoc] using
      h (g ≫ eG.inv)
  have hfixed (T : Over S) (f : T ⟶ X) :
      f ∈ (fixedPointFunctor G X).obj (Opposite.op T) ↔ I ≤ f.left.ker := by
    refine ⟨fun hf => (hker T f).mpr (hforward T f hf), ?_⟩
    intro hf
    change MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := X) = snd G T ≫ f
    apply hdensity T
    intro g
    have h := (hker T f).mp hf g
    simpa [τ, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_whiskerLeft] using h
  have hlift (T : Over S) (f : T ⟶ X) :
      I ≤ f.left.ker ↔ ∃ g : T ⟶ F, g ≫ i = f := by
    constructor
    · intro hf
      let l : T.left ⟶ I.subscheme :=
        IsClosedImmersion.lift I.subschemeι f.left (by simpa using hf)
      have hl : l ≫ I.subschemeι = f.left := IsClosedImmersion.lift_fac _ _ _
      refine ⟨Over.homMk l ?_, ?_⟩
      · change l ≫ (I.subschemeι ≫ X.hom) = T.hom
        rw [← Category.assoc, hl, Over.w f]
      · apply Over.OverMorphism.ext
        exact hl
    · rintro ⟨g, rfl⟩
      change I ≤ (g.left ≫ I.subschemeι).ker
      simpa only [I.ker_subschemeι] using Scheme.Hom.le_ker_comp g.left I.subschemeι
  have hinj (T : Over S) : Function.Injective (fun g : T ⟶ F => g ≫ i) := by
    intro g g' h
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).mp
    exact congrArg Over.Hom.left h
  have hprop (T : Over S) (f : T ⟶ X) :
      f ∈ (fixedPointFunctor G X).obj (Opposite.op T) ↔ ∃ g : T ⟶ F, g ≫ i = f :=
    (hfixed T f).trans (hlift T f)
  have hrep : (fixedPointFunctor G X).toFunctor.IsRepresentable := by
    apply CategoryTheory.Functor.RepresentableBy.isRepresentable (Y := F)
    refine { homEquiv := ?_, homEquiv_comp := ?_ }
    · intro T
      refine Equiv.ofBijective
        (fun g : T ⟶ F => (⟨g ≫ i, (hprop T (g ≫ i)).mpr ⟨g, rfl⟩⟩ :
          (fixedPointFunctor G X).toFunctor.obj (Opposite.op T))) ?_
      constructor
      · intro g g' h
        exact hinj T (congrArg Subtype.val h)
      · intro f
        obtain ⟨g, hg⟩ := (hprop T f.val).mp f.property
        exact ⟨g, Subtype.ext hg⟩
    · intro T T' f g
      apply Subtype.ext
      exact Category.assoc _ _ _
  have hft : LocallyOfFiniteType F.hom := by
    change LocallyOfFiniteType (I.subschemeι ≫ X.hom)
    infer_instance
  have hfp : LocallyOfFinitePresentation F.hom :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr hft
  have hqc : QuasiCompact F.hom := by
    change QuasiCompact (I.subschemeι ≫ X.hom)
    infer_instance
  have hqs : QuasiSeparated F.hom := by
    change QuasiSeparated (I.subschemeι ≫ X.hom)
    infer_instance
  exact ⟨F, i, hclosed, hfp, hqc, hqs, hrep, fun T => ⟨hinj T, hprop T⟩⟩

end

end HodgeAtoms
