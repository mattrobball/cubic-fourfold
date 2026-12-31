module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras

/-! # Maps from `Spec A` to a locally finite type scheme factor through a finitely generated subalgebra -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

section Limit

variable {I : Type u} [Category.{u} I] {S X : Scheme.{u}} (D : I ⥤ Scheme.{u})
  (t : D ⟶ (Functor.const I).obj S) (f : X ⟶ S) (c : Cone D) (hc : IsLimit c)

attribute [local simp] Scheme.Hom.resLE_comp_resLE

include hc in
/-- Affine case. If `X = Spec C` is of finite type over affine `S = Spec A`, then every map from
a cofiltered limit of affine `S`-schemes to `X` factors through a stage whenever all limit
projections are scheme-theoretically dominant. In affine coordinates, lift the images of finitely
many algebra generators to a common stage; injectivity of its ring map to the limit ring makes
every relation that vanishes in the limit already vanish at that stage. The proof below implements
this finite-type deduction using the finite-presentation case of EGA IV, 8.8.2.3, followed by a
lift across the closed immersion of `X` into affine space. -/
private lemma exists_π_app_comp_eq_of_locallyOfFiniteType_of_isAffine
    [IsCofiltered I] [LocallyOfFiniteType f]
    [IsAffine S] [IsAffine X] [∀ i, IsAffine (D.obj i)]
    (hdom : ∀ i, IsSchemeTheoreticallyDominant (c.π.app i))
    (a : c.pt ⟶ X) (ha : c.π ≫ t = (Functor.const _).map (a ≫ f)) :
    ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i := by
  obtain ⟨P, ι, p, hι, hp, hιp⟩ : ∃ (P : Scheme.{u}) (ι : X ⟶ P) (p : P ⟶ S),
      IsClosedImmersion ι ∧ LocallyOfFinitePresentation p ∧ ι ≫ p = f := by
    have hf : f.appTop.hom.FiniteType := HasRingHomProperty.iff_of_isAffine.mp ‹_›
    let := f.appTop.hom.toAlgebra
    obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hf
    refine ⟨Spec (.of (MvPolynomial (Fin n) Γ(S, ⊤))),
      X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom π.toRingHom),
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (MvPolynomial (Fin n) Γ(S, ⊤)))) ≫
        S.isoSpec.inv, ?_, ?_, ?_⟩
    · have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π.toRingHom) hπ
      infer_instance
    · have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
          (algebraMap Γ(S, ⊤) (MvPolynomial (Fin n) Γ(S, ⊤))))) :=
        HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
      infer_instance
    · have e : CommRingCat.ofHom (algebraMap Γ(S, ⊤) (MvPolynomial (Fin n) Γ(S, ⊤))) ≫
          CommRingCat.ofHom π.toRingHom = f.appTop := by
        ext x
        exact π.commutes x
      rw [Category.assoc, ← Spec.map_comp_assoc, e, Scheme.isoSpec_hom_naturality_assoc,
        Iso.hom_inv_id, Category.comp_id]
  have : ∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h) := fun _ ↦ inferInstance
  obtain ⟨i, g, hg, hg'⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t p c hc (a ≫ ι)
      (by rw [ha, ← hιp, Category.assoc])
  have hker : ι.ker ≤ g.ker := by
    have := hdom i
    have := isAffineHom_π_app D c hc i
    have h1 : (c.π.app i ≫ g).ker = g.ker := by
      rw [Scheme.Hom.ker_comp, (c.π.app i).ker_eq_bot, Scheme.IdealSheafData.map_bot]
    rw [← h1, hg]
    exact a.le_ker_comp ι
  refine ⟨i, IsClosedImmersion.lift ι g hker, ?_, ?_⟩
  · rw [← cancel_mono ι]
    simp [hg]
  · rw [← hιp, IsClosedImmersion.lift_fac_assoc, hg']

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open TopologicalSpace Scheme in
include hc in
/-- Variant of `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` for `X` locally of
finite type over `S`, when every projection of the limit is scheme-theoretically dominant. -/
private lemma exists_π_app_comp_eq_of_locallyOfFiniteType
    [IsCofiltered I] [LocallyOfFiniteType f]
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hdom : ∀ i, IsSchemeTheoreticallyDominant (c.π.app i))
    (a : c.pt ⟶ X) (ha : c.π ≫ t = (Functor.const _).map (a ≫ f)) :
    ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i := by
  -- The open cover of `c := lim Dᵢ` indexed by triplets of affine opens `(U, V, W)` with
  -- `U ⊆ c`, `V ⊆ X`, `W ⊆ S` such that `U` maps to `V` maps to `W`.
  have 𝒰 := (c.pt.isBasis_affineOpens).isOpenCover_mem_and_le
    (((X.isBasis_affineOpens).isOpenCover_mem_and_le
    ((S.isBasis_affineOpens).isOpenCover.comap f.base.hom)).comap a.base.hom)
  -- By qcqs, this cover descends to some finite affine open cover `𝒱` of `Dᵢ`.
  obtain ⟨i, s, 𝒱, h𝒱, h𝒱𝒰⟩ :=
    Scheme.exists_isOpenCover_and_isAffine D c hc _ 𝒰 fun U ↦ U.property.1
  obtain ⟨i', fi'i, hi'⟩ : ∃ (i' : I) (fi'i : i' ⟶ i),
      ∀ j, D.map fi'i ⁻¹ᵁ 𝒱 j ≤ t.app i' ⁻¹ᵁ j.val.val.2.val.2.val := by
    choose k fk hk using fun j ↦ exists_map_preimage_le_map_preimage D c hc (h𝒱𝒰 j).1.isCompact
      (V := t.app i ⁻¹ᵁ j.val.val.2.val.2.val) (by
      rw [← Hom.comp_preimage, ← NatTrans.comp_app, ha]
      exact (h𝒱𝒰 j).2.symm.trans_le (j.val.prop.2.trans (a.preimage_mono j.val.val.2.prop.2)))
    obtain ⟨i', fi'i, fi', hfi'⟩ := IsCofiltered.wideCospan fk
    refine ⟨i', fi'i, fun j ↦ ?_⟩
    rw [← hfi', Functor.map_comp, Hom.comp_preimage]
    refine (Hom.preimage_mono _ (hk _)).trans ?_
    simp only [← Hom.comp_preimage, t.naturality, Functor.const_obj_obj,
      Functor.const_obj_map, Category.comp_id, le_refl]
  -- Using the affine version `exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_isAffine`,
  -- one can now factor `Dⱼ ⁻¹ 𝒱ⱼ ⟶ lim Dᵢ ⟶ X` through some `Dⱼₖ ⁻¹ 𝒱ⱼ` for each `𝒱ⱼ`,
  -- and by finite-ness we may chose a fixed `k` that works for every `j`.
  have : ∃ k, ∃ (fk : k ⟶ i), ∀ j, ∃ (ak : ↑(D.map fk ⁻¹ᵁ 𝒱 j) ⟶ X),
      ak ≫ f = Opens.ι _ ≫ t.app k ∧ c.π.app _ ∣_ _ ≫ ak = Opens.ι _ ≫ a := by
    let 𝒱' := (D.map fi'i ⁻¹ᵁ 𝒱 ·)
    have h𝒱'𝒰 (j : s) : c.π.app i' ⁻¹ᵁ 𝒱' j = j.val.val.1 := by
      rw [← Hom.comp_preimage, c.w fi'i]; exact (h𝒱𝒰 j).2.symm
    have _ (j k) : IsAffine ((opensDiagram D i' (𝒱' j)).obj k) := ((h𝒱𝒰 _).1.preimage _).preimage _
    let t𝒱 (j : _) : opensDiagram D i' (𝒱' j) ⟶ (Functor.const (Over i')).obj j.val.val.2.val.2 :=
    { app k := (t.app k.left).resLE _ _ <| by
        refine (Hom.preimage_mono _ (hi' _)).trans ?_
        simp only [Functor.const_obj_obj, ← Hom.comp_preimage, t.naturality,
          Functor.const_obj_map, Category.comp_id, le_refl]
      naturality {k₁ k₂} f₁₂ := by simp [Hom.resLE_comp_resLE] }
    have (j : s) : IsAffine j.val.val.2.val.1 := j.val.val.2.prop.1
    have hres : ∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant g]
        [QuasiCompact g] (U : Z.Opens) (V : Y.Opens) (e : V ≤ g ⁻¹ᵁ U), V = g ⁻¹ᵁ U →
        IsSchemeTheoreticallyDominant (g.resLE U V e) := by
      intro Y Z g _ _ U V e hV
      subst hV
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict g U).flip
    have hdom' (j : s) (k : Over i') :
        IsSchemeTheoreticallyDominant ((opensCone D c i' (𝒱' j)).π.app k) := by
      have := hdom k.left
      have := isAffineHom_π_app D c hc k.left
      exact hres _ _ _ _ (by simp only [𝒱', ← Hom.comp_preimage, c.w_assoc, c.w])
    choose k ak hk hk' using fun j ↦ exists_π_app_comp_eq_of_locallyOfFiniteType_of_isAffine
      _ (t𝒱 j) (f.resLE _ _ j.val.val.2.prop.2) _ (isLimitOpensCone D c hc i' (𝒱' j)) (hdom' j)
      (a.resLE _ _ ((h𝒱'𝒰 _).trans_le j.val.prop.2)) (by
      ext k
      simp [t𝒱, Hom.resLE_comp_resLE, show c.π.app k.left ≫ t.app k.left = a ≫ f from
        congr(($ha).app k.left)])
    obtain ⟨i'', fi''i', fi'', hi''⟩ := IsCofiltered.wideCospan fun j ↦ (k j).hom
    refine ⟨i'', fi''i' ≫ fi'i, fun j ↦
      ⟨Scheme.homOfLE _ ?_ ≫ D.map (fi'' _) ∣_ _ ≫ ak j ≫ Opens.ι _, ?_, ?_⟩⟩
    · simp only [← Hom.comp_preimage, ← Functor.map_comp, 𝒱', reassoc_of% hi'']; rfl
    · have : ak j ≫ Opens.ι _ ≫ f = Opens.ι _ ≫ t.app (k j).left := by
        simpa [t𝒱] using! congr($(hk' j) ≫ Opens.ι _)
      simp [this]
    · have e : c.π.app i'' ⁻¹ᵁ D.map (fi''i' ≫ fi'i) ⁻¹ᵁ 𝒱 j ≤ c.π.app i' ⁻¹ᵁ 𝒱' j := by
        simp only [← Hom.comp_preimage, Cone.w, 𝒱']; rfl
      simpa [← AlgebraicGeometry.Scheme.Hom.resLE_eq_morphismRestrict,
        Scheme.Hom.resLE_comp_resLE_assoc] using! congr(Scheme.homOfLE _ e ≫ $(hk j) ≫ Opens.ι _)
  choose k fki ak hak hak' using this
  -- We may then find an `l` for each `j₁` and `j₂` such that the map `Dⱼ₁ₗ ⁻¹ 𝒱ⱼ₁ ⟶ X` and
  -- `Dⱼ₂ₗ ⁻¹ 𝒱ⱼ₂ ⟶ X` agrees on the intersection in `Dₗ`.
  -- And again by finiteness we may choose a global `l`.
  obtain ⟨l, flk, hl⟩ : ∃ (l : I) (flk : l ⟶ k), ∀ j₁ j₂, Scheme.homOfLE _ inf_le_left ≫
      D.map flk ∣_ _ ≫ ak j₁ = Scheme.homOfLE _ inf_le_right ≫ D.map flk ∣_ _ ≫ ak j₂ := by
    let 𝒱' := (D.map fki ⁻¹ᵁ 𝒱 ·)
    have (j₁ j₂ : s) : ∃ (l : I) (flk : l ⟶ k), Scheme.homOfLE _ inf_le_left ≫ D.map flk ∣_ _ ≫
        ak j₁ = Scheme.homOfLE _ inf_le_right ≫ D.map flk ∣_ _ ≫ ak j₂ := by
      have _ (x) : CompactSpace ↥((opensDiagram D k (𝒱' j₁ ⊓ 𝒱' j₂)).obj x) :=
        isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ (𝒱' j₁ ⊓ 𝒱' j₂).isOpen
          (((h𝒱𝒰 _).1.preimage _).isCompact.inter_of_isOpen ((h𝒱𝒰 _).1.preimage _).isCompact
            (D.map fki ⁻¹ᵁ 𝒱 j₁).is_open' (D.map fki ⁻¹ᵁ 𝒱 j₂).is_open'))
      obtain ⟨⟨l, ⟨⟨⟩⟩, flk⟩, ⟨flk', ⟨⟨⟨⟩⟩⟩, h⟩, e⟩ :=
        Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType _
          (opensDiagramι .. ≫ (Over.forget k).whiskerLeft t) f _
          (isLimitOpensCone D c hc k (𝒱' j₁ ⊓ 𝒱' j₂)) (i := .mk (𝟙 k))
          (Scheme.homOfLE _ (by simp [𝒱']) ≫ ak j₁) (Scheme.homOfLE _ (by simp [𝒱']) ≫ ak j₂)
          (by simp [hak]) (by simp [hak]) (by simp; simp [Hom.resLE, hak'])
      obtain rfl : flk = flk' := by simpa using! h.symm
      refine ⟨l, flk, by simpa [← Scheme.Hom.resLE_eq_morphismRestrict] using! e⟩
    choose l flk hflk using this
    obtain ⟨l', fl'k, fl'l, hl'⟩ := IsCofiltered.wideCospan (I := s × s) fun x ↦ flk x.1 x.2
    refine ⟨l', fl'k, fun j₁ j₂ ↦ ?_⟩
    have H : (D.map fl'k ≫ D.map fki) ⁻¹ᵁ (𝒱 j₁ ⊓ 𝒱 j₂) ≤
        (D.map (fl'l (j₁, j₂)) ≫ D.map (flk j₁ j₂) ≫ D.map fki) ⁻¹ᵁ (𝒱 j₁ ⊓ 𝒱 j₂) := by
      simp only [← Functor.map_comp, reassoc_of% hl']; rfl
    simpa [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_resLE_assoc,
      ← Functor.map_comp, hl'] using! congr((D.map (fl'l (j₁, j₂))).resLE _ _ H ≫ $(hflk j₁ j₂))
  -- We may glue the morphisms into `Dₗ ⟶ X` and verify that it indeed satisfies the hypothesis.
  let h𝒲 := (h𝒱.comap (D.map fki).base.hom).comap (D.map flk).base.hom
  let 𝒲 := Scheme.openCoverOfIsOpenCover _ (D.map flk ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 ·) h𝒲
  let F := 𝒲.glueMorphisms (fun j ↦ D.map flk ∣_ D.map fki ⁻¹ᵁ 𝒱 j ≫ ak j) (fun j₁ j₂ ↦ by
      rw [← cancel_epi (isPullback_opens_inf _ _).isoPullback.hom]
      simpa [𝒲] using! hl j₁ j₂)
  have hF (j : s) : (D.map flk ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 j).ι ≫ F = D.map flk ∣_ _ ≫ ak j :=
    Scheme.Cover.ι_glueMorphisms ..
  refine ⟨l, F, ?_, ?_⟩
  · refine Cover.hom_ext (𝒲.pullback₁ (c.π.app l)) _ _ fun j ↦ ?_
    rw [← cancel_epi (isPullback_morphismRestrict _ _).flip.isoPullback.hom]
    dsimp [𝒲]
    simp only [pullback.condition_assoc, IsPullback.isoPullback_hom_snd_assoc,
      IsPullback.isoPullback_hom_fst_assoc, hF]
    have h : c.π.app l ⁻¹ᵁ D.map flk ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 j ≤ c.π.app k ⁻¹ᵁ D.map fki ⁻¹ᵁ 𝒱 j := by
      simp only [← Hom.comp_preimage, c.w_assoc, c.w]; rfl
    simpa [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_resLE_assoc] using!
      congr(Scheme.homOfLE _ h ≫ $(hak' j))
  · refine 𝒲.hom_ext _ _ fun j ↦ ?_
    simp [F, Cover.ι_glueMorphisms_assoc, hak]; rfl

end Limit

/-- A morphism of `R`-schemes from `Spec A` to an `R`-scheme locally of finite type factors through
`Spec A₀` for a finitely generated `R`-subalgebra `A₀` of `A`. No finite presentation is needed,
because the transition maps of the system of subalgebras are injective on rings. -/
@[blueprint "def.stack_layer.users.degree_substack.spec_map_factors_fg_subalgebra"]
theorem spec_map_factors_fg_subalgebra
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (T : Over (Spec (.of R))) (hT : LocallyOfFiniteType T.hom)
    (φ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ T) :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧
      ∃ g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) ⟶ T,
        Over.homMk (Spec.map (CommRingCat.ofHom A₀.val.toRingHom))
          (by simp only [Over.mk_hom, ← Spec.map_comp]; rfl) ≫ g = φ := by
  classical
  have := hT
  have : IsDirectedOrder {B : Subalgebra R A // B.FG} :=
    ⟨fun B C ↦ ⟨⟨B.1 ⊔ C.1, B.2.sup C.2⟩, show B.1 ≤ B.1 ⊔ C.1 from le_sup_left,
      show C.1 ≤ B.1 ⊔ C.1 from le_sup_right⟩⟩
  have : Nonempty {B : Subalgebra R A // B.FG} := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
  have : IsFiltered {B : Subalgebra R A // B.FG} := inferInstance
  obtain ⟨hc⟩ := spec_isLimit_fg_subalgebras R A
  -- `Spec` of an injective ring map is scheme-theoretically dominant.
  have hdom : ∀ {R' A' : CommRingCat.{u}} (ψ : R' ⟶ A'), Function.Injective ψ →
      IsSchemeTheoreticallyDominant (Spec.map ψ) := by
    intro R' A' ψ hψ
    have hinj : Function.Injective (Spec.map ψ).appTop := by
      intro x y hxy
      have := congr((Scheme.ΓSpecIso A').hom $hxy)
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality] at this
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R').hom).1 (hψ this)
    rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact Scheme.IdealSheafData.ext_of_isAffine (by simp)
  obtain ⟨B, g, hg, hg'⟩ := exists_π_app_comp_eq_of_locallyOfFiniteType _
    { app := fun B ↦ Spec.map (CommRingCat.ofHom (algebraMap R B.unop.1))
      naturality := fun B C f ↦ by
        dsimp
        rw [Category.comp_id, ← Spec.map_comp]
        rfl } T.hom _ hc
    (fun B ↦ hdom _ Subtype.val_injective) φ.left (by
      ext B
      have := Over.w φ
      dsimp at this ⊢
      rw [this, ← Spec.map_comp]
      rfl)
  exact ⟨B.unop.1, B.unop.2, Over.homMk g hg', Over.OverMorphism.ext hg⟩

end HodgeAtoms.Stack
