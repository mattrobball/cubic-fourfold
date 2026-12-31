module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.StructureSheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace HodgeAtoms

private theorem isIso_of_isPushout {D : Type*} [Category D] {A B B' R P Q : D} {f : A ⟶ B}
    {g : A ⟶ R} {i : B ⟶ P} {j : R ⟶ P} {f' : A ⟶ B'} {i' : B' ⟶ Q} {j' : R ⟶ Q}
    (h : IsPushout f g i j) (h' : IsPushout f' g i' j') (e : B ⟶ B') [IsIso e] (he : f ≫ e = f')
    (m : P ⟶ Q) (hi : i ≫ m = e ≫ i') (hj : j ≫ m = j') : IsIso m := by
  have h'' : IsPushout f g (e ≫ i') j' :=
    h'.of_iso (Iso.refl A) (asIso e).symm (Iso.refl R) (Iso.refl Q) (by simp [← he]) (by simp)
      (by simp) (by simp)
  have hm : m = (h.isoIsPushout _ _ h'').hom := by
    refine h.hom_ext ?_ ?_
    · rw [hi, IsPushout.inl_isoIsPushout_hom]
    · rw [hj, IsPushout.inr_isoIsPushout_hom]
  rw [hm]
  infer_instance

private theorem isIso_app_pullback_map_chart {C Y S T : Scheme.{u}} (π : C ⟶ S) (p : Y ⟶ S)
    (c : C ⟶ Y) (hc : c ≫ p = π) (g : T ⟶ S) {U : S.Opens} (hU : IsAffineOpen U) {O : Y.Opens}
    (hO : IsAffineOpen O) (hOU : O ≤ p ⁻¹ᵁ U) [IsIso (c.app O)] (hV : c ⁻¹ᵁ O ≤ π ⁻¹ᵁ U)
    (hpush : ∀ {R' : Type u} [CommRing R'] (α : Γ(S, U) ⟶ .of R') {C' : Scheme.{u}} (g' : C' ⟶ C)
      (π' : C' ⟶ Spec (.of R')), IsPullback g' π' π (Spec.map α ≫ hU.fromSpec) →
      IsPushout (α ≫ (Scheme.ΓSpecIso (.of R')).inv) (π.appLE U (c ⁻¹ᵁ O) hV)
        (π'.appLE ⊤ (g' ⁻¹ᵁ (c ⁻¹ᵁ O)) le_top) (g'.app (c ⁻¹ᵁ O)))
    {T' : T.Opens} (hT : IsAffineOpen T') (hTU : T' ≤ g ⁻¹ᵁ U) :
    IsIso ((pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)).app
      (pullback.fst p g ⁻¹ᵁ O ⊓ pullback.snd p g ⁻¹ᵁ T')) := by
  set cT := pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hcT
  have hfst : cT ≫ pullback.fst p g = pullback.fst π g ≫ c := by
    simp [hcT, pullback.map]
  have hsnd : cT ≫ pullback.snd p g = pullback.snd π g := by
    simp [hcT, pullback.map]
  set W := pullback.fst p g ⁻¹ᵁ O ⊓ pullback.snd p g ⁻¹ᵁ T' with hW
  set π' : ((pullback.snd π g ⁻¹ᵁ T' : (pullback π g).Opens) : Scheme) ⟶ Spec Γ(T, T') := (pullback.snd π g ∣_ T') ≫ hT.isoSpec.hom with hπ'
  set α := g.appLE U T' hTU with hα
  have hπ'T : π' ≫ hT.fromSpec = (pullback.snd π g ⁻¹ᵁ T').ι ≫ pullback.snd π g := by
    rw [hπ', Category.assoc, ← hT.isoSpec_inv_ι, Iso.hom_inv_id_assoc, morphismRestrict_ι]
  have hsq : IsPullback ((pullback.snd π g ⁻¹ᵁ T').ι ≫ pullback.fst π g) π' π (Spec.map α ≫ hU.fromSpec) := by
    rw [hα, hU.SpecMap_appLE_fromSpec g hT hTU]
    have h1 := (isPullback_morphismRestrict (pullback.snd π g) T').flip.paste_horiz
      (IsPullback.of_hasPullback π g)
    refine h1.of_iso (Iso.refl _) (Iso.refl _) hT.isoSpec (Iso.refl _) (by simp)
      (by simp [hπ']) (by simp) ?_
    rw [Iso.refl_hom, Category.comp_id, ← hT.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
  have hC := hpush α ((pullback.snd π g ⁻¹ᵁ T').ι ≫ pullback.fst π g) π' hsq
  have hY := Stacks.AlgebraicGeometry.isPushout_appLE_of_isPullback
    (IsPullback.of_hasPullback p g) hU hO hOU hT hTU (U' := W) rfl
  set Z := ((pullback.snd π g ⁻¹ᵁ T').ι ≫ pullback.fst π g) ⁻¹ᵁ (c ⁻¹ᵁ O) with hZ
  have hWpre : cT ⁻¹ᵁ W =
      pullback.fst π g ⁻¹ᵁ (c ⁻¹ᵁ O) ⊓ pullback.snd π g ⁻¹ᵁ T' := by
    rw [hW, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      hfst, hsnd, Scheme.Hom.comp_preimage]
  have himage : (pullback.snd π g ⁻¹ᵁ T').ι ''ᵁ Z = cT ⁻¹ᵁ W := by
    rw [hWpre, hZ, Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_comm]
  have hZle : Z ≤ (pullback.snd π g ⁻¹ᵁ T').ι ⁻¹ᵁ (cT ⁻¹ᵁ W) := by
    rw [← himage, Scheme.Hom.preimage_image_eq]
  have hιiso : IsIso ((pullback.snd π g ⁻¹ᵁ T').ι.appLE (cT ⁻¹ᵁ W) Z hZle) := by
    rw [Scheme.Opens.ι_appLE]
    have : IsIso (homOfLE himage.le) :=
      ⟨homOfLE himage.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact Functor.map_isIso _ (homOfLE himage.le).op
  have hm : IsIso (cT.app W ≫ (pullback.snd π g ⁻¹ᵁ T').ι.appLE (cT ⁻¹ᵁ W) Z hZle) := by
    refine isIso_of_isPushout (f' := π.appLE U (c ⁻¹ᵁ O) hV) (i' := ((pullback.snd π g ⁻¹ᵁ T').ι ≫ pullback.fst π g).app
      (c ⁻¹ᵁ O)) (j' := (Scheme.ΓSpecIso Γ(T, T')).inv ≫ π'.appLE ⊤ Z le_top) hY ?_
      (c.app O) ?_ _ ?_ ?_
    · refine hC.flip.of_iso (Iso.refl _) (Iso.refl _) (Scheme.ΓSpecIso Γ(T, T')) (Iso.refl _)
        (by simp) ?_ (by simp) (by simp [hZ]; try rfl)
      simp [hα]
    · rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [hc]
    · rw [Scheme.Hom.app_eq_appLE cT, Scheme.Hom.app_eq_appLE c,
        Scheme.Hom.app_eq_appLE ((pullback.snd π g ⁻¹ᵁ T').ι ≫ pullback.fst π g), Scheme.Hom.appLE_comp_appLE_assoc,
        Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [Category.assoc, hfst]
      rfl
    · rw [Scheme.Hom.app_eq_appLE cT, Scheme.Hom.appLE_comp_appLE_assoc,
        Scheme.Hom.appLE_comp_appLE]
      have h : ((pullback.snd π g ⁻¹ᵁ T').ι ≫ cT) ≫ pullback.snd p g = π' ≫ hT.fromSpec := by
        rw [Category.assoc, hsnd, hπ'T]
      have aux : ∀ (f' : _ ⟶ T)
          (_ : ((pullback.snd π g ⁻¹ᵁ T').ι ≫ cT) ≫ pullback.snd p g = f') (e), ∃ e',
          (((pullback.snd π g ⁻¹ᵁ T').ι ≫ cT) ≫ pullback.snd p g).appLE T' Z e =
            f'.appLE T' Z e' := by
        rintro f' rfl e
        exact ⟨e, rfl⟩
      refine (aux _ h _).choose_spec.trans ?_
      rw [Scheme.Hom.comp_appLE, hT.fromSpec_app_self, Category.assoc]
      exact congrArg (_ ≫ ·) (Scheme.Hom.map_appLE _ _ _)
  exact IsIso.of_isIso_comp_right _ ((pullback.snd π g ⁻¹ᵁ T').ι.appLE (cT ⁻¹ᵁ W) Z hZle)

/-- Let `c : C ⟶ Y` be a quasi-compact quasi-separated morphism over `S`, and suppose `Y` is
covered by affine opens `O`, lying over affine opens `U` of `S`, such that `c` is an isomorphism on
functions over `O` and the ring of functions on `c⁻¹ O` commutes with affine base change over `U`.
Then every base change of `c` along `T ⟶ S` is an isomorphism on functions over every open. -/
theorem isIso_app_pullback_map_of_charts {C Y S : Scheme.{u}} (π : C ⟶ S) (p : Y ⟶ S)
    (c : C ⟶ Y) (hc : c ≫ p = π) [QuasiCompact c] [QuasiSeparated c]
    (H : ∀ y : Y, ∃ (U : S.Opens) (hU : IsAffineOpen U) (O : Y.Opens) (V : C.Opens)
      (hV : V ≤ π ⁻¹ᵁ U), c ⁻¹ᵁ O = V ∧ IsAffineOpen O ∧ O ≤ p ⁻¹ᵁ U ∧ y ∈ O ∧
      IsIso (c.app O) ∧
      ∀ {R' : Type u} [CommRing R'] (α : Γ(S, U) ⟶ .of R') {C' : Scheme.{u}} (g' : C' ⟶ C)
        (π' : C' ⟶ Spec (.of R')), IsPullback g' π' π (Spec.map α ≫ hU.fromSpec) →
        IsPushout (α ≫ (Scheme.ΓSpecIso (.of R')).inv) (π.appLE U V hV)
          (π'.appLE ⊤ (g' ⁻¹ᵁ V) le_top) (g'.app V))
    {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens) :
    IsIso ((pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)).app W) := by
  set cT := pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hcT
  have hfst : cT ≫ pullback.fst p g = pullback.fst π g ≫ c := by
    simp [hcT, pullback.map]
  have hsnd : cT ≫ pullback.snd p g = pullback.snd π g := by
    simp [hcT, pullback.map]
  have hsq : IsPullback (pullback.fst π g) cT c (pullback.fst p g) := by
    refine IsPullback.of_bot ?_ hfst.symm (IsPullback.of_hasPullback p g)
    rw [hsnd, hc]
    exact IsPullback.of_hasPullback π g
  have : QuasiCompact cT := MorphismProperty.of_isPullback (P := @QuasiCompact) hsq inferInstance
  have : QuasiSeparated cT :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) hsq inferInstance
  have hcov : ⨆ O : { O : (pullback p g).Opens // IsAffineOpen O ∧ IsIso (cT.app O) },
      O.1 = ⊤ := by
    refine eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ?_
    obtain ⟨U, hU, O, V, hV, hOV, hO, hOU, hxO, hiso, hpush⟩ := H (pullback.fst p g x)
    subst hOV
    have hx : pullback.snd p g x ∈ g ⁻¹ᵁ U := by
      change g (pullback.snd p g x) ∈ U
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      exact hOU hxO
    obtain ⟨T', hT, hxT, hTU⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨⟨pullback.fst p g ⁻¹ᵁ O ⊓ pullback.snd p g ⁻¹ᵁ T',
      Stacks.AlgebraicGeometry.IsAffineOpen.inf_preimage_of_isPullback
        (IsPullback.of_hasPullback p g) hU hO hOU hT hTU rfl,
      isIso_app_pullback_map_chart π p c hc g hU hO hOU hV hpush hT hTU⟩, hxO, hxT⟩
  have : IsIso cT.c := by
    refine Stacks.AlgebraicGeometry.isIso_c_of_isIso_app_basicOpen cT
      (fun O : { O : (pullback p g).Opens // IsAffineOpen O ∧ IsIso (cT.app O) } => O.1)
      (fun O => O.2.1) hcov fun O r => ?_
    have := O.2.2
    exact Stacks.AlgebraicGeometry.isIso_app_basicOpen cT O.2.1
      (QuasiCompact.isCompact_preimage (f := cT) _ O.1.2 O.2.1.isCompact)
      (cT.isQuasiSeparated_preimage O.2.1.isQuasiSeparated) r
  exact inferInstanceAs (IsIso (cT.c.app (op W)))

/-- Let `c : C ⟶ Y` be a morphism over `S`, and suppose `Y` is covered by affine opens `O`, lying
over affine opens `U` of `S`, such that `c` is an isomorphism on functions over `O` and the ring of
functions on `c⁻¹ O` is flat and of finite presentation over that of `U`. Then `Y` is flat and
locally of finite presentation over `S`. -/
theorem flat_locallyOfFinitePresentation_of_charts {C Y S : Scheme.{u}} (π : C ⟶ S) (p : Y ⟶ S)
    (c : C ⟶ Y) (hc : c ≫ p = π)
    (H : ∀ y : Y, ∃ (U : S.Opens) (_ : IsAffineOpen U) (O : Y.Opens) (V : C.Opens)
      (hV : V ≤ π ⁻¹ᵁ U), c ⁻¹ᵁ O = V ∧ IsAffineOpen O ∧ O ≤ p ⁻¹ᵁ U ∧ y ∈ O ∧
      IsIso (c.app O) ∧ (π.appLE U V hV).hom.Flat ∧ (π.appLE U V hV).hom.FinitePresentation) :
    Flat p ∧ LocallyOfFinitePresentation p := by
  choose U hU O V hV hOV hO hOU hy hiso hflat hfp using H
  have hcov : ⨆ y, O y = ⊤ := eq_top_iff.mpr fun y _ => Opens.mem_iSup.mpr ⟨y, hy y⟩
  have key : ∀ y, (p.appLE (U y) (O y) (hOU y)).hom.Flat ∧
      (p.appLE (U y) (O y) (hOU y)).hom.FinitePresentation := by
    intro y
    have := hiso y
    have hcV : c ⁻¹ᵁ O y ≤ π ⁻¹ᵁ U y := (hOV y).le.trans (hV y)
    have h1 : p.appLE (U y) (O y) (hOU y) ≫ c.app (O y) = π.appLE (U y) (c ⁻¹ᵁ O y) hcV := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [hc]
    have h2 : p.appLE (U y) (O y) (hOU y) =
        π.appLE (U y) (c ⁻¹ᵁ O y) hcV ≫ inv (c.app (O y)) := by
      rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have h3 : (π.appLE (U y) (c ⁻¹ᵁ O y) hcV).hom.Flat ∧
        (π.appLE (U y) (c ⁻¹ᵁ O y) hcV).hom.FinitePresentation := by
      have aux : ∀ (Z : C.Opens) (hZ : Z ≤ π ⁻¹ᵁ U y), Z = V y →
          (π.appLE (U y) Z hZ).hom.Flat ∧ (π.appLE (U y) Z hZ).hom.FinitePresentation := by
        rintro Z hZ rfl
        exact ⟨hflat y, hfp y⟩
      exact aux _ hcV (hOV y)
    have hbij : Function.Bijective (inv (c.app (O y))).hom :=
      ConcreteCategory.bijective_of_isIso _
    rw [h2, CommRingCat.hom_comp]
    exact ⟨h3.1.comp (RingHom.Flat.of_bijective hbij),
      (RingHom.FinitePresentation.of_bijective hbij).comp h3.2⟩
  have hfac : ∀ y, (O y).ι ≫ p =
      (hO y).isoSpec.hom ≫ Spec.map (p.appLE (U y) (O y) (hOU y)) ≫ (hU y).fromSpec := by
    intro y
    rw [(hU y).SpecMap_appLE_fromSpec p (hO y) (hOU y), ← (hO y).isoSpec_inv_ι, Category.assoc,
      Iso.hom_inv_id_assoc]
  constructor
  · have : IsZariskiLocalAtSource @Flat :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) O hcov fun y => ?_
    have : Flat (Spec.map (p.appLE (U y) (O y) (hOU y))) :=
      (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (key y).1
    rw [hfac]
    infer_instance
  · have : IsZariskiLocalAtSource @LocallyOfFinitePresentation :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) O hcov
      fun y => ?_
    have : LocallyOfFinitePresentation (Spec.map (p.appLE (U y) (O y) (hOU y))) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr (key y).2
    rw [hfac]
    infer_instance

end HodgeAtoms
