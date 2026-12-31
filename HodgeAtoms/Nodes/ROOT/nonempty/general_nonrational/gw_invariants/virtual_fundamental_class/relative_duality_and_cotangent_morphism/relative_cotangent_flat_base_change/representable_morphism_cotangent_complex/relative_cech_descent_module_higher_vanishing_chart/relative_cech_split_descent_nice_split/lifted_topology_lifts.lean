module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.lifted_topology_functors
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOverASheafOfSets
import StacksFrontier.CategoryTheory.Sites.Topos.PresheafLocalization

public section

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Cohomology.SheafOfSets

namespace HodgeAtoms

universe u v₁ v₂ v₃ u₁ u₂ u₃

section

variable {𝒮 : Type u₁} {A : Type u₂} {B : Type u₃} [Category.{v₁} 𝒮] [Category.{v₂} A]
  [Category.{v₃} B]

/-- Two cartesian arrows with isomorphic images in the base differ by an isomorphism. -/
theorem exists_isIso_comp_eq_of_isStronglyCartesian (s : A ⥤ 𝒮) {a₁ a₂ a : A} (φ₁ : a₁ ⟶ a)
    (φ₂ : a₂ ⟶ a) (h₁ : s.IsStronglyCartesian (s.map φ₁) φ₁)
    (h₂ : s.IsStronglyCartesian (s.map φ₂) φ₂) (e : s.obj a₁ ≅ s.obj a₂)
    (he : e.hom ≫ s.map φ₂ = s.map φ₁) : ∃ k : a₂ ⟶ a₁, IsIso k ∧ k ≫ φ₁ = φ₂ := by
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := existsUnique_of_isStronglyCartesian s φ₁ h₁ φ₂ e.inv
    (by rw [← he, e.inv_hom_id_assoc])
  obtain ⟨l, ⟨hl, hl'⟩, -⟩ := existsUnique_of_isStronglyCartesian s φ₂ h₂ φ₁ e.hom he
  refine ⟨k, ⟨l, ?_, ?_⟩, hk⟩
  · refine (existsUnique_of_isStronglyCartesian s φ₂ h₂ φ₂ (𝟙 _) (Category.id_comp _)).unique
      ⟨by rw [Category.assoc, hl, hk], by rw [s.map_comp, hk', hl', e.inv_hom_id]⟩
      ⟨Category.id_comp _, s.map_id _⟩
  · refine (existsUnique_of_isStronglyCartesian s φ₁ h₁ φ₁ (𝟙 _) (Category.id_comp _)).unique
      ⟨by rw [Category.assoc, hk, hl], by rw [s.map_comp, hk', hl', e.hom_inv_id]⟩
      ⟨Category.id_comp _, s.map_id _⟩

/-- A functor over `𝒮` between categories with lifted topologies is continuous and cocontinuous
when every arrow of the class `E` has a cartesian lift whose image is again cartesian. -/
theorem isContinuous_isCocontinuous_of_lifts (F : A ⥤ B) (s : B ⥤ 𝒮) (κ : Precoverage 𝒮)
    (E : MorphismProperty 𝒮) (JA : GrothendieckTopology A) (JB : GrothendieckTopology B)
    [E.IsStableUnderBaseChange] [E.RespectsIso]
    (hE : ∀ ⦃X Y Z : 𝒮⦄ (f : X ⟶ Z) (g : Y ⟶ Z), E f → HasPullback f g)
    (hκ : ∀ ⦃V : 𝒮⦄ (R : Presieve V), R ∈ κ V → ∀ ⦃V'⦄ (t : V' ⟶ V), R t → E t)
    (hA : IsLiftedTopology (F ⋙ s) κ JA) (hB : IsLiftedTopology s κ JB)
    (hl : ∀ (a : A) ⦃V : 𝒮⦄ (t : V ⟶ s.obj (F.obj a)), E t →
      ∃ (a' : A) (φ : a' ⟶ a), IsCartesianLiftOf (F ⋙ s) φ t ∧
        s.IsStronglyCartesian (s.map (F.map φ)) (F.map φ)) :
    F.IsContinuous JA JB ∧ F.IsCocontinuous JA JB := by
  have hl' : ∀ (a : A) ⦃V : 𝒮⦄ (t : V ⟶ s.obj (F.obj a)), E t →
      ∃ (a' : A) (φ : a' ⟶ a), IsCartesianLiftOf (F ⋙ s) φ t := fun a V t ht =>
    let ⟨a', φ, h, _⟩ := hl a t ht; ⟨a', φ, h⟩
  refine ⟨isContinuous_of_isLiftedTopology F s κ E JA JB hE hκ hA hB hl' ?_,
    isCocontinuous_of_isLiftedTopology F s κ E JA JB hκ hA hB hl'⟩
  intro a' a φ hφ hEφ
  obtain ⟨a₁, φ₁, h₁, h₂⟩ := hl a (s.map (F.map φ)) hEφ
  obtain ⟨h₃, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 h₁
  obtain ⟨k, hk, rfl⟩ := exists_isIso_comp_eq_of_isStronglyCartesian (F ⋙ s) φ₁ φ h₃ hφ e he
  rw [F.map_comp, s.map_comp]
  have : IsIso (F.map k) := inferInstance
  exact inferInstance

end

section Elements

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {T : Type u} [SmallCategory T]

/-- An arrow of the category of elements which is cartesian in the underlying category is
cartesian. -/
theorem isStronglyCartesian_elements (s : T ⥤ 𝒮) (L : Tᵒᵖ ⥤ Type u)
    {x' x : CostructuredArrow (yoneda (C := T)) L} (φ : x' ⟶ x)
    (h : s.IsStronglyCartesian (s.map φ.left) φ.left) :
    (CostructuredArrow.proj yoneda L ⋙ s).IsStronglyCartesian
      ((CostructuredArrow.proj yoneda L ⋙ s).map φ) φ where
  toIsHomLift := inferInstance
  universal_property' {y} g ψ hψ := by
    have hw : g ≫ s.map φ.left = s.map ψ.left :=
      IsHomLift.eq_of_isHomLift (CostructuredArrow.proj yoneda L ⋙ s)
        (g ≫ (CostructuredArrow.proj yoneda L ⋙ s).map φ) ψ
    obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := existsUnique_of_isStronglyCartesian s φ.left h ψ.left g hw
    have hkw : yoneda.map k ≫ x'.hom = y.hom := by
      rw [← CostructuredArrow.w φ, ← CostructuredArrow.w ψ, ← Category.assoc, ← yoneda.map_comp, hk]
    refine ⟨CostructuredArrow.homMk k hkw, ⟨?_, ?_⟩, ?_⟩
    · subst hk'
      exact inferInstanceAs ((CostructuredArrow.proj yoneda L ⋙ s).IsHomLift
        ((CostructuredArrow.proj yoneda L ⋙ s).map (CostructuredArrow.homMk k hkw : y ⟶ x'))
        (CostructuredArrow.homMk k hkw : y ⟶ x'))
    · exact CostructuredArrow.hom_ext _ _ hk
    · rintro k' ⟨hk₁, hk₂⟩
      refine CostructuredArrow.hom_ext _ _ (hu k'.left ⟨congrArg CommaMorphism.left hk₂, ?_⟩)
      exact (IsHomLift.eq_of_isHomLift (CostructuredArrow.proj yoneda L ⋙ s) g k').symm

/-- A cartesian lift in the underlying category gives one in the category of elements. -/
theorem exists_isCartesianLiftOf_elements (s : T ⥤ 𝒮) (L : Tᵒᵖ ⥤ Type u)
    (x : CostructuredArrow (yoneda (C := T)) L) {V : 𝒮} (t : V ⟶ s.obj x.left)
    {a' : T} (φ : a' ⟶ x.left) (h : IsCartesianLiftOf s φ t) :
    IsCartesianLiftOf (CostructuredArrow.proj yoneda L ⋙ s)
      (CostructuredArrow.homMk φ rfl : CostructuredArrow.mk (yoneda.map φ ≫ x.hom) ⟶ x) t := by
  obtain ⟨h₁, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 h
  exact (isCartesianLiftOf_iff _ _ _).2 ⟨isStronglyCartesian_elements s L _ h₁, e, he⟩

/-- An arrow of the category of elements which is cartesian there is cartesian in the underlying
category. -/
theorem isStronglyCartesian_of_elements (s : T ⥤ 𝒮) (L : Tᵒᵖ ⥤ Type u)
    {x' x : CostructuredArrow (yoneda (C := T)) L} (φ : x' ⟶ x)
    (h : (CostructuredArrow.proj yoneda L ⋙ s).IsStronglyCartesian
      ((CostructuredArrow.proj yoneda L ⋙ s).map φ) φ) :
    s.IsStronglyCartesian (s.map φ.left) φ.left where
  toIsHomLift := inferInstance
  universal_property' {b} g ψ hψ := by
    have hw : g ≫ s.map φ.left = s.map ψ :=
      IsHomLift.eq_of_isHomLift s (g ≫ s.map φ.left) ψ
    obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := existsUnique_of_isStronglyCartesian
      (CostructuredArrow.proj yoneda L ⋙ s) φ h
      (CostructuredArrow.homMk ψ rfl : CostructuredArrow.mk (yoneda.map ψ ≫ x.hom) ⟶ x) g hw
    refine ⟨k.left, ⟨?_, congrArg CommaMorphism.left hk⟩, ?_⟩
    · subst hk'
      exact inferInstanceAs (s.IsHomLift (s.map k.left) k.left)
    · rintro k' ⟨hk₁, hk₂⟩
      have hkw : yoneda.map k' ≫ x'.hom = yoneda.map ψ ≫ x.hom := by
        rw [← CostructuredArrow.w φ, ← Category.assoc, ← yoneda.map_comp, hk₂]
      have := hu (CostructuredArrow.homMk k' hkw)
        ⟨CostructuredArrow.hom_ext _ _ hk₂, (IsHomLift.eq_of_isHomLift s g k').symm⟩
      exact congrArg CommaMorphism.left this

/-- The site of elements of a sheaf of sets on a site with a lifted topology has a lifted
topology. -/
theorem isLiftedTopology_elements (s : T ⥤ 𝒮) (κ : Precoverage 𝒮) (JT : GrothendieckTopology T)
    (hT : IsLiftedTopology s κ JT) (L : Sheaf JT (Type u)) :
    IsLiftedTopology (CostructuredArrow.proj (yoneda (C := T)) L.obj ⋙ s) κ
      (localizedTopology JT L) := by
  refine (isLiftedTopology_iff _ _ _).2 fun x S => ?_
  refine (Stacks.Sites.PresheafLocalization.mem_restrictedTopology_iff L.obj JT x S).trans
    (((isLiftedTopology_iff _ _ _).1 hT _ _).trans ?_)
  constructor
  · rintro ⟨R, hR, h⟩
    refine ⟨R, hR, fun V t ht => ?_⟩
    obtain ⟨a', φ, ⟨y, ψ, k, hψ, hk⟩, hφ⟩ := h t ht
    refine ⟨_, _, ?_, exists_isCartesianLiftOf_elements s L.obj x t φ hφ⟩
    have hw : yoneda.map k ≫ y.hom = yoneda.map φ ≫ x.hom := by
      rw [hk, yoneda.map_comp, Category.assoc]
      exact congrArg (yoneda.map k ≫ ·) (CostructuredArrow.w ψ).symm
    have : (CostructuredArrow.homMk φ rfl : CostructuredArrow.mk (yoneda.map φ ≫ x.hom) ⟶ x) =
        (CostructuredArrow.homMk k hw : CostructuredArrow.mk (yoneda.map φ ≫ x.hom) ⟶ y) ≫ ψ :=
      CostructuredArrow.hom_ext _ _ hk
    rw [this]
    exact S.downward_closed hψ _
  · rintro ⟨R, hR, h⟩
    refine ⟨R, hR, fun V t ht => ?_⟩
    obtain ⟨x', φ, hφ, hc⟩ := h t ht
    obtain ⟨h₁, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 hc
    exact ⟨x'.left, φ.left, ⟨x', φ, 𝟙 _, hφ, (Category.id_comp _).symm⟩,
      (isCartesianLiftOf_iff _ _ _).2 ⟨isStronglyCartesian_of_elements s L.obj φ h₁, e, he⟩⟩

end Elements

end HodgeAtoms
