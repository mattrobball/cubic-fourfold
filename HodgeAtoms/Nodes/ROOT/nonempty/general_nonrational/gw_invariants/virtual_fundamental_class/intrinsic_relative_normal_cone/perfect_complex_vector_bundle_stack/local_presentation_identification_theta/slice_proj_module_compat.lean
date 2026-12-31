module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import TauCeti.CategoryTheory.Adjunction.Mates

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

section SliceModulePullbackTriangle

attribute [local irreducible] SheafOfModules.pullback

/-- Heterogeneous congruence of components of a natural transformation across equal
objects. -/
private theorem heq_natTrans_app
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (η : F ⟶ G) {A B : 𝒞} (h : A = B) :
    HEq (η.app A) (η.app B) := by
  cases h
  rfl

/-- Cast a heterogeneous equality of morphisms to a plain equality in a fixed hom-type. -/
private theorem eq_cast_of_heq
    {𝒞 : Type*} [Category 𝒞] {A A' B B' : 𝒞}
    (hA : A = A') (hB : B = B') {f : A ⟶ B} {f' : A' ⟶ B'}
    (hf : HEq f f') : eqToHom hA.symm ≫ f ≫ eqToHom hB = f' := by
  subst hA; subst hB
  simpa using eq_of_heq hf

/-- Cast only the target of a heterogeneous equality of morphisms. -/
private theorem eq_cast_of_heq_left
    {𝒞 : Type*} [Category 𝒞] {A B B' : 𝒞}
    (hB : B = B') {f : A ⟶ B} {f' : A ⟶ B'} (hf : HEq f f') :
    f ≫ eqToHom hB = f' := by
  subst hB
  simpa using eq_of_heq hf

/-- Recover a heterogeneous equality of morphisms from a plain equality in a fixed hom-type. -/
private theorem heq_of_eq_cast
    {𝒞 : Type*} [Category 𝒞] {A A' B B' : 𝒞}
    (hA : A = A') (hB : B = B') {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : eqToHom hA.symm ≫ f ≫ eqToHom hB = f') : HEq f f' := by
  subst hA; subst hB
  simpa using h

/-- Naturality of an adjunction hom-equivalence on a painted composite. -/
private theorem adj_homEquiv_map_comp
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R)
    {X' X : 𝒞} {Y Z : 𝒟} (p : X' ⟶ X) (a : L.obj X ⟶ Y) (f : Y ⟶ Z) :
    adj.homEquiv X' Z (L.map p ≫ a ≫ f) =
      p ≫ adj.homEquiv X Y a ≫ R.map f := by
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]

/-- Evaluation of the composite adjunction on a morphism. -/
private theorem adjunction_comp_homEquiv_apply
    {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    {L₁ : 𝒞 ⥤ 𝒟} {R₁ : 𝒟 ⥤ 𝒞} {L₂ : 𝒟 ⥤ ℰ} {R₂ : ℰ ⥤ 𝒟}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (X : 𝒞) (Y : ℰ) (k : (L₁ ⋙ L₂).obj X ⟶ Y) :
    (adj₁.comp adj₂).homEquiv X Y k =
      adj₁.homEquiv X (R₂.obj Y) (adj₂.homEquiv (L₁.obj X) Y k) := by
  rw [Adjunction.comp_homEquiv]
  rfl

/-- Re-association of an equality with a symmetrized factor. -/
private theorem eq_trans_symm_trans {α : Sort*} {A B C : α}
    (h : A = C) (k : B = C) : (h.trans k.symm).trans k = h :=
  Subsingleton.elim _ _

/-- Casting the input of a natural transformation across an equality of objects. -/
private theorem unit_cast
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R)
    {A B : 𝒞} (h : A = B) :
    eqToHom h.symm ≫ adj.unit.app A ≫
        eqToHom (congrArg (fun Z => R.obj (L.obj Z)) h) = adj.unit.app B := by
  subst h
  simp

/-- Transporting a casted equality through a naturality cast. -/
private theorem cast_transport_nat
    {𝒞 : Type*} [Category 𝒞] {A A' B C C' : 𝒞}
    (hA : A = A') (hB : B = C') (hY : B = C) (hC : C = C')
    {f : A ⟶ B} {g : A ⟶ C} {g' : A' ⟶ C'}
    (hf : f ≫ eqToHom hY = g)
    (hu : eqToHom hA.symm ≫ g ≫ eqToHom hC = g')
    (hcomp : hY.trans hC = hB) :
    eqToHom hA.symm ≫ f ≫ eqToHom hB = g' := by
  have hb : eqToHom hB = eqToHom hY ≫ eqToHom hC := by
    rw [← hcomp, eqToHom_trans]
  rw [hb]
  rw [show eqToHom hA.symm ≫ f ≫ (eqToHom hY ≫ eqToHom hC) =
      eqToHom hA.symm ≫ (f ≫ eqToHom hY) ≫ eqToHom hC by
    simp only [Category.assoc]]
  rw [hf]
  exact hu

/-- Mapping a cast equality through a functor gives a heterogeneous equality. -/
private theorem heq_map_of_eq_cast
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {A A' B B' : 𝒞} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {g : A' ⟶ B'}
    (h : eqToHom hA.symm ≫ f ≫ eqToHom hB = g) :
    HEq (F.map f) (F.map g) := by
  subst hA
  subst hB
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at h
  rw [h]

/-- Transitivity of heterogeneous equality. -/
private theorem heq_trans_gen.{u}
    {α β γ : Sort u} {f : α} {g : β} {h : γ}
    (h₁ : HEq f g) (h₂ : HEq g h) : HEq f h := by
  cases h₁
  exact h₂

/-- Heterogeneous composition congruence across equal intermediate and target objects. -/
private theorem heq_comp_of_heq
    {𝒞 : Type*} [Category 𝒞] {A B C B' C' : 𝒞}
    {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C'}
    (hB : B = B') (hC : C = C') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hB; subst hC
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Heterogeneous functor-map congruence across equal source and target objects. -/
private theorem heq_map_of_heq
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {A B A' B' : 𝒞} {f : A ⟶ B} {f' : A' ⟶ B'}
    (hA : A = A') (hB : B = B') (hf : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst hA; subst hB
  rw [eq_of_heq hf]

/-- General adjunction mate identity for `conjugateEquiv.symm`. -/
private theorem conjugateEquiv_symm_homEquiv_apply
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L₁ L₂ : 𝒞 ⥤ 𝒟} {R₁ R₂ : 𝒟 ⥤ 𝒞}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (τ : R₁ ⟶ R₂)
    (M : 𝒞) (N : 𝒟) (g : L₁.obj M ⟶ N) :
    adj₂.homEquiv M N (((conjugateEquiv adj₁ adj₂).symm τ).app M ≫ g) =
      adj₁.homEquiv M N g ≫ τ.app N := by
  have h := Adjunction.homEquiv_conjugateEquiv adj₁ adj₂ ((conjugateEquiv adj₁ adj₂).symm τ) g
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- General adjunction mate identity for `modulePullbackTwoIso`. -/
private theorem modulePullbackTwoIso_homEquiv
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : Sheaf.RingedToposMorphism R S} (e : Sheaf.RingedToposMorphism.Iso f f')
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf S))
    (g : (Sheaf.modulePullback R S f').obj M ⟶ N) :
    (Sheaf.modulePullbackDirectImageAdjunction R S f).homEquiv M N
        ((Sheaf.modulePullbackTwoIso.{w} e).hom.app M ≫ g) =
      (Sheaf.modulePullbackDirectImageAdjunction R S f').homEquiv M N g ≫
        (Sheaf.moduleDirectImageTwoIso e).hom.app N := by
  rw [Sheaf.modulePullbackTwoIso_def]
  exact conjugateEquiv_symm_homEquiv_apply _ _ (Sheaf.moduleDirectImageTwoIso e).hom M N g

/-- General adjunction mate identity for `modulePullbackCompIso`. -/
private theorem modulePullbackCompIso_homEquiv
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [L.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify L AddCommGrpCat.{w}] [L.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf L CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf T))
    (k : (Sheaf.modulePullback S T g).obj ((Sheaf.modulePullback R S f).obj M) ⟶ N) :
    (Sheaf.modulePullbackDirectImageAdjunction R T (Sheaf.RingedToposMorphism.comp f g)).homEquiv
        M N ((Sheaf.modulePullbackCompIso.{w} f g).hom.app M ≫ k) =
      ((Sheaf.modulePullbackDirectImageAdjunction R S f).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T g)).homEquiv M N k ≫
        (Sheaf.moduleDirectImageCompIso f g).hom.app N := by
  rw [Sheaf.modulePullbackCompIso_def]
  let adj₁ := Sheaf.modulePullbackDirectImageAdjunction R S f
  let adj₂ := Sheaf.modulePullbackDirectImageAdjunction S T g
  let adj₁₂ := Sheaf.modulePullbackDirectImageAdjunction R T (Sheaf.RingedToposMorphism.comp f g)
  have hconj : (Adjunction.leftAdjointCompIso adj₁ adj₂ adj₁₂
        (Sheaf.moduleDirectImageCompIso f g)).inv =
      (conjugateEquiv (adj₁.comp adj₂) adj₁₂).symm (Sheaf.moduleDirectImageCompIso f g).hom := by
    rw [← Adjunction.conjugateEquiv_leftAdjointCompIso_inv adj₁ adj₂ adj₁₂
      (Sheaf.moduleDirectImageCompIso f g)]
    exact (Equiv.symm_apply_apply _ _).symm
  change adj₁₂.homEquiv M N ((Adjunction.leftAdjointCompIso adj₁ adj₂ adj₁₂
      (Sheaf.moduleDirectImageCompIso f g)).inv.app M ≫ k) = _
  rw [hconj]
  exact conjugateEquiv_symm_homEquiv_apply (adj₁.comp adj₂) adj₁₂
    (Sheaf.moduleDirectImageCompIso f g).hom M N k

/-- Conjugating a morphism by `(eqToIso h₁).hom.app X` and `(eqToIso h₂).inv.app Y`
preserves heterogeneous equality. -/
private theorem eqToIso_conj_heq
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F₁ G₁ F₂ G₂ : 𝒞 ⥤ 𝒟} (h₁ : F₁ = G₁) (h₂ : F₂ = G₂) {X Y : 𝒞}
    (k : G₁.obj X ⟶ G₂.obj Y) :
    HEq ((eqToIso h₁).hom.app X ≫ k ≫ (eqToIso h₂).inv.app Y) k := by
  subst h₁; subst h₂
  simp

/-- Underlying sheaf formula for `Sheaf.moduleDirectImageTwoIso`. -/
private theorem moduleDirectImageTwoIso_underlying
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : Sheaf.RingedToposMorphism R S} (e : Sheaf.RingedToposMorphism.Iso f f')
    (N : SheafOfModules.{w} (ringCatSheaf S)) :
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let US := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    HEq (UR.map ((Sheaf.moduleDirectImageTwoIso e).hom.app N))
      (e.toGeometricIso.beta.inv.app (US.obj N)) := by
  intro UR US
  have h : UR.map ((Sheaf.moduleDirectImageTwoIso e).hom.app N) =
      (eqToIso (Sheaf.moduleDirectImage_comp_underlying f')).hom.app N ≫
        e.toGeometricIso.beta.inv.app (US.obj N) ≫
        (eqToIso (Sheaf.moduleDirectImage_comp_underlying f)).inv.app N := by
    ext V x
    rfl
  rw [h]
  exact eqToIso_conj_heq (Sheaf.moduleDirectImage_comp_underlying f')
    (Sheaf.moduleDirectImage_comp_underlying f) (e.toGeometricIso.beta.inv.app (US.obj N))

/-- Underlying sheaf formula for `Sheaf.moduleDirectImageCompIso`. -/
private theorem moduleDirectImageCompIso_underlying
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf L CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    (N : SheafOfModules.{w} (ringCatSheaf T)) :
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    UR.map ((Sheaf.moduleDirectImageCompIso f g).hom.app N) = 𝟙 _ := by
  intro UR
  ext V x
  rfl

/-- Underlying sheaf map of `Sheaf.moduleDirectImage.map`. -/
private theorem moduleDirectImage_map_underlying
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S)
    {X Y : SheafOfModules.{w} (ringCatSheaf S)} (k : X ⟶ Y) :
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let US := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    HEq (UR.map ((Sheaf.moduleDirectImage f).map k)) (f.geometric.R.map (US.map k)) := by
  intro UR US
  have h := Sheaf.moduleDirectImage_comp_underlying f
  have h' : UR.map ((Sheaf.moduleDirectImage f).map k) =
      (eqToIso h).hom.app X ≫ f.geometric.R.map (US.map k) ≫ (eqToIso h).inv.app Y := by
    ext V x
    rfl
  rw [h']
  exact eqToIso_conj_heq h h (f.geometric.R.map (US.map k))

/-- LHS mate computation for `sliceProjStdTwoIso_modulePullback_triangle`. -/
private theorem sliceProjStdTwoIso_modulePullback_lhs
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rComp := Sheaf.RingedToposMorphism.comp (sliceProjectionStd R U) (sliceMapRingedMorphism R a)
    let rU' := sliceProjectionStd R U'
    let t := sliceProjStdTwoIso R a
    let adjC := Sheaf.modulePullbackDirectImageAdjunction R (R.over U') rComp
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let N : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').obj M
    HEq (UR.map (adjC.homEquiv M N
          ((Sheaf.modulePullbackTwoIso.{w} t).hom.app M ≫
            (sliceProjectionStd_modulePullbackIso R U').hom.app M)))
      (rU'.geometric.adj.unit.app (UR.obj M) ≫
        t.toGeometricIso.beta.inv.app (rU'.geometric.L.obj (UR.obj M))) := by
  intro rComp rU' t adjC UR N
  let WU' := SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
    sheafCompose (J.over U') (forget AddCommGrpCat.{w})
  rw [modulePullbackTwoIso_homEquiv t M N ((sliceProjectionStd_modulePullbackIso R U').hom.app M),
    UR.map_comp]
  have hmU' := sliceProjectionStd_modulePullbackIso_mate R U' M
  have hObj' : WU'.obj N = rU'.geometric.L.obj (UR.obj M) := by
    rw [sliceProjectionStd_geometric_L]
    apply ObjectProperty.FullSubcategory.ext; rfl
  have h2 : HEq (UR.map ((Sheaf.moduleDirectImageTwoIso t).hom.app N))
      (t.toGeometricIso.beta.inv.app (rU'.geometric.L.obj (UR.obj M))) := by
    refine (moduleDirectImageTwoIso_underlying t N).trans ?_
    rw [hObj']
  have hmid : UR.obj ((Sheaf.moduleDirectImage rU').obj N) =
      rU'.geometric.R.obj (rU'.geometric.L.obj (UR.obj M)) :=
    (congrArg (fun F => F.obj N) (Sheaf.moduleDirectImage_comp_underlying rU')).trans
      (congrArg rU'.geometric.R.obj hObj')
  have hfin : UR.obj ((Sheaf.moduleDirectImage rComp).obj N) =
      rComp.geometric.R.obj (rU'.geometric.L.obj (UR.obj M)) :=
    (congrArg (fun F => F.obj N) (Sheaf.moduleDirectImage_comp_underlying rComp)).trans
      (congrArg rComp.geometric.R.obj hObj')
  exact heq_comp_of_heq hmid hfin hmU' h2

/-- Third factor of the RHS mate computation for `sliceProjStdTwoIso_modulePullback_triangle`. -/
private theorem sliceProjStdTwoIso_rhs_f3
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let gA := sliceMapRingedMorphism R a
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    HEq (UR.map ((Sheaf.moduleDirectImage rU).map
        ((Sheaf.moduleDirectImage gA).map
          ((SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M))))
      (𝟙 (rU.geometric.R.obj (gA.geometric.R.obj
        (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)))))) := by
  intro rU gA UR
  let WU := SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
    sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let WU' := SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
    sheafCompose (J.over U') (forget AddCommGrpCat.{w})
  let M_U : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
    (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
  let M_U' : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
    (SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M_U
  let N : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
    (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').obj M
  have hM2 : WU'.obj M_U' =
      gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)) := by
    rw [sliceMapRingedMorphism_geometric_L, sliceProjectionStd_geometric_L]
    apply ObjectProperty.FullSubcategory.ext; rfl
  have hM3 : WU'.obj N =
      gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)) := by
    rw [sliceMapRingedMorphism_geometric_L, sliceProjectionStd_geometric_L]
    apply ObjectProperty.FullSubcategory.ext
    change (Over.forget U').op ⋙ (UR.obj M).obj =
      ((Over.map a).op ⋙ (Over.forget U).op) ⋙ (UR.obj M).obj
    rfl
  have hOfm : HEq (WU'.map ((SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M))
      (𝟙 (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)))) := by
    have h : WU'.map ((SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M) =
        eqToHom (hM2.trans hM3.symm) := by
      ext V x; rfl
    rw [h]
    have hgen : ∀ {A1 A2 B : Sheaf (J.over U') (Type w)} (h1 : A1 = B) (h2 : A2 = B),
        HEq (eqToHom (h1.trans h2.symm)) (𝟙 B) := by
      rintro _ _ _ rfl rfl; simp
    exact hgen hM2 hM3
  have h1 := moduleDirectImage_map_underlying rU ((Sheaf.moduleDirectImage gA).map
    ((SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M))
  have h2 := moduleDirectImage_map_underlying gA
    ((SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M)
  have hdom : WU.obj ((Sheaf.moduleDirectImage gA).obj M_U') =
      gA.geometric.R.obj (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M))) :=
    (congrArg (fun F => F.obj M_U') (Sheaf.moduleDirectImage_comp_underlying gA)).trans
      (congrArg gA.geometric.R.obj hM2)
  have hcod : WU.obj ((Sheaf.moduleDirectImage gA).obj N) =
      gA.geometric.R.obj (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M))) :=
    (congrArg (fun F => F.obj N) (Sheaf.moduleDirectImage_comp_underlying gA)).trans
      (congrArg gA.geometric.R.obj hM3)
  have hmid2 : HEq (WU.map ((Sheaf.moduleDirectImage gA).map
      ((SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M)))
      (gA.geometric.R.map (𝟙 (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M))))) :=
    h2.trans (heq_map_of_heq gA.geometric.R hM2 hM3 hOfm)
  have h3 := h1.trans (heq_map_of_heq rU.geometric.R hdom hcod hmid2)
  refine h3.trans ?_
  rw [gA.geometric.R.map_id, rU.geometric.R.map_id]

/-- Underlying sheaf equality for the projection comparison on the functor `overFunctor`. -/
private theorem sliceProjStdTwoIso_WU_obj_eq
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let WU := SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    let M_U : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
    WU.obj M_U = rU.geometric.L.obj (UR.obj M) := by
  intro rU UR WU M_U
  rw [sliceProjectionStd_geometric_L]
  apply ObjectProperty.FullSubcategory.ext
  rfl

/-- Target sheaf equality for the slice-map comparison. -/
private theorem sliceProjStdTwoIso_f2_hcod
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let gA := sliceMapRingedMorphism R a
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let WU := SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    let WU' := SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
      sheafCompose (J.over U') (forget AddCommGrpCat.{w})
    let M_U : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
    let M_U' : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M_U
    WU.obj ((Sheaf.moduleDirectImage gA).obj M_U') =
      gA.geometric.R.obj (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M))) := by
  intro rU gA UR WU WU' M_U M_U'
  have hM2 : WU'.obj M_U' = gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)) := by
    rw [sliceMapRingedMorphism_geometric_L, sliceProjectionStd_geometric_L]
    apply ObjectProperty.FullSubcategory.ext
    rfl
  exact (congrArg (fun F => F.obj M_U') (Sheaf.moduleDirectImage_comp_underlying gA)).trans
    (congrArg gA.geometric.R.obj hM2)

/-- Second factor of the RHS mate computation for `sliceProjStdTwoIso_modulePullback_triangle`. -/
private theorem sliceProjStdTwoIso_rhs_f2
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let gA := sliceMapRingedMorphism R a
    let bA := sliceMapRingedMorphism_modulePullbackIso R a
    let adjA := Sheaf.modulePullbackDirectImageAdjunction (R.over U) (R.over U') gA
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let M_U : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
    let M_U' : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M_U
    HEq (UR.map ((Sheaf.moduleDirectImage rU).map
        (adjA.homEquiv M_U M_U' (bA.hom.app M_U))))
      (rU.geometric.R.map (gA.geometric.adj.unit.app (rU.geometric.L.obj (UR.obj M)))) := by
  intro rU gA bA adjA UR M_U M_U'
  let WU := SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
    sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  have hmA := sliceMapRingedMorphism_modulePullbackIso_mate R a M_U
  dsimp only at hmA
  have hM1 := sliceProjStdTwoIso_WU_obj_eq R a M
  have hcod := sliceProjStdTwoIso_f2_hcod R a M
  have h1 := moduleDirectImage_map_underlying rU (adjA.homEquiv M_U M_U' (bA.hom.app M_U))
  have hmA' : HEq (WU.map (adjA.homEquiv M_U M_U' (bA.hom.app M_U)))
      (gA.geometric.adj.unit.app (rU.geometric.L.obj (UR.obj M))) := by
    rw [← hM1]
    dsimp only [rU, gA, bA, adjA, UR, M_U, M_U', WU] at hmA ⊢
    exact hmA
  have hRmap := heq_map_of_heq rU.geometric.R hM1 hcod hmA'
  exact h1.trans hRmap

/-- Object equalities identifying the underlying sheaves of the slice transition. -/
private theorem sliceProjStdTwoIso_map_eq
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let gA := sliceMapRingedMorphism R a
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let WU' := SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
      sheafCompose (J.over U') (forget AddCommGrpCat.{w})
    let M_U : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
    let M_U' : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M_U
    let N : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').obj M
    WU'.obj M_U' = gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)) ∧
      WU'.obj N = gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)) := by
  intro rU gA UR WU' M_U M_U' N
  constructor
  · rw [sliceMapRingedMorphism_geometric_L, sliceProjectionStd_geometric_L]
    apply ObjectProperty.FullSubcategory.ext; rfl
  · rw [sliceMapRingedMorphism_geometric_L, sliceProjectionStd_geometric_L]
    apply ObjectProperty.FullSubcategory.ext
    change (Over.forget U').op ⋙ (UR.obj M).obj =
      ((Over.map a).op ⋙ (Over.forget U).op) ⋙ (UR.obj M).obj
    rfl

/-- Generic adjunction/index calculation underlying the RHS mate reduction. -/
private theorem map_adjC_homEquiv_eq
    {𝒞 𝒟 ℰ 𝒯 : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ] [Category 𝒯]
    {L₁ : 𝒞 ⥤ 𝒟} {R₁ : 𝒟 ⥤ 𝒞} (adj₁ : L₁ ⊣ R₁)
    {L₂ : 𝒟 ⥤ ℰ} {R₂ : ℰ ⥤ 𝒟} (adj₂ : L₂ ⊣ R₂)
    {Lc : 𝒞 ⥤ ℰ} {Rc : ℰ ⥤ 𝒞} (adjc : Lc ⊣ Rc)
    (cIso : Lc ≅ L₁ ⋙ L₂)
    (dIso : R₂ ⋙ R₁ ≅ Rc)
    (hcomp : ∀ (M : 𝒞) (N : ℰ) (k : (L₁ ⋙ L₂).obj M ⟶ N),
      adjc.homEquiv M N (cIso.hom.app M ≫ k) =
        (adj₁.comp adj₂).homEquiv M N k ≫ dIso.hom.app N)
    (U : 𝒞 ⥤ 𝒯)
    {M : 𝒞} {X : 𝒟} {Y Z : ℰ}
    (p : L₁.obj M ⟶ X) (a : L₂.obj X ⟶ Y) (f : Y ⟶ Z)
    (hobj : U.obj (R₁.obj (R₂.obj Z)) = U.obj (Rc.obj Z))
    (hd : U.map (dIso.hom.app Z) = eqToHom hobj) :
    U.map (adjc.homEquiv M Z (cIso.hom.app M ≫
        (L₂.map p ≫ a ≫ f))) =
      ((U.map (adj₁.homEquiv M X p) ≫
        U.map (R₁.map (adj₂.homEquiv X Y a))) ≫
        U.map (R₁.map (R₂.map f))) ≫ eqToHom hobj := by
  let k := L₂.map p ≫ a ≫ f
  have hcore :
      U.map ((adj₁.comp adj₂).homEquiv M Z k) =
        (U.map (adj₁.homEquiv M X p) ≫
          U.map (R₁.map (adj₂.homEquiv X Y a))) ≫
          U.map (R₁.map (R₂.map f)) := by
    have hcompApply :
        U.map ((adj₁.comp adj₂).homEquiv M Z k) =
          U.map (adj₁.homEquiv M (R₂.obj Z)
            (adj₂.homEquiv (L₁.obj M) Z k)) :=
      congrArg (fun t => U.map t)
        (adjunction_comp_homEquiv_apply adj₁ adj₂ M Z k)
    have hK :
        adj₂.homEquiv (L₁.obj M) Z k =
          p ≫ adj₂.homEquiv X Y a ≫ R₂.map f :=
      adj_homEquiv_map_comp adj₂ p a f
    have hnat :
        adj₁.homEquiv M (R₂.obj Z)
            (adj₂.homEquiv (L₁.obj M) Z k) =
          adj₁.homEquiv M X p ≫
            R₁.map (adj₂.homEquiv X Y a ≫ R₂.map f) := by
      calc
        adj₁.homEquiv M (R₂.obj Z) (adj₂.homEquiv (L₁.obj M) Z k)
            = adj₁.homEquiv M (R₂.obj Z)
                (p ≫ adj₂.homEquiv X Y a ≫ R₂.map f) :=
              congrArg (fun t => adj₁.homEquiv M (R₂.obj Z) t) hK
        _ = adj₁.homEquiv M X p ≫
              R₁.map (adj₂.homEquiv X Y a ≫ R₂.map f) :=
              Adjunction.homEquiv_naturality_right (adj := adj₁)
                (X := M) (Y := X) (Y' := R₂.obj Z)
                (f := p) (g := adj₂.homEquiv X Y a ≫ R₂.map f)
    have hsplit :
        U.map (R₁.map (adj₂.homEquiv X Y a ≫ R₂.map f)) =
          U.map (R₁.map (adj₂.homEquiv X Y a)) ≫
            U.map (R₁.map (R₂.map f)) := by
      calc
        U.map (R₁.map (adj₂.homEquiv X Y a ≫ R₂.map f))
            = U.map (R₁.map (adj₂.homEquiv X Y a) ≫ R₁.map (R₂.map f)) :=
              congrArg (fun t => U.map t) (R₁.map_comp _ _)
        _ = U.map (R₁.map (adj₂.homEquiv X Y a)) ≫
              U.map (R₁.map (R₂.map f)) := U.map_comp _ _
    calc
      U.map ((adj₁.comp adj₂).homEquiv M Z k)
          = U.map (adj₁.homEquiv M (R₂.obj Z)
              (adj₂.homEquiv (L₁.obj M) Z k)) := hcompApply
      _ = U.map (adj₁.homEquiv M X p ≫
            R₁.map (adj₂.homEquiv X Y a ≫ R₂.map f)) :=
            congrArg (fun t => U.map t) hnat
      _ = U.map (adj₁.homEquiv M X p) ≫
            U.map (R₁.map (adj₂.homEquiv X Y a ≫ R₂.map f)) :=
            U.map_comp _ _
      _ = U.map (adj₁.homEquiv M X p) ≫
            (U.map (R₁.map (adj₂.homEquiv X Y a)) ≫
              U.map (R₁.map (R₂.map f))) :=
            congrArg (fun t => U.map (adj₁.homEquiv M X p) ≫ t) hsplit
      _ = (U.map (adj₁.homEquiv M X p) ≫
            U.map (R₁.map (adj₂.homEquiv X Y a))) ≫
            U.map (R₁.map (R₂.map f)) :=
            (Category.assoc _ _ _).symm
  have h1 := hcomp M Z k
  calc
    U.map (adjc.homEquiv M Z (cIso.hom.app M ≫ (L₂.map p ≫ a ≫ f)))
        = U.map ((adj₁.comp adj₂).homEquiv M Z k ≫ dIso.hom.app Z) :=
          congrArg (fun t => U.map t) h1
    _ = U.map ((adj₁.comp adj₂).homEquiv M Z k) ≫
          U.map (dIso.hom.app Z) := U.map_comp _ _
    _ = U.map ((adj₁.comp adj₂).homEquiv M Z k) ≫ eqToHom hobj :=
          congrArg (fun t => U.map ((adj₁.comp adj₂).homEquiv M Z k) ≫ t) hd
    _ = ((U.map (adj₁.homEquiv M X p) ≫
          U.map (R₁.map (adj₂.homEquiv X Y a))) ≫
          U.map (R₁.map (R₂.map f))) ≫ eqToHom hobj :=
          congrArg (fun t => t ≫ eqToHom hobj) hcore

/-- Unit of a composite geometric adjunction on an object. -/
private theorem geometric_comp_adj_unit_app
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    (f : GeometricMorphism J K) (g : GeometricMorphism K H)
    (X : Sheaf J (Type w)) :
    (GeometricMorphism.comp f g).adj.unit.app X =
      f.adj.unit.app X ≫ f.R.map (g.adj.unit.app (f.L.obj X)) := by
  rfl

/-- Transitivity after removing a final identity. -/
private theorem heq_comp_id_eq
    {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} {f g : X ⟶ Y} (h : f = g) :
    HEq (f ≫ 𝟙 Y) g :=
  heq_of_eq ((Category.comp_id f).trans h)

/-- Reduction of the adjunction mate of the composite slice projection to the two
successive adjunction mates. -/
private theorem sliceProjStdTwoIso_rhs_UR_eq
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let gA := sliceMapRingedMorphism R a
    let bU := sliceProjectionStd_modulePullbackIso R U
    let bA := sliceMapRingedMorphism_modulePullbackIso R a
    let adjC := Sheaf.modulePullbackDirectImageAdjunction R (R.over U')
      (Sheaf.RingedToposMorphism.comp rU gA)
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let M_U : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
    let M_U' : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M_U
    let N : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').obj M
    UR.map (adjC.homEquiv M N
        ((Sheaf.modulePullbackCompIso.{w} rU gA).hom.app M ≫
          (Sheaf.modulePullback (R.over U) (R.over U') gA).map (bU.hom.app M) ≫
          bA.hom.app M_U ≫
          (SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M)) =
      (UR.map ((Sheaf.modulePullbackDirectImageAdjunction R (R.over U) rU).homEquiv
          M M_U (bU.hom.app M)) ≫
        UR.map ((Sheaf.moduleDirectImage rU).map
          ((Sheaf.modulePullbackDirectImageAdjunction (R.over U) (R.over U') gA).homEquiv
              M_U M_U' (bA.hom.app M_U)))) ≫
        UR.map ((Sheaf.moduleDirectImage rU).map
          ((Sheaf.moduleDirectImage gA).map
            ((SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M))) := by
  intro rU gA bU bA adjC UR M_U M_U' N
  have hmain := map_adjC_homEquiv_eq
    (𝒞 := SheafOfModules.{w} (ringCatSheaf R))
    (𝒟 := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    (ℰ := SheafOfModules.{w} (ringCatSheaf (R.over U')))
    (𝒯 := Sheaf J (Type w))
    (L₁ := Sheaf.modulePullback R (R.over U) rU)
    (R₁ := Sheaf.moduleDirectImage rU)
    (adj₁ := Sheaf.modulePullbackDirectImageAdjunction R (R.over U) rU)
    (L₂ := Sheaf.modulePullback (R.over U) (R.over U') gA)
    (R₂ := Sheaf.moduleDirectImage gA)
    (adj₂ := Sheaf.modulePullbackDirectImageAdjunction (R.over U) (R.over U') gA)
    (Lc := Sheaf.modulePullback R (R.over U') (Sheaf.RingedToposMorphism.comp rU gA))
    (Rc := Sheaf.moduleDirectImage (Sheaf.RingedToposMorphism.comp rU gA))
    (adjc := adjC)
    (cIso := Sheaf.modulePullbackCompIso.{w} rU gA)
    (dIso := Sheaf.moduleDirectImageCompIso rU gA)
    (hcomp := fun M' N' k => modulePullbackCompIso_homEquiv rU gA M' N' k)
    (U := UR)
    (M := M) (X := M_U) (Y := M_U') (Z := N)
    (p := bU.hom.app M)
    (a := bA.hom.app M_U)
    (f := (SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M)
    (hobj := rfl)
    (hd := by
      have h := moduleDirectImageCompIso_underlying rU gA N
      dsimp only [UR]
      simpa only [eqToHom_refl, Functor.comp_obj] using h)
  simpa only [eqToHom_refl, Functor.comp_obj, Category.comp_id] using hmain

/-- RHS mate computation for `sliceProjStdTwoIso_modulePullback_triangle`. -/
private theorem sliceProjStdTwoIso_modulePullback_rhs
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let rU := sliceProjectionStd R U
    let gA := sliceMapRingedMorphism R a
    let rComp := Sheaf.RingedToposMorphism.comp rU gA
    let bU := sliceProjectionStd_modulePullbackIso R U
    let bA := sliceMapRingedMorphism_modulePullbackIso R a
    let adjC := Sheaf.modulePullbackDirectImageAdjunction R (R.over U') rComp
    let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let N : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').obj M
    HEq (UR.map (adjC.homEquiv M N
        ((Sheaf.modulePullbackCompIso.{w} rU gA).hom.app M ≫
          (Sheaf.modulePullback (R.over U) (R.over U') gA).map (bU.hom.app M) ≫
          bA.hom.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M) ≫
          (SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M)))
      (rComp.geometric.adj.unit.app (UR.obj M)) := by
  intro rU gA rComp bU bA adjC UR N
  let M_U : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
    (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).obj M
  let M_U' : SheafOfModules.{w} (ringCatSheaf (R.over U')) :=
    (SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M_U
  let fm := (SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom.app M
  dsimp only [rU, gA, rComp, bU, bA, adjC, UR, N, M_U, M_U', fm]
  have hUR := sliceProjStdTwoIso_rhs_UR_eq R a M
  have hmU := sliceProjectionStd_modulePullbackIso_mate R U M
  have hF2 := sliceProjStdTwoIso_rhs_f2 R a M
  have hF3 := sliceProjStdTwoIso_rhs_f3 R a M
  have hM1 := sliceProjStdTwoIso_WU_obj_eq R a M
  have hM23 := sliceProjStdTwoIso_map_eq R a M
  have hM2 := hM23.1
  have hM3 := hM23.2
  have hO1 : UR.obj ((Sheaf.moduleDirectImage rU).obj M_U) =
      rU.geometric.R.obj (rU.geometric.L.obj (UR.obj M)) :=
    (congrArg (fun F => F.obj M_U) (Sheaf.moduleDirectImage_comp_underlying rU)).trans
      (congrArg rU.geometric.R.obj hM1)
  have hO2 : UR.obj ((Sheaf.moduleDirectImage rU).obj
        ((Sheaf.moduleDirectImage gA).obj M_U')) =
      rU.geometric.R.obj (gA.geometric.R.obj
        (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)))) :=
    (congrArg (fun F => F.obj ((Sheaf.moduleDirectImage gA).obj M_U'))
        (Sheaf.moduleDirectImage_comp_underlying rU)).trans
      (congrArg rU.geometric.R.obj
        ((congrArg (fun F => F.obj M_U') (Sheaf.moduleDirectImage_comp_underlying gA)).trans
          (congrArg gA.geometric.R.obj hM2)))
  have hO3 : UR.obj ((Sheaf.moduleDirectImage rU).obj ((Sheaf.moduleDirectImage gA).obj N)) =
      rU.geometric.R.obj (gA.geometric.R.obj
        (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)))) :=
    (congrArg (fun F => F.obj ((Sheaf.moduleDirectImage gA).obj N))
        (Sheaf.moduleDirectImage_comp_underlying rU)).trans
      (congrArg rU.geometric.R.obj
        ((congrArg (fun F => F.obj N) (Sheaf.moduleDirectImage_comp_underlying gA)).trans
          (congrArg gA.geometric.R.obj hM3)))
  have h12 := heq_comp_of_heq (𝒞 := Sheaf J (Type w))
    (A := UR.obj M)
    (B := UR.obj ((Sheaf.moduleDirectImage rU).obj M_U))
    (C := UR.obj ((Sheaf.moduleDirectImage rU).obj ((Sheaf.moduleDirectImage gA).obj M_U')))
    (B' := rU.geometric.R.obj (rU.geometric.L.obj (UR.obj M)))
    (C' := rU.geometric.R.obj (gA.geometric.R.obj
      (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)))))
    (hB := hO1) (hC := hO2) (hf := hmU) (hg := hF2)
  have h123 := heq_comp_of_heq (𝒞 := Sheaf J (Type w))
    (A := UR.obj M)
    (B := UR.obj ((Sheaf.moduleDirectImage rU).obj ((Sheaf.moduleDirectImage gA).obj M_U')))
    (C := UR.obj ((Sheaf.moduleDirectImage rU).obj ((Sheaf.moduleDirectImage gA).obj N)))
    (B' := rU.geometric.R.obj (gA.geometric.R.obj
      (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)))))
    (C' := rU.geometric.R.obj (gA.geometric.R.obj
      (gA.geometric.L.obj (rU.geometric.L.obj (UR.obj M)))))
    (hB := hO2) (hC := hO3) (hf := h12) (hg := hF3)
  have hcompUnit := geometric_comp_adj_unit_app rU.geometric gA.geometric (UR.obj M)
  dsimp only [rU, gA, rComp, bU, bA, adjC, UR, N, M_U, M_U', fm] at *
  exact (heq_of_eq hUR).trans (h123.trans (heq_comp_id_eq hcompUnit.symm))

/-- Geometric unit identity when `t.toGeometricIso.alpha = eqToIso hL`. -/
private theorem geometric_unit_eq_of_alpha_eqToIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {g₁ g₂ : GeometricMorphism J K} (e : GeometricMorphism.Iso g₁ g₂)
    (hL : g₁.L = g₂.L) (hα : e.alpha = eqToIso hL) (X : Sheaf J (Type w)) :
    HEq (g₂.adj.unit.app X ≫ e.beta.inv.app (g₂.L.obj X)) (g₁.adj.unit.app X) := by
  have hunit := congrArg (fun η => η.app X) e.unit_compat
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj] at hunit
  have hαapp : ∀ {F₁ F₂ : Sheaf J (Type w) ⥤ Sheaf K (Type w)} (h : F₁ = F₂),
      (eqToIso h).hom.app X = eqToHom (congrArg (fun F => F.obj X) h) := by
    rintro _ _ rfl; rfl
  rw [hα, hαapp hL] at hunit
  have hgen : ∀ (L₁ L₂ : Sheaf J (Type w) ⥤ Sheaf K (Type w)) (h : L₁ = L₂)
      (R₁ R₂ : Sheaf K (Type w) ⥤ Sheaf J (Type w))
      (u₁ : X ⟶ R₁.obj (L₁.obj X)) (u₂ : X ⟶ R₂.obj (L₂.obj X))
      (b : R₁ ≅ R₂),
      u₁ ≫ R₁.map (eqToHom (congrArg (fun F => F.obj X) h)) ≫ b.hom.app (L₂.obj X) = u₂ →
      HEq (u₂ ≫ b.inv.app (L₂.obj X)) u₁ := by
    rintro L₁ _ rfl R₁ R₂ u₁ u₂ b hu
    simp only [eqToHom_refl, R₁.map_id, Category.id_comp] at hu
    rw [← hu, Category.assoc, b.hom_inv_id_app, Category.comp_id]
  exact hgen g₁.L g₂.L hL g₁.R g₂.R (g₁.adj.unit.app X) (g₂.adj.unit.app X) e.beta hunit

/-- Two morphisms out of `(Sheaf.modulePullback R S φ).obj M` whose mates have the same
heterogeneous underlying sheaf map are equal, keeping `φ` opaque. -/
private theorem modulePullback_eq_of_mate_heq
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    {M : SheafOfModules.{w} (ringCatSheaf R)} {N : SheafOfModules.{w} (ringCatSheaf S)}
    {f₁ f₂ : (Sheaf.modulePullback R S φ).obj M ⟶ N}
    {α : Type w} {a : α}
    (h₁ : HEq ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map
        ((Sheaf.modulePullbackDirectImageAdjunction R S φ).homEquiv M N f₁)) a)
    (h₂ : HEq ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map
        ((Sheaf.modulePullbackDirectImageAdjunction R S φ).homEquiv M N f₂)) a) :
    f₁ = f₂ :=
  ((Sheaf.modulePullbackDirectImageAdjunction R S φ).homEquiv M N).injective
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map_injective
      (eq_of_heq (h₁.trans h₂.symm)))

/-- Module-pullback triangle coherence for the standard relocalization triangle:
`modulePullbackTwoIso (sliceProjStdTwoIso R a)` intertwines the canonical module
pullback identifications with `SheafOfModules.overFunctorMap`. -/
theorem sliceProjStdTwoIso_modulePullback_triangle
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}] :
    (Sheaf.modulePullbackTwoIso.{w} (sliceProjStdTwoIso R a)).hom ≫
        (sliceProjectionStd_modulePullbackIso R U').hom =
      (Sheaf.modulePullbackCompIso.{w} (sliceProjectionStd R U) (sliceMapRingedMorphism R a)).hom ≫
        Functor.whiskerRight (sliceProjectionStd_modulePullbackIso R U).hom
          (Sheaf.modulePullback (R.over U) (R.over U') (sliceMapRingedMorphism R a)) ≫
        Functor.whiskerLeft (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)
          (sliceMapRingedMorphism_modulePullbackIso R a).hom ≫
        (SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom := by
  ext1
  funext M
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  have hLHS := sliceProjStdTwoIso_modulePullback_lhs R a M
  have hRHS := sliceProjStdTwoIso_modulePullback_rhs R a M
  obtain ⟨hL, hα⟩ := sliceProjStdTwoIso_alpha R a
  have hgeom := geometric_unit_eq_of_alpha_eqToIso (sliceProjStdTwoIso R a).toGeometricIso
    hL hα (UR.obj M)
  exact modulePullback_eq_of_mate_heq
    (Sheaf.RingedToposMorphism.comp (sliceProjectionStd R U) (sliceMapRingedMorphism R a))
    (hLHS.trans hgeom) hRHS

/-- General module-pullback triangle coherence for `sliceProjTwoIso`. -/
theorem sliceProjTwoIso_modulePullback_triangle
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (rU : Sheaf.RingedToposMorphism R (R.over U))
    (rU' : Sheaf.RingedToposMorphism R (R.over U'))
    (eU : rU.geometric.L ≅ J.overPullback (Type w) U)
    (eU' : rU'.geometric.L ≅ J.overPullback (Type w) U')
    (hStructU : (underlyingInverseImageIdentification rU.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map rU.structureMap =
      eU.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hStructU' : (underlyingInverseImageIdentification rU'.geometric).hom.app R ≫
        (sheafCompose (J.over U') (forget CommRingCat.{w})).map rU'.structureMap =
      eU'.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    (Sheaf.modulePullbackTwoIso.{w} (sliceProjTwoIso R a rU rU' eU eU' hStructU hStructU')).hom ≫
        (sliceProj_modulePullbackIso R U' rU' eU' hStructU').hom =
      (Sheaf.modulePullbackCompIso.{w} rU (sliceMapRingedMorphism R a)).hom ≫
        Functor.whiskerRight (sliceProj_modulePullbackIso R U rU eU hStructU).hom
          (Sheaf.modulePullback (R.over U) (R.over U') (sliceMapRingedMorphism R a)) ≫
        Functor.whiskerLeft (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)
          (sliceMapRingedMorphism_modulePullbackIso R a).hom ≫
        (SheafOfModules.overFunctorMap.{w} (ringCatSheaf R) a).hom := by
  let isoU := sliceProjIsoStd R U rU eU hStructU
  let isoU' := sliceProjIsoStd R U' rU' eU' hStructU'
  let gA := sliceMapRingedMorphism R a
  let wIso := ringedToposIsoWhiskerRight isoU gA
  let stdIso := sliceProjStdTwoIso R a
  let symIso := ringedToposIsoSymm isoU'
  have htrans1 : Sheaf.modulePullbackTwoIso.{w} (wIso.trans (stdIso.trans symIso)) =
      Sheaf.modulePullbackTwoIso.{w} wIso ≪≫
        Sheaf.modulePullbackTwoIso.{w} stdIso ≪≫
        Sheaf.modulePullbackTwoIso.{w} symIso := by
    rw [Sheaf.modulePullback_coherence.{w}.2.1 wIso (stdIso.trans symIso),
      Sheaf.modulePullback_coherence.{w}.2.1 stdIso symIso]
  have hsym : (Sheaf.modulePullbackTwoIso.{w} symIso).hom ≫
      (Sheaf.modulePullbackTwoIso.{w} isoU').hom = 𝟙 _ := by
    have hcomp : symIso.trans isoU' = Sheaf.RingedToposMorphism.Iso.refl _ := by
      apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
      rw [Sheaf.RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha]
      ext1; ext1; funext X
      exact isoU'.toGeometricIso.alpha.inv_hom_id_app X
    have h := Sheaf.modulePullback_coherence.{w}.2.1 symIso isoU'
    rw [hcomp, Sheaf.modulePullback_coherence.{w}.1] at h
    exact (congrArg Iso.hom h).symm
  have hnat : (Sheaf.modulePullbackTwoIso.{w} wIso).hom ≫
      (Sheaf.modulePullbackCompIso.{w} (sliceProjectionStd R U) gA).hom =
      (Sheaf.modulePullbackCompIso.{w} rU gA).hom ≫
        Functor.whiskerRight (Sheaf.modulePullbackTwoIso.{w} isoU).hom
          (Sheaf.modulePullback (R.over U) (R.over U') gA) := by
    obtain ⟨c, hcα, hcsq⟩ := (Sheaf.modulePullback_coherence.{w}.2.2.2.2 rU (sliceProjectionStd R U)
      gA gA).1 isoU
    have hceq : c = wIso := by
      apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
      rw [ringedToposIsoWhiskerRight_alpha]
      exact hcα
    subst hceq
    exact congrArg Iso.hom hcsq
  rw [sliceProjTwoIso_def, sliceProj_modulePullbackIso_def, sliceProj_modulePullbackIso_def]
  simp only [Iso.trans_hom]
  rw [congrArg Iso.hom htrans1]
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc ((Sheaf.modulePullbackTwoIso.{w} symIso).hom), hsym, Category.id_comp]
  rw [sliceProjStdTwoIso_modulePullback_triangle R a]
  simp only [← Category.assoc]
  rw [hnat]
  simp only [Category.assoc, Functor.whiskerRight_comp]
  rfl

end SliceModulePullbackTriangle

end HodgeAtoms.Stack
