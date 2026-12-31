module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

/-! # The restriction isomorphism of derived duals is natural -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

/-- Two isomorphisms between functors on the target of an essentially surjective functor `Q` are equal
if they agree on the image of `Q`. -/
private theorem natIso_eq_of_essSurj {A D B : Type*} [Category* A] [Category* D] [Category* B]
    (Q : A ⥤ D) [Q.EssSurj] {F G : D ⥤ B} (E E' : F ≅ G)
    (h : ∀ a, E.hom.app (Q.obj a) = E'.hom.app (Q.obj a)) : E = E' := by
  ext X
  have h₁ := E.hom.naturality (Q.objObjPreimageIso X).hom
  have h₂ := E'.hom.naturality (Q.objObjPreimageIso X).hom
  rw [h] at h₁
  exact (cancel_epi (F.map (Q.objObjPreimageIso X).hom)).mp (h₁.trans h₂.symm)

/-- Two isomorphisms between functors on the target of an essentially surjective functor `Q` are equal
if on the image of `Q` they agree after composition with the same monomorphisms. -/
private theorem natIso_eq_of_comp {A D B : Type*} [Category* A] [Category* D] [Category* B]
    (Q : A ⥤ D) [Q.EssSurj] {F G : D ⥤ B} {H : A ⥤ B} (t : Q ⋙ G ≅ H) (E E' : F ≅ G)
    {r : ∀ a, F.obj (Q.obj a) ⟶ H.obj a} (h : ∀ a, E.hom.app (Q.obj a) ≫ t.hom.app a = r a)
    (h' : ∀ a, E'.hom.app (Q.obj a) ≫ t.hom.app a = r a) : E = E' :=
  natIso_eq_of_essSurj Q E E' fun a =>
    (cancel_mono (t.hom.app a)).mp ((h a).trans (h' a).symm)

/-- Naturality of a composite of three natural isomorphisms, one of them in the source of a
contravariant functor. -/
private theorem base_change_glue {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] (G : Aᵒᵖ ⥤ B) {r s : B ⥤ C} {r' s' : A ⥤ D} (G' : Dᵒᵖ ⥤ C) (a : r ≅ s) (b : r' ≅ s')
    (c : G ⋙ r ≅ r'.op ⋙ G') {X Y : A} (f : Y ⟶ X)
    {x : s.obj (G.obj (op X)) ⟶ G'.obj (op (s'.obj X))}
    {y : s.obj (G.obj (op Y)) ⟶ G'.obj (op (s'.obj Y))}
    (hx : x = a.inv.app _ ≫ c.hom.app (op X) ≫ G'.map (b.inv.app X).op)
    (hy : y = a.inv.app _ ≫ c.hom.app (op Y) ≫ G'.map (b.inv.app Y).op) :
    x ≫ G'.map (s'.map f).op = s.map (G.map f.op) ≫ y := by
  have h₁ : c.hom.app (op X) ≫ G'.map (r'.map f).op = r.map (G.map f.op) ≫ c.hom.app (op Y) :=
    (c.hom.naturality f.op).symm
  have h₂ : G'.map (b.inv.app X).op ≫ G'.map (s'.map f).op =
      G'.map (r'.map f).op ≫ G'.map (b.inv.app Y).op := by
    rw [← G'.map_comp, ← G'.map_comp, ← op_comp, ← op_comp, b.inv.naturality]
  rw [hx, hy, a.inv.naturality_assoc, ← reassoc_of% h₁, ← h₂, Category.assoc, Category.assoc]

/-- Two squares of isomorphisms with the same sides. -/
private theorem square_of_inv {A : Type*} [Category* A] {X X' Y Y' : A} (x : X ≅ Y) (y : X' ≅ Y')
    {p : X ⟶ X'} {q : Y ⟶ Y'} (h : x.inv ≫ p = q ≫ y.inv) : p ≫ y.hom = x.hom ≫ q := by
  rw [← x.hom_inv_id_assoc p, h, Category.assoc, Category.assoc, y.inv_hom_id, Category.comp_id]

/-- The canonical restriction isomorphisms of derived duals along the square of a chart are natural in
the dualized object. -/
theorem isDerivedDualBaseChangeIso_naturality
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    {L L' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (φ : L' ⟶ L) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    ∀ (r : Dslice.obj (op (restrictEt.obj L)) ≅ restrictFl.obj (Dglobal.obj (op L)))
      (_ : isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L r)
      (r' : Dslice.obj (op (restrictEt.obj L')) ≅ restrictFl.obj (Dglobal.obj (op L')))
      (_ : isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L' r'),
      Dslice.map (restrictEt.map φ).op ≫ r'.hom = r.hom ≫ restrictFl.map (Dglobal.map φ.op) := by
  intro Dglobal Dslice restrictEt restrictFl r hr r' hr'
  delta isDerivedDualBaseChangeIso at hr hr'
  obtain ⟨eFl, hStruct, eEt₁, eFl₁, hEt₁, hFl₁, hr⟩ := hr
  obtain ⟨eFl', hStruct', eEt₂, eFl₂, hEt₂, hFl₂, hr'⟩ := hr'
  have hEt : eEt₁ = eEt₂ := natIso_eq_of_comp DerivedCategory.Q
    ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategoryFactors
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))) _ _ hEt₁ hEt₂
  have hFl : eFl₁ = eFl₂ := natIso_eq_of_comp DerivedCategory.Q
    ((SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategoryFactors
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))) _ _ hFl₁ hFl₂
  subst hEt hFl
  have hb := ((derivedDual_sliceComparison U V R T v rEt rFl vSlice square
      ⟨restrictionEt⟩ ⟨restrictionFl⟩ eFl' hStruct').choose_spec L').trans
    ((derivedDual_sliceComparison U V R T v rEt rFl vSlice square
      ⟨restrictionEt⟩ ⟨restrictionFl⟩ eFl hStruct).choose_spec L').symm
  exact square_of_inv r r' (base_change_glue Dglobal Dslice eFl₁ eEt₁ _ φ hr
    (hr'.trans (congrArg (fun t => _ ≫ t ≫ _) hb)))

end HodgeAtoms.Stack
