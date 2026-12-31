module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Unfolding of the flat pullback comparison for the expansion sheaf: the pullback of the
cokernel comparison is the cokernel of the map of expansion sheaf maps, followed by the
comparison of the two direct summands. -/
theorem expansionSheafPullbackIso_hom {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    (expansionSheafPullbackIso f I J).hom =
      let F := Scheme.Modules.pullback f
      letI : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction f⟩⟩
      letI : PreservesBinaryBiproducts F :=
        preservesBinaryBiproducts_of_preservesBinaryCoproducts F
      letI : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
      let φ : F.obj
            ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X) ⊞
              (ihom (C := X.Modules) J.sheaf).obj (Scheme.Modules.unit X)) ≅
          ((ihom (C := Y.Modules) (I.comap f).sheaf).obj (Scheme.Modules.unit Y) ⊞
            (ihom (C := Y.Modules) (J.comap f).sheaf).obj (Scheme.Modules.unit Y)) :=
        (F.mapBiprod _ _).trans
          (biprod.mapIso (idealDualPullbackIso f I) (idealDualPullbackIso f J))
      let w : F.map (expansionSheafMap X I J) ≫ φ.hom =
          (Scheme.Modules.pullbackObjUnitIso f).hom ≫
            expansionSheafMap Y (I.comap f) (J.comap f) := by
        have hφ : φ.hom = (F.mapBiprod _ _).hom ≫
              biprod.map (idealDualPullbackIso f I).hom (idealDualPullbackIso f J).hom := rfl
        have hlift : biprod.lift (F.map (idealDualSection I)) (F.map (idealDualSection J)) ≫
              biprod.map (idealDualPullbackIso f I).hom (idealDualPullbackIso f J).hom =
              biprod.lift ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (I.comap f))
                ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (J.comap f)) := by
          rw [biprod_lift_map, idealDualSection_pullback f I, idealDualSection_pullback f J]
        have hpre : (Scheme.Modules.pullbackObjUnitIso f).hom ≫
              biprod.lift (idealDualSection (I.comap f)) (idealDualSection (J.comap f)) =
              biprod.lift ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (I.comap f))
                ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (J.comap f)) := by
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.lift_fst]
          · simp only [Category.assoc, biprod.lift_snd]
        rw [hφ, expansionSheafMap_def X I J,
          expansionSheafMap_def Y (I.comap f) (J.comap f),
          ← Category.assoc, biprod.map_lift_mapBiprod, hlift, ← hpre]
      eqToHom (congrArg F.obj (expansionSheaf_def X I J)) ≫
        (PreservesCokernel.iso F (expansionSheafMap X I J)).hom ≫
        (cokernel.mapIso (F.map (expansionSheafMap X I J))
          (expansionSheafMap Y (I.comap f) (J.comap f))
          (Scheme.Modules.pullbackObjUnitIso f) φ w).hom ≫
        eqToHom (expansionSheaf_def Y (I.comap f) (J.comap f)).symm := by
  unfold expansionSheafPullbackIso
  rfl

/-- A functor preserving binary biproducts sends the right inclusion of a binary biproduct to
the right inclusion of the image biproduct, after the biproduct comparison, with a tail. -/
theorem map_inr_mapBiprod {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {X Y : C} [HasBinaryBiproduct X Y] [PreservesBinaryBiproduct X Y F] {W : D}
    (k : (F.obj X ⊞ F.obj Y) ⟶ W) :
    F.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ ((F.mapBiprod X Y).hom ≫ k) =
      (biprod.inr : F.obj Y ⟶ F.obj X ⊞ F.obj Y) ≫ k := by
  rw [← Category.assoc]
  have h : F.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ (F.mapBiprod X Y).hom =
      (biprod.inr : F.obj Y ⟶ F.obj X ⊞ F.obj Y) := by
    apply biprod.hom_ext
    · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← F.map_comp,
        biprod.inr_fst, F.map_zero, biprod.inr_fst]
    · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← F.map_comp,
        biprod.inr_snd, F.map_id, biprod.inr_snd]
  rw [h]

/-- The projection from a cokernel to the source of a commuting square followed by the induced
isomorphism of cokernels, with a tail. -/
theorem cokernel_pi_mapIso_hom {C : Type*} [Category C] [HasZeroMorphisms C]
    {X Y X' Y' : C} (f : X ⟶ Y) [HasCokernel f] (f' : X' ⟶ Y') [HasCokernel f']
    (p : X ≅ X') (q : Y ≅ Y') (w : f ≫ q.hom = p.hom ≫ f') {W : C}
    (k : cokernel f' ⟶ W) :
    cokernel.π f ≫ ((cokernel.mapIso f f' p q w).hom ≫ k) =
      q.hom ≫ (cokernel.π f' ≫ k) := by
  rw [← Category.assoc, cokernel.mapIso_hom]
  dsimp only [cokernel.map]
  rw [cokernel.π_desc, Category.assoc]

/-- Pulling an equality morphism along a functor and composing with the forward equality
morphism cancels, with a tail. -/
theorem map_eqToHom_symm_comp_eqToHom {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A A' : C} (h : A = A') {W : D} (k : F.obj A' ⟶ W) :
    F.map (eqToHom h.symm) ≫ (eqToHom (congrArg F.obj h) ≫ k) = k := by
  rw [← Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- A functor preserving cokernels sends the cokernel projection to the cokernel projection
of the mapped map, after the cokernel comparison, with a tail. -/
theorem map_cokernel_pi_iso_comp {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms]
    {A B : C} (f : B ⟶ A) [HasCokernel f] [HasCokernel (G.map f)]
    [PreservesColimit (parallelPair f 0) G] {W : D} (k : cokernel (G.map f) ⟶ W) :
    G.map (cokernel.π f) ≫ ((PreservesCokernel.iso G f).hom ≫ k) =
      cokernel.π (G.map f) ≫ k := by
  rw [← Category.assoc, PreservesCokernel.π_iso_hom]

/-- The right inclusion of a binary biproduct respects a biproduct map, with a tail. -/
theorem biprod_inr_map_comp {C : Type*} [Category C] [HasZeroMorphisms C]
    {W X Y Z : C} [HasBinaryBiproduct W X] [HasBinaryBiproduct Y Z]
    (f : W ⟶ Y) (g : X ⟶ Z) {W' : C} (k : Y ⊞ Z ⟶ W') :
    (biprod.inr : X ⟶ W ⊞ X) ≫ (biprod.map f g ≫ k) =
      g ≫ ((biprod.inr : Z ⟶ Y ⊞ Z) ≫ k) := by
  rw [← Category.assoc, biprod.inr_map, Category.assoc]

end HodgeAtoms.Stack

