module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.tensor_quasi_iso

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false in
/-- For each small site and sheaf of commutative rings, the tensor product on flat-term
K-flat resolutions descends in both variables along the localization to a bifunctor on the
derived category. Its value on complexes is the localization of their direct-sum total
tensor, and its natural isomorphisms are independent of the chosen resolutions by
`FlatKResolution` resolution independence. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_tensor_bifunctor"]
def derivedTensorBifunctor :
    DerivedCategory (SheafOfModules (ringCatSheaf R)) ⥤
      DerivedCategory (SheafOfModules (ringCatSheaf R)) ⥤
        DerivedCategory (SheafOfModules (ringCatSheaf R)) := by
  let A := SheafOfModules (ringCatSheaf R)
  letI (K G : CochainComplex A ℤ) : HasTensor K G :=
    HomologicalComplex.instHasTensorOfHasTensorX K G
  let T := (curriedTensor A).map₂CochainComplex
  let S (K G : CochainComplex A ℤ) : tensorObj K G ≅ tensorObj G K := by
    let e : (((curriedTensor A).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj G ≅
        ((((curriedTensor A).flip).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj G :=
      Hom.isoOfComponents (fun p => Hom.isoOfComponents (fun q => β_ (K.X p) (G.X q))
        (by
          intro i j hij
          exact (BraidedCategory.braiding_naturality_right (K.X p) (G.d i j)).symm))
        (by
          intro i j hij
          ext q : 1
          exact (BraidedCategory.braiding_naturality_left (K.d i j) (G.X q)).symm)
    exact HomologicalComplex₂.total.mapIso e (ComplexShape.up ℤ) ≪≫
      mapBifunctorFlipIso G K (curriedTensor A) (ComplexShape.up ℤ)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let inner (K : CochainComplex A ℤ) : HomotopyCategory A (ComplexShape.up ℤ) ⥤
      DerivedCategory A :=
    CategoryTheory.Quotient.lift (homotopic A (ComplexShape.up ℤ))
      (T.obj K ⋙ DerivedCategory.Q) (by
        rintro X Y f g ⟨h⟩
        exact DerivedCategory.Q_map_eq_of_homotopy A
          (mapBifunctorMapHomotopy₂ (𝟙 K) h (curriedTensor A) (ComplexShape.up ℤ)))
  let outer : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) ⥤
      DerivedCategory A :=
    { obj := inner
      map := fun f =>
        { app := fun X => DerivedCategory.Q.map ((T.map f).app X.as)
          naturality := by
            intro X Y g
            obtain ⟨g, rfl⟩ := q.map_surjective g
            exact (Functor.whiskerRight (T.map f) DerivedCategory.Q).naturality g }
      map_id := by
        intro K
        ext X
        change DerivedCategory.Q.map ((T.map (𝟙 K)).app X.as) = 𝟙 _
        rw [T.map_id, NatTrans.id_app, DerivedCategory.Q.map_id]
      map_comp := by
        intro K L M f g
        ext X
        change DerivedCategory.Q.map ((T.map (f ≫ g)).app X.as) =
          DerivedCategory.Q.map ((T.map f).app X.as) ≫
            DerivedCategory.Q.map ((T.map g).app X.as)
        rw [T.map_comp, NatTrans.comp_app, DerivedCategory.Q.map_comp] }
  let TH : HomotopyCategory A (ComplexShape.up ℤ) ⥤
      HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory A :=
    CategoryTheory.Quotient.lift (homotopic A (ComplexShape.up ℤ)) outer (by
      rintro K L f g ⟨h⟩
      ext X
      exact DerivedCategory.Q_map_eq_of_homotopy A
        (mapBifunctorMapHomotopy₁ h (𝟙 X.as) (curriedTensor A) (ComplexShape.up ℤ)))
  let P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
    fun K => CochainComplex.IsKFlat K.as ∧ ∀ i, Flat R (K.as.X i)
  let W := (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι
  let L := P.ι ⋙ DerivedCategory.Qh
  let F := (((Functor.whiskeringLeft₂ (DerivedCategory A)).obj P.ι).obj P.ι).obj TH
  letI : L.IsLocalization W := (FlatKResolution.subcategory_localization R).2.2
  refine Localization.lift₂ (W₁ := W) (W₂ := W) F ?_ L L
  intro X Y f hf
  change HomotopyCategory.quasiIso A (ComplexShape.up ℤ) f.1.hom ∧
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ) f.2.hom at hf
  change IsIso ((TH.map f.1.hom).app X.2.obj ≫ (TH.obj Y.1.obj).map f.2.hom)
  rw [← HomotopyCategory.quotient_map_out f.1.hom,
    ← HomotopyCategory.quotient_map_out f.2.hom]
  change IsIso (DerivedCategory.Q.map ((T.map f.1.hom.out).app X.2.obj.as) ≫
    DerivedCategory.Q.map ((T.obj Y.1.obj.as).map f.2.hom.out))
  have h₁ : QuasiIso f.1.hom.out := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp
    rw [HomotopyCategory.quotient_map_out]
    exact hf.1
  have h₂ : QuasiIso f.2.hom.out := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp
    rw [HomotopyCategory.quotient_map_out]
    exact hf.2
  have hfirst := FlatKResolution.tensor_quasi_iso R f.1.hom.out
    X.1.property.1 Y.1.property.1 X.2.obj.as
  have hsecond := FlatKResolution.tensor_quasi_iso R f.2.hom.out
    X.2.property.1 Y.2.property.1 Y.1.obj.as
  have hS : tensorHom (𝟙 Y.1.obj.as) f.2.hom.out ≫ (S Y.1.obj.as Y.2.obj.as).hom =
      (S Y.1.obj.as X.2.obj.as).hom ≫ tensorHom f.2.hom.out (𝟙 Y.1.obj.as) := by
    ext n : 1
    apply mapBifunctor.hom_ext
    intro p q hpq
    simp [S, ιMapBifunctor, HomologicalComplex₂.ιTotal_map_assoc]
  have : IsIso (DerivedCategory.Q.map (tensorHom (𝟙 Y.1.obj.as) f.2.hom.out)) := by
    rw [← isIso_comp_right_iff _ (DerivedCategory.Q.map (S Y.1.obj.as Y.2.obj.as).hom),
      ← DerivedCategory.Q.map_comp, hS, DerivedCategory.Q.map_comp]
    infer_instance
  change IsIso (DerivedCategory.Q.map (tensorHom f.1.hom.out (𝟙 X.2.obj.as)) ≫
    DerivedCategory.Q.map (tensorHom (𝟙 Y.1.obj.as) f.2.hom.out))
  infer_instance

end
