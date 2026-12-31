module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoiRing
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.geometric_morphism_to_topos
import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangleGeneral
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkInverseImageModules

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace HodgeAtoms.Stack

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- Restriction to a dense subsite after geometric inverse image is inverse image
for a single morphism of topoi, also on commutative ring sheaves. -/
theorem denseRestriction_inverseImageRing
    {C D W : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory W]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (L : GrothendieckTopology W) (G : W ⥤ D)
    [G.IsDenseSubsite L K] :
    ∃ t : Stacks.MorphismOfTopoi (Sheaf L (Type u)) (Sheaf J (Type u)),
      t.inverseImage = f.L ⋙ G.sheafPushforwardContinuous (Type u) L K ∧
      Nonempty (Sheaf.ringedInverseImage f ⋙ G.sheafPushforwardContinuous CommRingCat.{u} L K ≅
        t.inverseImageRing) := by
  let H := G.sheafPushforwardContinuous (Type u) L K
  let r : Stacks.MorphismOfTopoi (Sheaf L (Type u)) (Sheaf K (Type u)) :=
    { inverseImage := H
      pushforward := H.asEquivalence.inverse
      adj := H.asEquivalence.toAdjunction
      preservesFiniteLimits := ⟨fun _ _ _ => inferInstance⟩ }
  let t := (geometricMorphismToMorphismOfTopoi f).comp r
  refine ⟨t, rfl, ?_⟩
  -- Adapt the section comparison in site_cotangent_acyclicity_transfer to the
  -- composite. Restriction evaluates the same operations at G.op.obj X.
  let e (O : Sheaf J CommRingCat.{u}) (V : Wᵒᵖ) :
      ((Sheaf.ringedInverseImage f).obj O).obj.obj (G.op.obj V) ≃+*
        (t.inverseImageRing.obj O).obj.obj V := by
    let X := G.op.obj V
    letI : @BraidedCategory (Sheaf J (Type u)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type u)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : PreservesFiniteProducts f.L := inferInstance
    letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let RO := (Sheaf.sheafCommRingEquivCommRingObj J).functor.obj O
    letI := RO.commRingObj
    let Rring : Sheaf J RingCat.{u} := Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} O
    let S : Sheaf J (Type u) := RO.X
    let eProd : S ⊗ S ⟶ Stacks.CategoryTheory.Sheaf.ringSheaf Rring ⨯ Stacks.CategoryTheory.Sheaf.ringSheaf Rring :=
      Limits.prod.lift (CartesianMonoidalCategory.fst S S) (CartesianMonoidalCategory.snd S S)
    have hAdd : eProd ≫ Stacks.CategoryTheory.Sheaf.ringAddHom Rring = AddMonObj.add (X := S) := by
      refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun U p => ?_
      change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
          (Stacks.CategoryTheory.Sheaf.ringAddHom Rring)
          ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p) =
        (AddMonObj.add (X := S)).hom.app U p
      have hp : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p =
          Stacks.CategoryTheory.Functor.prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
            (A := Stacks.CategoryTheory.Sheaf.ringSheaf Rring)
            (B := Stacks.CategoryTheory.Sheaf.ringSheaf Rring) p.1 p.2 := by
        rw [← Stacks.CategoryTheory.Functor.prodObjMk_map_fst_map_snd
          (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
          ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p)]
        congr 1
        · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
        · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
      rw [hp]
      erw [Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom]
      rfl
    have hMul : eProd ≫ Stacks.CategoryTheory.Sheaf.ringMulHom Rring = MonObj.mul (X := S) := by
      refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun U p => ?_
      change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
          (Stacks.CategoryTheory.Sheaf.ringMulHom Rring)
          ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p) =
        (MonObj.mul (X := S)).hom.app U p
      have hp : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p =
          Stacks.CategoryTheory.Functor.prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
            (A := Stacks.CategoryTheory.Sheaf.ringSheaf Rring)
            (B := Stacks.CategoryTheory.Sheaf.ringSheaf Rring) p.1 p.2 := by
        rw [← Stacks.CategoryTheory.Functor.prodObjMk_map_fst_map_snd
          (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
          ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p)]
        congr 1
        · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
        · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
      rw [hp]
      erw [Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom]
      rfl
    let P : Sheaf J (Type u) ⥤ Type u := f.L ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor K X
    letI : PreservesFiniteProducts P := inferInstance
    have hProdPt : ∀ (x y : (f.L.obj S).obj.obj X),
        P.map eProd ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)) =
          Stacks.CategoryTheory.Functor.prodObjMk (P := P)
            (A := Stacks.CategoryTheory.Sheaf.ringSheaf Rring)
            (B := Stacks.CategoryTheory.Sheaf.ringSheaf Rring) x y := by
      intro x y
      rw [← Stacks.CategoryTheory.Functor.prodObjMk_map_fst_map_snd (P := P)
        (P.map eProd ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)))]
      congr 1
      · erw [← P.map_comp_apply]
        have hf : eProd ≫ Limits.prod.fst = CartesianMonoidalCategory.fst S S := by simp [eProd]; rfl
        rw [hf]
        exact congrArg (fun m => m.hom.app X (x, y)) (Functor.Monoidal.μ_fst f.L S S)
      · erw [← P.map_comp_apply]
        have hs : eProd ≫ Limits.prod.snd = CartesianMonoidalCategory.snd S S := by simp [eProd]; rfl
        rw [hs]
        exact congrArg (fun m => m.hom.app X (x, y)) (Functor.Monoidal.μ_snd f.L S S)
    exact
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun x y => by
          change P.map (MonObj.mul (X := S)) ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)) =
            P.map (Stacks.CategoryTheory.Sheaf.ringMulHom Rring)
              (Stacks.CategoryTheory.Functor.prodObjMk (P := P) x y)
          rw [← hMul]
          erw [P.map_comp_apply, hProdPt]
          rfl
        map_add' := fun x y => by
          change P.map (AddMonObj.add (X := S)) ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)) =
            P.map (Stacks.CategoryTheory.Sheaf.ringAddHom Rring)
              (Stacks.CategoryTheory.Functor.prodObjMk (P := P) x y)
          rw [← hAdd]
          erw [P.map_comp_apply, hProdPt]
          rfl }
  refine ⟨NatIso.ofComponents (fun O =>
    { hom := ⟨{ app := fun V => @CommRingCat.ofHom
                  (((Sheaf.ringedInverseImage f).obj O).obj.obj (G.op.obj V))
                  ((t.inverseImageRing.obj O).obj.obj V) _ _ (e O V).toRingHom
                naturality := fun {X Y} g => by ext x; rfl }⟩
      inv := ⟨{ app := fun V => @CommRingCat.ofHom
                  ((t.inverseImageRing.obj O).obj.obj V)
                  (((Sheaf.ringedInverseImage f).obj O).obj.obj (G.op.obj V)) _ _ (e O V).symm.toRingHom
                naturality := fun {X Y} g => by ext x; rfl }⟩
      hom_inv_id := by apply Sheaf.hom_ext; ext X x; rfl
      inv_hom_id := by apply Sheaf.hom_ext; ext X x; rfl }) ?_⟩
  intro O₁ O₂ α
  apply Sheaf.hom_ext
  ext V x
  exact (congrArg (fun m => m.hom.app V x) (t.inverseImageRing_map_forget α)).symm

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

/-- The inverse image from a DM target on scheme charts of an algebraic space
computes the restricted target ring, compatibly with the structure morphism. -/
theorem schemeCharts_ringedInverseImage
    (X : AlgSpace.{u}) {Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom (ofAlgSpace X) Y)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford (ofAlgSpace X)) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    let H := G.sheafPushforwardContinuous CommRingCat.{u+1} J K
    let φ := inducedEtaleRingedToposMorphism f hY hX
    let O := structureSheafCommRing Y.toSchPseudofunctor
    let R := H.obj (structureSheafCommRing S)
    ∃ t : Stacks.MorphismOfTopoi (Sheaf J (Type (u+1)))
        (Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u+1))),
      t.inverseImage = φ.geometric.L ⋙ G.sheafPushforwardContinuous (Type (u+1)) J K ∧
      ∃ (e : Sheaf.ringedInverseImage φ.geometric ⋙ H ≅ t.inverseImageRing)
        (g : t.inverseImageRing.obj O ⟶ R), e.hom.app O ≫ g = H.map φ.structureMap := by
  intro S J K G
  let hd : G.IsDenseSubsite J K := schemeChartsDense X
  intro H φ O R
  obtain ⟨t,ht,⟨e⟩⟩ := denseRestriction_inverseImageRing φ.geometric J G
  exact ⟨t,ht,e,e.inv.app O ≫ H.map φ.structureMap, e.hom_inv_id_app_assoc O _⟩

end HodgeAtoms.Stack
