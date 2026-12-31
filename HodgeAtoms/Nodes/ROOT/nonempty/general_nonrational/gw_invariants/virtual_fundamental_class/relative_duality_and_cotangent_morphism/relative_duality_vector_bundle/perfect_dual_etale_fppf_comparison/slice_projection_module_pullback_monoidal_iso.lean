module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerreSets.OverPullbackLimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_tensor_pairing_hom_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.conjugate_iso_monoidal
import Mathlib.CategoryTheory.Adjunction.Unique

public section

open CategoryTheory Opposite
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

/-- Pointwise, the adjoint ring map of the structure map of the canonical slice
projection is the geometric unit followed by the direct image of the identification
`e`. -/
private theorem sliceOverDirectRingMap_app
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hstruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    ∀ (V : Cᵒᵖ) (c : (ringCatSheaf R).obj.obj V),
      (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
        (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          r.geometric).homEquiv R (R.over U)) r.structureMap)).hom.app V) c =
      (r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
        r.geometric.R.map (e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))).hom.app V c := by
  intro V c
  have h1 : ((underlyingInverseImageIdentification r.geometric).hom.app R :
      r.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R) ⟶
      r.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R)) = 𝟙 _ := by
    apply InducedCategory.hom_ext
    ext W z
    rfl
  have hid : ∀ y : (r.geometric.R.obj (r.geometric.L.obj
      ((sheafCompose J (forget CommRingCat.{w})).obj R))).obj.obj V,
      (r.geometric.R.map (𝟙 _)).hom.app V y = y := by
    intro y
    rw [r.geometric.R.map_id]
    rfl
  have hunit : (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
      ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        r.geometric).unit.app R)).hom.app V) c =
      (r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V c :=
    hid _
  have hmap : (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
      (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        r.geometric).homEquiv R (R.over U)) r.structureMap)).hom.app V) c =
      ((r.geometric.R.map ((sheafCompose (J.over U) (forget CommRingCat.{w})).map
        r.structureMap)).hom.app V)
        ((r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V c) := by
    rw [Adjunction.homEquiv_apply]
    show ((r.geometric.R.map ((sheafCompose (J.over U) (forget CommRingCat.{w})).map
        r.structureMap)).hom.app V)
        ((((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
          ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            r.geometric).unit.app R)).hom.app V) c) = _
    rw [hunit]
  rw [hmap, ← hstruct]
  show ((r.geometric.R.map ((sheafCompose (J.over U) (forget CommRingCat.{w})).map
      r.structureMap)).hom.app V)
      ((r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V c) =
    ((r.geometric.R.map ((underlyingInverseImageIdentification r.geometric).hom.app R ≫
      (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap)).hom.app V)
      ((r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V c)
  rw [show r.geometric.R.map ((underlyingInverseImageIdentification r.geometric).hom.app R ≫
      (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap) =
    r.geometric.R.map ((underlyingInverseImageIdentification r.geometric).hom.app R) ≫
      r.geometric.R.map ((sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap)
    from r.geometric.R.map_comp _ _]
  show ((r.geometric.R.map ((sheafCompose (J.over U) (forget CommRingCat.{w})).map
      r.structureMap)).hom.app V)
      ((r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V c) =
    ((r.geometric.R.map ((sheafCompose (J.over U) (forget CommRingCat.{w})).map
      r.structureMap)).hom.app V)
      (((r.geometric.R.map ((underlyingInverseImageIdentification r.geometric).hom.app R)).hom.app V)
        ((r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V c))
  have hRmap : ∀ y : (r.geometric.R.obj (r.geometric.L.obj
      ((sheafCompose J (forget CommRingCat.{w})).obj R))).obj.obj V,
      ((r.geometric.R.map ((underlyingInverseImageIdentification r.geometric).hom.app R)).hom.app V) y = y := by
    intro y
    rw [h1]
    exact hid y
  rw [hRmap]

/-- For the finite product monoidal structures, the identification of the geometric
inverse image with slice restriction of type sheaves is compatible with products:
the tensor comparison, followed by `e`, is the tensor product of the components
of `e`. -/
private theorem sliceOverGeometric_product_compatibility
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (X Y : Sheaf J (Type w)) :
    letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
    letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
    letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
    letI : PreservesFiniteProducts r.geometric.L := inferInstance
    letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
    letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
    letI hLmono : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        r.geometric.L :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (J.overPullback (Type w) U) :=
      Functor.Monoidal.ofChosenFiniteProducts _
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal X Y ≫ e.hom.app (X ⊗ Y) =
      e.hom.app X ⊗ₘ e.hom.app Y := by
  letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
  letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
  letI : PreservesFiniteProducts r.geometric.L := inferInstance
  letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
  letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
  letI hLmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      r.geometric.L :=
    Functor.Monoidal.ofChosenFiniteProducts _
  letI hOmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (J.overPullback (Type w) U) :=
    Functor.Monoidal.ofChosenFiniteProducts _
  have hfstO : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y ≫
        (J.overPullback (Type w) U).map (SemiCartesianMonoidalCategory.fst X Y) =
      SemiCartesianMonoidalCategory.fst ((J.overPullback (Type w) U).obj X) ((J.overPullback (Type w) U).obj Y) :=
    Functor.Monoidal.μ_fst _ X Y
  have hsndO : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y ≫
        (J.overPullback (Type w) U).map (SemiCartesianMonoidalCategory.snd X Y) =
      SemiCartesianMonoidalCategory.snd ((J.overPullback (Type w) U).obj X) ((J.overPullback (Type w) U).obj Y) :=
    Functor.Monoidal.μ_snd _ X Y
  have hfstO' : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y ≫
        SemiCartesianMonoidalCategory.fst ((J.overPullback (Type w) U).obj X) ((J.overPullback (Type w) U).obj Y) =
      SemiCartesianMonoidalCategory.fst ((J.overPullback (Type w) U).obj X) ((J.overPullback (Type w) U).obj Y) :=
    hfstO
  have hsndO' : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y ≫
        SemiCartesianMonoidalCategory.snd ((J.overPullback (Type w) U).obj X) ((J.overPullback (Type w) U).obj Y) =
      SemiCartesianMonoidalCategory.snd ((J.overPullback (Type w) U).obj X) ((J.overPullback (Type w) U).obj Y) :=
    hsndO
  have hμover : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext
      (X := (J.overPullback (Type w) U).obj X)
      (Y := (J.overPullback (Type w) U).obj Y)
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y) (𝟙 _) ?_ ?_
    · simp only [Category.id_comp]
      exact hfstO'
    · simp only [Category.id_comp]
      exact hsndO'
  have htensor : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y :=
    (NatTrans.IsMonoidal.of_cartesianMonoidalCategory r.geometric.L
      (J.overPullback (Type w) U) e.hom).tensor X Y
  rw [hμover] at htensor
  exact htensor.trans (Category.comp_id _)

/-- For a module map restricted to the slice site, the transport of its underlying
map of type sheaves through the identification of the geometric inverse image with
slice restriction is additive: the geometric inverse image of the addition on the
first module sheaf, followed by the transport, is the inverse tensor comparison
followed by the tensor product of the transport with itself, followed by addition
on the second module sheaf. -/
private theorem sliceOverTheta_add
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    {N : SheafOfModules.{w} (ringCatSheaf (R.over U))}
    (φ : (SheafOfModules.overFunctor (ringCatSheaf R) U).obj M ⟶ N) :
    letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
    letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
    letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
    letI : PreservesFiniteProducts r.geometric.L := inferInstance
    letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
    letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
    letI hLmono : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        r.geometric.L :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI hOmono : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (J.overPullback (Type w) U) :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    letI : AddGrpObj (UT_R.obj M) := CategoryTheory.Sheaf.moduleSheafAdditiveObject R M
    letI : AddGrpObj (UT_S.obj N) :=
      CategoryTheory.Sheaf.moduleSheafAdditiveObject (R.over U) N
    letI : AddMonObj (UT_R.obj M) := AddGrpObj.toAddMonObj
    letI : AddMonObj (UT_S.obj N) := AddGrpObj.toAddMonObj
    let θ : r.geometric.L.obj (UT_R.obj M) ⟶ UT_S.obj N :=
      e.hom.app (UT_R.obj M) ≫ UT_S.map φ
    r.geometric.L.map (AddMonObj.add (X := UT_R.obj M)) ≫ θ =
      inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
        (UT_R.obj M) (UT_R.obj M)) ≫ (θ ⊗ₘ θ) ≫ AddMonObj.add (X := UT_S.obj N) := by
  letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
  letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
  letI : PreservesFiniteProducts r.geometric.L := inferInstance
  letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
  letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
  letI hLmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      r.geometric.L :=
    Functor.Monoidal.ofChosenFiniteProducts _
  letI hOmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (J.overPullback (Type w) U) :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  letI : AddGrpObj (UT_R.obj M) := CategoryTheory.Sheaf.moduleSheafAdditiveObject R M
  letI : AddGrpObj (UT_S.obj N) :=
    CategoryTheory.Sheaf.moduleSheafAdditiveObject (R.over U) N
  letI : AddGrpObj (r.geometric.L.obj (UT_R.obj M)) := r.geometric.L.addGrpObjObj
  letI : AddGrpObj ((J.overPullback (Type w) U).obj (UT_R.obj M)) :=
    (J.overPullback (Type w) U).addGrpObjObj
  letI : AddMonObj (UT_R.obj M) := AddGrpObj.toAddMonObj
  letI : AddMonObj (UT_S.obj N) := AddGrpObj.toAddMonObj
  letI : AddMonObj (r.geometric.L.obj (UT_R.obj M)) := AddGrpObj.toAddMonObj
  letI : AddMonObj ((J.overPullback (Type w) U).obj (UT_R.obj M)) :=
    AddGrpObj.toAddMonObj
  let θ : r.geometric.L.obj (UT_R.obj M) ⟶ UT_S.obj N :=
    e.hom.app (UT_R.obj M) ≫ UT_S.map φ
  have heμ' : ∀ (X Y : Sheaf J (Type w)),
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal X Y ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) :=
    fun X Y => sliceOverGeometric_product_compatibility R U r e X Y
  have hμover : ∀ (X Y : Sheaf J (Type w)),
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y =
        𝟙 ((J.overPullback (Type w) U).obj X ⊗ (J.overPullback (Type w) U).obj Y) := by
    intro X Y
    refine CartesianMonoidalCategory.hom_ext
      (X := (J.overPullback (Type w) U).obj X)
      (Y := (J.overPullback (Type w) U).obj Y)
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y) (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst _ X Y).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd _ X Y).trans (Category.id_comp _).symm
  have haddover : AddMonObj.add (X := (J.overPullback (Type w) U).obj (UT_R.obj M)) =
      (J.overPullback (Type w) U).map (AddMonObj.add (X := UT_R.obj M)) := by
    show @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal _ _ ≫
        (J.overPullback (Type w) U).map (AddMonObj.add (X := UT_R.obj M)) = _
    rw [hμover]
    exact Category.id_comp _
  have haddφ : AddMonObj.add (X := (J.overPullback (Type w) U).obj (UT_R.obj M)) ≫
        UT_S.map φ =
      (UT_S.map φ ⊗ₘ UT_S.map φ) ≫ AddMonObj.add (X := UT_S.obj N) := by
    rw [haddover]
    apply InducedCategory.hom_ext
    ext W z
    exact (φ.val.app W).hom.map_add z.1 z.2
  have headd : AddMonObj.add (X := r.geometric.L.obj (UT_R.obj M)) ≫ e.hom.app _ =
      (e.hom.app _ ⊗ₘ e.hom.app _) ≫
        AddMonObj.add (X := (J.overPullback (Type w) U).obj (UT_R.obj M)) := by
    show (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal _ _ ≫
        r.geometric.L.map (AddMonObj.add (X := UT_R.obj M))) ≫ e.hom.app _ =
      (e.hom.app _ ⊗ₘ e.hom.app _) ≫
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal _ _ ≫
          (J.overPullback (Type w) U).map (AddMonObj.add (X := UT_R.obj M)))
    rw [Category.assoc, e.hom.naturality, ← Category.assoc]
    erw [heμ', hμover]
    exact congrArg _ (Category.id_comp _).symm
  have haddθ : AddMonObj.add (X := r.geometric.L.obj (UT_R.obj M)) ≫ θ =
      (θ ⊗ₘ θ) ≫ AddMonObj.add (X := UT_S.obj N) := by
    have hθ : θ = e.hom.app (UT_R.obj M) ≫ UT_S.map φ := rfl
    calc AddMonObj.add (X := r.geometric.L.obj (UT_R.obj M)) ≫ θ
        = ((e.hom.app _ ⊗ₘ e.hom.app _) ≫
            AddMonObj.add (X := (J.overPullback (Type w) U).obj (UT_R.obj M))) ≫
            UT_S.map φ := by
          rw [hθ]
          erw [← Category.assoc, headd]
      _ = (θ ⊗ₘ θ) ≫ AddMonObj.add (X := UT_S.obj N) := by
          erw [Category.assoc, haddφ, ← Category.assoc, tensorHom_comp_tensorHom]
  have haddθ' : r.geometric.L.map (AddMonObj.add (X := UT_R.obj M)) ≫ θ =
      inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
        (UT_R.obj M) (UT_R.obj M)) ≫ (θ ⊗ₘ θ) ≫ AddMonObj.add (X := UT_S.obj N) := by
    have h1 : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
          (UT_R.obj M) (UT_R.obj M) ≫
          (r.geometric.L.map (AddMonObj.add (X := UT_R.obj M)) ≫ θ) =
        (θ ⊗ₘ θ) ≫ AddMonObj.add (X := UT_S.obj N) := by
      have h2 : AddMonObj.add (X := r.geometric.L.obj (UT_R.obj M)) =
          @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
            (UT_R.obj M) (UT_R.obj M) ≫
            r.geometric.L.map (AddMonObj.add (X := UT_R.obj M)) := rfl
      rw [← Category.assoc, ← h2]
      exact haddθ
    calc r.geometric.L.map (AddMonObj.add (X := UT_R.obj M)) ≫ θ
        = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
            (UT_R.obj M) (UT_R.obj M)) ≫
            (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
              (UT_R.obj M) (UT_R.obj M) ≫
              (r.geometric.L.map (AddMonObj.add (X := UT_R.obj M)) ≫ θ)) := by
          rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
            (UT_R.obj M) (UT_R.obj M)) ≫
            (θ ⊗ₘ θ) ≫ AddMonObj.add (X := UT_S.obj N) :=
          congrArg _ h1
  exact haddθ'

/-- For a module map restricted to the slice site, the transport of its underlying
map of type sheaves through the identification of the geometric inverse image with
slice restriction is linear: the geometric inverse image of scalar multiplication
on the first module sheaf, followed by the transport, is the inverse tensor
comparison followed by the tensor product of the identification on the underlying
ring sheaf with the transport, followed by scalar multiplication on the second
module sheaf. -/
private theorem sliceOverTheta_smul
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    {N : SheafOfModules.{w} (ringCatSheaf (R.over U))}
    (φ : (SheafOfModules.overFunctor (ringCatSheaf R) U).obj M ⟶ N) :
    letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
    letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
    letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
    letI : PreservesFiniteProducts r.geometric.L := inferInstance
    letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
    letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
    letI hLmono : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        r.geometric.L :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    let UR : Sheaf J (Type w) :=
      (sheafCompose J (forget CommRingCat.{w})).obj R
    let θ : r.geometric.L.obj (UT_R.obj M) ⟶ UT_S.obj N :=
      e.hom.app (UT_R.obj M) ≫ UT_S.map φ
    r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M) ≫ θ =
      inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M)) ≫
        (e.hom.app UR ⊗ₘ θ) ≫
        CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N := by
  letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
  letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
  letI : PreservesFiniteProducts r.geometric.L := inferInstance
  letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
  letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
  letI hLmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      r.geometric.L :=
    Functor.Monoidal.ofChosenFiniteProducts _
  letI hOmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (J.overPullback (Type w) U) :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let UR : Sheaf J (Type w) :=
    (sheafCompose J (forget CommRingCat.{w})).obj R
  let θ : r.geometric.L.obj (UT_R.obj M) ⟶ UT_S.obj N :=
    e.hom.app (UT_R.obj M) ≫ UT_S.map φ
  let sliceScalar : (J.overPullback (Type w) U).obj (UR ⊗ UT_R.obj M) ⟶
      (J.overPullback (Type w) U).obj (UT_R.obj M) :=
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal UR (UT_R.obj M) ≫
      (J.overPullback (Type w) U).map (CategoryTheory.Sheaf.moduleSheafScalarAction R M)
  have heμ' : ∀ (X Y : Sheaf J (Type w)),
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal X Y ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) :=
    fun X Y => sliceOverGeometric_product_compatibility R U r e X Y
  have hμover : ∀ (X Y : Sheaf J (Type w)),
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y =
        𝟙 ((J.overPullback (Type w) U).obj X ⊗ (J.overPullback (Type w) U).obj Y) := by
    intro X Y
    refine CartesianMonoidalCategory.hom_ext
      (X := (J.overPullback (Type w) U).obj X)
      (Y := (J.overPullback (Type w) U).obj Y)
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal X Y) (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst _ X Y).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd _ X Y).trans (Category.id_comp _).symm
  have hsmulφ : sliceScalar ≫ UT_S.map φ =
      (𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ UT_S.map φ) ≫
        CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N := by
    have hslice : sliceScalar =
        (J.overPullback (Type w) U).map (CategoryTheory.Sheaf.moduleSheafScalarAction R M) := by
      rw [show sliceScalar =
          @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal UR (UT_R.obj M) ≫
            (J.overPullback (Type w) U).map
              (CategoryTheory.Sheaf.moduleSheafScalarAction R M) from rfl, hμover]
      erw [Category.id_comp]
    rw [hslice]
    apply InducedCategory.hom_ext
    ext W z
    exact (φ.val.app W).hom.map_smul z.1 z.2
  have heact : (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M) ≫
        r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M)) ≫
      e.hom.app (UT_R.obj M) =
      (e.hom.app UR ⊗ₘ e.hom.app (UT_R.obj M)) ≫ sliceScalar := by
    rw [Category.assoc, e.hom.naturality, ← Category.assoc]
    erw [heμ']
    rw [show sliceScalar =
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hOmono.toLaxMonoidal UR (UT_R.obj M) ≫
          (J.overPullback (Type w) U).map
            (CategoryTheory.Sheaf.moduleSheafScalarAction R M) from rfl]
    erw [hμover, Category.id_comp]
    rfl
  have hactθ : (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M) ≫
        r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M)) ≫ θ =
      (e.hom.app UR ⊗ₘ θ) ≫
        CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N := by
    have hθ : θ = e.hom.app (UT_R.obj M) ≫ UT_S.map φ := rfl
    calc (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M) ≫
          r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M)) ≫ θ
        = ((e.hom.app UR ⊗ₘ e.hom.app (UT_R.obj M)) ≫ sliceScalar) ≫ UT_S.map φ := by
          rw [hθ]
          erw [← Category.assoc, heact]
      _ = (e.hom.app UR ⊗ₘ θ) ≫
            CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N := by
          erw [Category.assoc, hsmulφ, ← Category.assoc, tensorHom_comp_tensorHom,
            Category.comp_id]
  have hkey' : r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M) ≫ θ =
      inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M)) ≫
        (e.hom.app UR ⊗ₘ θ) ≫
        CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N := by
    have h1 : @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M) ≫
          (r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M) ≫ θ) =
        (e.hom.app UR ⊗ₘ θ) ≫
          CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N := by
      rw [← Category.assoc]
      exact hactθ
    calc r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M) ≫ θ
        = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M)) ≫
            (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M) ≫
              (r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M) ≫ θ)) := by
          rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal UR (UT_R.obj M)) ≫
            ((e.hom.app UR ⊗ₘ θ) ≫
              CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N) :=
          congrArg _ h1
  exact hkey'

/-- The transpose of `e.hom.app` on the underlying sheaf of `M` lifts to a module
map `M → moduleDirectImage r (overFunctor M)`. -/
private theorem sliceOverDirectImageUnitLift
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hstruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    ∃ u : M ⟶ (Sheaf.moduleDirectImage r).obj
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map u =
        r.geometric.adj.homEquiv _ _
          (e.hom.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M)) := by
  letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
  letI : PreservesFiniteProducts r.geometric.L := inferInstance
  letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
  letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
  letI hLmono : r.geometric.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : PreservesLimitsOfSize.{0, 0} r.geometric.R :=
    r.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts r.geometric.R := inferInstance
  letI hRmono : r.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let FM : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
    (SheafOfModules.overFunctor (ringCatSheaf R) U).obj M
  letI : AddGrpObj (UT_R.obj M) := CategoryTheory.Sheaf.moduleSheafAdditiveObject R M
  letI : AddGrpObj (UT_S.obj FM) :=
    CategoryTheory.Sheaf.moduleSheafAdditiveObject (R.over U) FM
  letI : AddMonObj (UT_R.obj M) := AddGrpObj.toAddMonObj
  letI : AddMonObj (UT_S.obj FM) := AddGrpObj.toAddMonObj
  let UR : Sheaf J (Type w) := (sheafCompose J (forget CommRingCat.{w})).obj R
  let θ : r.geometric.L.obj (UT_R.obj M) ⟶ UT_S.obj FM :=
    e.hom.app (UT_R.obj M)
  let u0 : UT_R.obj M ⟶ r.geometric.R.obj (UT_S.obj FM) :=
    r.geometric.adj.homEquiv _ _ θ
  let ρ : UR ⟶ r.geometric.R.obj ((J.overPullback (Type w) U).obj UR) :=
    r.geometric.adj.homEquiv _ _ (e.hom.app UR)
  have haddθ : r.geometric.L.map (AddMonObj.add (X := UT_R.obj M)) ≫ θ =
      inv (Functor.LaxMonoidal.μ r.geometric.L (UT_R.obj M) (UT_R.obj M)) ≫
        (θ ⊗ₘ θ) ≫ AddMonObj.add (X := UT_S.obj FM) := by
    have h := sliceOverTheta_add R U r e (M := M) (N := FM) (𝟙 FM)
    exact h
  have hadd_u : AddMonObj.add (X := UT_R.obj M) ≫ u0 =
      (u0 ⊗ₘ u0) ≫ Functor.LaxMonoidal.μ r.geometric.R _ _ ≫
        r.geometric.R.map (AddMonObj.add (X := UT_S.obj FM)) := by
    have h := congrArg (r.geometric.adj.homEquiv _ _) haddθ
    rw [r.geometric.adj.homEquiv_naturality_left] at h
    have h2 := @CategoryTheory.Sheaf.adj_homEquiv_product_transpose _ _ _ _ _ _ _ _
      r.geometric.adj hLmono hRmono _ _ _ _ _ θ θ (AddMonObj.add (X := UT_S.obj FM))
    exact h.trans h2
  have hsmulθ : r.geometric.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M) ≫ θ =
      inv (Functor.LaxMonoidal.μ r.geometric.L UR (UT_R.obj M)) ≫
        (e.hom.app UR ⊗ₘ θ) ≫
          CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) FM := by
    have h := sliceOverTheta_smul R U r e (M := M) (N := FM) (𝟙 FM)
    exact h
  have hsmul_u : CategoryTheory.Sheaf.moduleSheafScalarAction R M ≫ u0 =
      (ρ ⊗ₘ u0) ≫ Functor.LaxMonoidal.μ r.geometric.R _ _ ≫
        r.geometric.R.map (CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) FM) := by
    have h := congrArg (r.geometric.adj.homEquiv _ _) hsmulθ
    rw [r.geometric.adj.homEquiv_naturality_left] at h
    have h2 := @CategoryTheory.Sheaf.adj_homEquiv_product_transpose _ _ _ _ _ _ _ _
      r.geometric.adj hLmono hRmono _ _ _ _ _ (e.hom.app UR) θ
      (CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) FM)
    exact h.trans h2
  have haddμ : ∀ (V : Cᵒᵖ) (x y : M.val.obj V),
      u0.hom.app V (x + y) =
        (Functor.LaxMonoidal.μ r.geometric.R (UT_S.obj FM) (UT_S.obj FM) ≫
          r.geometric.R.map (AddMonObj.add (X := UT_S.obj FM))).hom.app V
          (u0.hom.app V x, u0.hom.app V y) := by
    intro V x y
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hadd_u) V) (x, y)
    exact happ
  have hρs : ∀ (V : Cᵒᵖ) (s : (ringCatSheaf R).obj.obj V),
      ρ.hom.app V s =
        (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
          (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            r.geometric).homEquiv R (R.over U)) r.structureMap)).hom.app V) s := by
    intro V s
    have hρ : ρ = r.geometric.adj.unit.app UR ≫ r.geometric.R.map (e.hom.app UR) :=
      r.geometric.adj.homEquiv_unit _ _ _
    rw [hρ]
    exact (sliceOverDirectRingMap_app R U r e hstruct V s).symm
  have hsmulμ : ∀ (V : Cᵒᵖ) (s : (ringCatSheaf R).obj.obj V) (x : M.val.obj V),
      u0.hom.app V (s • x) =
        (Functor.LaxMonoidal.μ r.geometric.R _ _ ≫
          r.geometric.R.map
            (CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) FM)).hom.app V
          (ρ.hom.app V s, u0.hom.app V x) := by
    intro V s x
    have happS := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsmul_u) V) (s, x)
    exact happS
  let u : M ⟶ (Sheaf.moduleDirectImage r).obj
      ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) :=
    { val :=
      { app V := ModuleCat.ofHom (X := M.val.obj V)
          (Y := ((Sheaf.moduleDirectImage r).obj
            ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M)).val.obj V)
          { toFun := u0.hom.app V
            map_add' := by
              intro x y
              exact haddμ V x y
            map_smul' := by
              intro s x
              rw [hsmulμ V s x, hρs V s]
              exact (CategoryTheory.Sheaf.moduleDirectImageOverDirectImageRing_smul_app
                r FM V _ _).symm.trans
                (CategoryTheory.Sheaf.moduleDirectImage_smul_app r FM V s _).symm }
        naturality := fun {V W} g => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact ConcreteCategory.congr_hom (CC := fun X => X) (u0.hom.naturality g) x } }
  refine ⟨u, ?_⟩
  apply InducedCategory.hom_ext
  ext V x
  rfl

/-- The map `e.inv.app` on the underlying sheaf of `moduleDirectImage r N`
followed by the geometric counit lifts to a module map
`overFunctor (moduleDirectImage r N) → N`. -/
private theorem sliceOverDirectImageCounitLift
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hstruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (N : SheafOfModules.{w} (ringCatSheaf (R.over U))) :
    ∃ ε : (SheafOfModules.overFunctor (ringCatSheaf R) U).obj
        ((Sheaf.moduleDirectImage r).obj N) ⟶ N,
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})).map ε =
        e.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj
          ((Sheaf.moduleDirectImage r).obj N)) ≫
        r.geometric.adj.counit.app ((SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
            sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj N) := by
  letI : PreservesFiniteLimits r.geometric.L := r.geometric.preservesFiniteLimits
  letI : PreservesFiniteProducts r.geometric.L := inferInstance
  letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
  letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
  letI hLmono : r.geometric.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI hPmono : (J.overPullback (Type w) U).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  letI : PreservesLimitsOfSize.{0, 0} r.geometric.R :=
    r.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts r.geometric.R := inferInstance
  letI hDmono : r.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let GN : SheafOfModules.{w} (ringCatSheaf R) := (Sheaf.moduleDirectImage r).obj N
  let FGN : SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
    (SheafOfModules.overFunctor (ringCatSheaf R) U).obj GN
  letI : AddGrpObj (UT_R.obj GN) := CategoryTheory.Sheaf.moduleSheafAdditiveObject R GN
  letI : AddGrpObj (UT_S.obj N) :=
    CategoryTheory.Sheaf.moduleSheafAdditiveObject (R.over U) N
  letI : AddMonObj (UT_R.obj GN) := AddGrpObj.toAddMonObj
  letI : AddMonObj (UT_S.obj N) := AddGrpObj.toAddMonObj
  let UR : Sheaf J (Type w) := (sheafCompose J (forget CommRingCat.{w})).obj R
  let US : Sheaf (J.over U) (Type w) :=
    (sheafCompose (J.over U) (forget CommRingCat.{w})).obj (R.over U)
  let ψ : (J.overPullback (Type w) U).obj (UT_R.obj GN) ⟶ UT_S.obj N :=
    e.inv.app (UT_R.obj GN) ≫ r.geometric.adj.counit.app (UT_S.obj N)
  let ρ : UR ⟶ r.geometric.R.obj US :=
    r.geometric.adj.homEquiv _ _ (e.hom.app UR)
  let actA : UR ⊗ UT_R.obj GN ⟶ UT_R.obj GN :=
    CategoryTheory.Sheaf.moduleSheafScalarAction R GN
  let actX : US ⊗ UT_S.obj N ⟶ UT_S.obj N :=
    CategoryTheory.Sheaf.moduleSheafScalarAction (R.over U) N
  have heψ : e.hom.app (UT_R.obj GN) ≫ ψ =
      r.geometric.adj.counit.app (UT_S.obj N) := by
    have hih : e.hom.app (UT_R.obj GN) ≫ e.inv.app (UT_R.obj GN) = 𝟙 _ := by
      rw [← NatTrans.comp_app, e.hom_inv_id, NatTrans.id_app]
    show e.hom.app (UT_R.obj GN) ≫
        (e.inv.app (UT_R.obj GN) ≫ r.geometric.adj.counit.app (UT_S.obj N)) = _
    erw [← Category.assoc, hih, Category.id_comp]
  have htrcounit : ∀ (Y : Sheaf (J.over U) (Type w)),
      r.geometric.adj.homEquiv _ _ (r.geometric.adj.counit.app Y) = 𝟙 _ := by
    intro Y
    have h : (r.geometric.adj.homEquiv _ _).symm (𝟙 _) =
        r.geometric.adj.counit.app Y := by
      rw [r.geometric.adj.homEquiv_counit]
      simp
    exact (r.geometric.adj.homEquiv _ _).eq_symm_apply.mp h.symm
  have heμ' : ∀ (X Y : Sheaf J (Type w)),
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal X Y ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) :=
    fun X Y => sliceOverGeometric_product_compatibility R U r e X Y
  have hρs : ∀ (V : Cᵒᵖ) (s : (ringCatSheaf R).obj.obj V),
      ρ.hom.app V s =
        (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
          (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            r.geometric).homEquiv R (R.over U)) r.structureMap)).hom.app V) s := by
    intro V s
    have hρ : ρ = r.geometric.adj.unit.app UR ≫ r.geometric.R.map (e.hom.app UR) :=
      r.geometric.adj.homEquiv_unit _ _ _
    rw [hρ]
    exact (sliceOverDirectRingMap_app R U r e hstruct V s).symm
  have hactAsec : ∀ (V : Cᵒᵖ) (s : (ringCatSheaf R).obj.obj V) (m : GN.val.obj V),
      actA.hom.app V (s, m) =
        ((ρ ⊗ₘ 𝟙 (r.geometric.R.obj (UT_S.obj N))) ≫
          Functor.LaxMonoidal.μ r.geometric.R US (UT_S.obj N) ≫
          r.geometric.R.map actX).hom.app V (s, m) := by
    intro V s m
    have h1 : actA.hom.app V (s, m) = s • m := rfl
    have h2 : ((ρ ⊗ₘ 𝟙 (r.geometric.R.obj (UT_S.obj N))) ≫
          Functor.LaxMonoidal.μ r.geometric.R US (UT_S.obj N) ≫
          r.geometric.R.map actX).hom.app V (s, m) =
        (Functor.LaxMonoidal.μ r.geometric.R US (UT_S.obj N) ≫
          r.geometric.R.map actX).hom.app V (ρ.hom.app V s, m) := rfl
    rw [h1, h2, hρs V s, CategoryTheory.Sheaf.moduleDirectImage_smul_app]
    exact (CategoryTheory.Sheaf.moduleDirectImageOverDirectImageRing_smul_app
      r N V _ _).symm
  have hactA : actA = (ρ ⊗ₘ 𝟙 (r.geometric.R.obj (UT_S.obj N))) ≫
      Functor.LaxMonoidal.μ r.geometric.R US (UT_S.obj N) ≫
        r.geometric.R.map actX := by
    apply InducedCategory.hom_ext
    ext V z
    exact hactAsec V z.1 z.2
  have haddψ : (J.overPullback (Type w) U).map (AddMonObj.add (X := UT_R.obj GN)) ≫ ψ =
      (ψ ⊗ₘ ψ) ≫ AddMonObj.add (X := UT_S.obj N) := by
    have hL : e.hom.app (UT_R.obj GN ⊗ UT_R.obj GN) ≫
        ((J.overPullback (Type w) U).map (AddMonObj.add (X := UT_R.obj GN)) ≫ ψ) =
        r.geometric.L.map (AddMonObj.add (X := UT_R.obj GN)) ≫
          r.geometric.adj.counit.app (UT_S.obj N) := by
      rw [← Category.assoc, ← e.hom.naturality, Category.assoc, heψ]
    have hR : e.hom.app (UT_R.obj GN ⊗ UT_R.obj GN) ≫
        ((ψ ⊗ₘ ψ) ≫ AddMonObj.add (X := UT_S.obj N)) =
        inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
            (UT_R.obj GN) (UT_R.obj GN)) ≫
          ((r.geometric.adj.counit.app (UT_S.obj N) ⊗ₘ
            r.geometric.adj.counit.app (UT_S.obj N)) ≫
            AddMonObj.add (X := UT_S.obj N)) := by
      calc e.hom.app (UT_R.obj GN ⊗ UT_R.obj GN) ≫
            ((ψ ⊗ₘ ψ) ≫ AddMonObj.add (X := UT_S.obj N))
          = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                (UT_R.obj GN) (UT_R.obj GN)) ≫
              ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                  (UT_R.obj GN) (UT_R.obj GN) ≫
                e.hom.app (UT_R.obj GN ⊗ UT_R.obj GN)) ≫
                ((ψ ⊗ₘ ψ) ≫ AddMonObj.add (X := UT_S.obj N))) := by
            simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                (UT_R.obj GN) (UT_R.obj GN)) ≫
              (((e.hom.app (UT_R.obj GN) ⊗ₘ e.hom.app (UT_R.obj GN)) ≫
                (ψ ⊗ₘ ψ)) ≫ AddMonObj.add (X := UT_S.obj N)) := by
            erw [heμ' (UT_R.obj GN) (UT_R.obj GN),
              ← Category.assoc (e.hom.app (UT_R.obj GN) ⊗ₘ e.hom.app (UT_R.obj GN))
                (ψ ⊗ₘ ψ) (AddMonObj.add (X := UT_S.obj N))]
        _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                (UT_R.obj GN) (UT_R.obj GN)) ≫
              (((e.hom.app (UT_R.obj GN) ≫ ψ) ⊗ₘ (e.hom.app (UT_R.obj GN) ≫ ψ)) ≫
                AddMonObj.add (X := UT_S.obj N)) := by
            rw [tensorHom_comp_tensorHom]
        _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                (UT_R.obj GN) (UT_R.obj GN)) ≫
              ((r.geometric.adj.counit.app (UT_S.obj N) ⊗ₘ
                r.geometric.adj.counit.app (UT_S.obj N)) ≫
                AddMonObj.add (X := UT_S.obj N)) := by
            rw [heψ]
    have key : e.hom.app (UT_R.obj GN ⊗ UT_R.obj GN) ≫
        ((J.overPullback (Type w) U).map (AddMonObj.add (X := UT_R.obj GN)) ≫ ψ) =
        e.hom.app (UT_R.obj GN ⊗ UT_R.obj GN) ≫
          ((ψ ⊗ₘ ψ) ≫ AddMonObj.add (X := UT_S.obj N)) := by
      rw [hL, hR]
      apply (r.geometric.adj.homEquiv _ _).injective
      have h2 := @CategoryTheory.Sheaf.adj_homEquiv_product_transpose _ _ _ _ _ _ _ _
        r.geometric.adj hLmono hDmono _ _ _ _ _
        (r.geometric.adj.counit.app (UT_S.obj N))
        (r.geometric.adj.counit.app (UT_S.obj N))
        (AddMonObj.add (X := UT_S.obj N))
      erw [r.geometric.adj.homEquiv_naturality_left, h2, htrcounit]
      erw [Category.comp_id]
    exact (cancel_epi (e.hom.app (UT_R.obj GN ⊗ UT_R.obj GN))).mp key
  have hsmulψ : (J.overPullback (Type w) U).map actA ≫ ψ =
      (𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ ψ) ≫ actX := by
    have hL : e.hom.app (UR ⊗ UT_R.obj GN) ≫
        ((J.overPullback (Type w) U).map actA ≫ ψ) =
        r.geometric.L.map actA ≫ r.geometric.adj.counit.app (UT_S.obj N) := by
      rw [← Category.assoc, ← e.hom.naturality, Category.assoc, heψ]
    have hR : e.hom.app (UR ⊗ UT_R.obj GN) ≫
        ((𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ ψ) ≫ actX) =
        inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
            UR (UT_R.obj GN)) ≫
          ((e.hom.app UR ⊗ₘ r.geometric.adj.counit.app (UT_S.obj N)) ≫ actX) := by
      calc e.hom.app (UR ⊗ UT_R.obj GN) ≫
            ((𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ ψ) ≫ actX)
          = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                UR (UT_R.obj GN)) ≫
              ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                  UR (UT_R.obj GN) ≫ e.hom.app (UR ⊗ UT_R.obj GN)) ≫
                ((𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ ψ) ≫ actX)) := by
            simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                UR (UT_R.obj GN)) ≫
              (((e.hom.app UR ⊗ₘ e.hom.app (UT_R.obj GN)) ≫
                (𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ ψ)) ≫ actX) := by
            erw [heμ' UR (UT_R.obj GN),
              ← Category.assoc (e.hom.app UR ⊗ₘ e.hom.app (UT_R.obj GN))
                (𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ ψ) actX]
        _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                UR (UT_R.obj GN)) ≫
              (((e.hom.app UR ≫ 𝟙 ((J.overPullback (Type w) U).obj UR)) ⊗ₘ
                (e.hom.app (UT_R.obj GN) ≫ ψ)) ≫ actX) := by
            rw [tensorHom_comp_tensorHom]
        _ = inv (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hLmono.toLaxMonoidal
                UR (UT_R.obj GN)) ≫
              ((e.hom.app UR ⊗ₘ r.geometric.adj.counit.app (UT_S.obj N)) ≫ actX) := by
            rw [Category.comp_id, heψ]
    have key : e.hom.app (UR ⊗ UT_R.obj GN) ≫
        ((J.overPullback (Type w) U).map actA ≫ ψ) =
        e.hom.app (UR ⊗ UT_R.obj GN) ≫
          ((𝟙 ((J.overPullback (Type w) U).obj UR) ⊗ₘ ψ) ≫ actX) := by
      rw [hL, hR]
      apply (r.geometric.adj.homEquiv _ _).injective
      have h2 := @CategoryTheory.Sheaf.adj_homEquiv_product_transpose _ _ _ _ _ _ _ _
        r.geometric.adj hLmono hDmono _ _ _ _ _
        (e.hom.app UR) (r.geometric.adj.counit.app (UT_S.obj N)) actX
      erw [r.geometric.adj.homEquiv_naturality_left, h2, htrcounit]
      erw [Category.comp_id]
      exact hactA
    exact (cancel_epi (e.hom.app (UR ⊗ UT_R.obj GN))).mp key
  have haddψsec : ∀ (V : (Over U)ᵒᵖ) (x y : FGN.val.obj V),
      ψ.hom.app V (x + y) =
        AddMonObj.add (X := UT_S.obj N).hom.app V (ψ.hom.app V x, ψ.hom.app V y) := by
    intro V x y
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom haddψ) V) (x, y)
    exact happ
  have hsmulψsec : ∀ (V : (Over U)ᵒᵖ)
      (s : (ringCatSheaf (R.over U)).obj.obj V) (x : FGN.val.obj V),
      ψ.hom.app V (s • x) = actX.hom.app V (s, ψ.hom.app V x) := by
    intro V s x
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsmulψ) V) (s, x)
    exact happ
  refine ⟨{ val := { app := ?_, naturality := ?_ } }, ?_⟩
  · intro V
    exact ModuleCat.ofHom (R := (ringCatSheaf (R.over U)).obj.obj V)
      (X := FGN.val.obj V) (Y := N.val.obj V)
      { toFun := ψ.hom.app V
        map_add' := by
          intro x y
          exact haddψsec V x y
        map_smul' := by
          intro s x
          exact hsmulψsec V s x }
  · intro V W g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (CC := fun X => X) (ψ.hom.naturality g) x
  apply InducedCategory.hom_ext
  ext V x
  rfl

/-- The lifted unit is natural because it is natural on underlying sheaves of sets. -/
private theorem sliceOverDirect_unit_nat
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (unitApp : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      M ⟶ (Sheaf.moduleDirectImage r).obj
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M))
    (hunit : ∀ M,
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map (unitApp M) =
        (r.geometric.adj.ofNatIsoLeft e).unit.app
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M))
    {M M' : SheafOfModules.{w} (ringCatSheaf R)} (f : M ⟶ M') :
    f ≫ unitApp M' =
      unitApp M ≫
        (Sheaf.moduleDirectImage r).map
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).map f) := by
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  let F : SheafOfModules.{w} (ringCatSheaf R) ⥤
      SheafOfModules.{w} ((ringCatSheaf R).over U) :=
    SheafOfModules.overFunctor (ringCatSheaf R) U
  let G : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤
      SheafOfModules.{w} (ringCatSheaf R) :=
    Sheaf.moduleDirectImage r
  have hG_UT : G ⋙ UT_R = UT_S ⋙ r.geometric.R :=
    CategoryTheory.Sheaf.moduleDirectImage_comp_underlying r
  have hG_map : ∀ {N N' : SheafOfModules.{w} (ringCatSheaf (R.over U))} (g : N ⟶ N'),
      UT_R.map (G.map g) = r.geometric.R.map (UT_S.map g) := by
    intro N N' g; cases hG_UT; rfl
  have hF_UT : F ⋙ UT_S = UT_R ⋙ J.overPullback (Type w) U := rfl
  have hF_map : ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (φ : M₁ ⟶ M₂),
      UT_S.map (F.map φ) = (J.overPullback (Type w) U).map (UT_R.map φ) := by
    intro M₁ M₂ φ; cases hF_UT; rfl
  have UT_R_inj : ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)}
      {φ ψ : M₁ ⟶ M₂}, UT_R.map φ = UT_R.map ψ → φ = ψ := by
    intro M₁ M₂ φ ψ h
    refine SheafOfModules.hom_ext ?_
    ext V x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) V) x
  refine UT_R_inj ?_
  have hL : UT_R.map (f ≫ unitApp M') = UT_R.map f ≫ a.unit.app (UT_R.obj M') :=
    (CategoryTheory.Functor.map_comp UT_R f (unitApp M')).trans
      (congrArg (CategoryTheory.CategoryStruct.comp (UT_R.map f)) (hunit M'))
  have hR : UT_R.map (unitApp M ≫ G.map (F.map f)) =
      a.unit.app (UT_R.obj M) ≫ r.geometric.R.map (UT_S.map (F.map f)) :=
    (CategoryTheory.Functor.map_comp UT_R (unitApp M) (G.map (F.map f))).trans
      ((congrArg (fun t => CategoryTheory.CategoryStruct.comp t
          (UT_R.map (G.map (F.map f)))) (hunit M)).trans
        (congrArg (CategoryTheory.CategoryStruct.comp (a.unit.app (UT_R.obj M)))
          (hG_map (F.map f))))
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [hF_map f]
  exact a.unit.naturality (UT_R.map f)

/-- Counit of the slice module adjunction is natural after forgetting to the geometric counit. -/
private theorem sliceOverDirect_counit_nat
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (counitApp : ∀ N : SheafOfModules.{w} (ringCatSheaf (R.over U)),
      (SheafOfModules.overFunctor (ringCatSheaf R) U).obj
        ((Sheaf.moduleDirectImage r).obj N) ⟶ N)
    (hcounit : ∀ N,
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
          sheafCompose (J.over U) (forget AddCommGrpCat.{w})).map (counitApp N) =
        (r.geometric.adj.ofNatIsoLeft e).counit.app
          ((SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
            sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj N))
    {N N' : SheafOfModules.{w} (ringCatSheaf (R.over U))} (g : N ⟶ N') :
    (SheafOfModules.overFunctor (ringCatSheaf R) U).map
        ((Sheaf.moduleDirectImage r).map g) ≫
      counitApp N' =
      counitApp N ≫ g := by
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  let F : SheafOfModules.{w} (ringCatSheaf R) ⥤
      SheafOfModules.{w} ((ringCatSheaf R).over U) :=
    SheafOfModules.overFunctor (ringCatSheaf R) U
  let G : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤
      SheafOfModules.{w} (ringCatSheaf R) :=
    Sheaf.moduleDirectImage r
  have hG_UT : G ⋙ UT_R = UT_S ⋙ r.geometric.R :=
    CategoryTheory.Sheaf.moduleDirectImage_comp_underlying r
  have hG_map : ∀ {N₁ N₂ : SheafOfModules.{w} (ringCatSheaf (R.over U))} (φ : N₁ ⟶ N₂),
      UT_R.map (G.map φ) = r.geometric.R.map (UT_S.map φ) := by
    intro N₁ N₂ φ; cases hG_UT; rfl
  have hF_UT : F ⋙ UT_S = UT_R ⋙ J.overPullback (Type w) U := rfl
  have hF_map : ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (φ : M₁ ⟶ M₂),
      UT_S.map (F.map φ) = (J.overPullback (Type w) U).map (UT_R.map φ) := by
    intro M₁ M₂ φ; cases hF_UT; rfl
  have UT_S_inj : ∀ {N₁ N₂ : SheafOfModules.{w} (ringCatSheaf (R.over U))}
      {φ ψ : N₁ ⟶ N₂}, UT_S.map φ = UT_S.map ψ → φ = ψ := by
    intro N₁ N₂ φ ψ h
    refine SheafOfModules.hom_ext ?_
    ext V x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) V) x
  refine UT_S_inj ?_
  have hL : UT_S.map (F.map (G.map g) ≫ counitApp N') =
      UT_S.map (F.map (G.map g)) ≫ a.counit.app (UT_S.obj N') :=
    (CategoryTheory.Functor.map_comp UT_S (F.map (G.map g)) (counitApp N')).trans
      (congrArg (CategoryTheory.CategoryStruct.comp (UT_S.map (F.map (G.map g))))
        (hcounit N'))
  have hR : UT_S.map (counitApp N ≫ g) =
      a.counit.app (UT_S.obj N) ≫ UT_S.map g :=
    (CategoryTheory.Functor.map_comp UT_S (counitApp N) g).trans
      (congrArg (fun t => CategoryTheory.CategoryStruct.comp t (UT_S.map g)) (hcounit N))
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [hF_map (G.map g), hG_map g]
  exact a.counit.naturality (UT_S.map g)

/-- Left triangle for the slice module adjunction, after forgetting to the geometric adjunction. -/
private theorem sliceOverDirect_left_tri
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (unitApp : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      M ⟶ (Sheaf.moduleDirectImage r).obj
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M))
    (counitApp : ∀ N : SheafOfModules.{w} (ringCatSheaf (R.over U)),
      (SheafOfModules.overFunctor (ringCatSheaf R) U).obj
        ((Sheaf.moduleDirectImage r).obj N) ⟶ N)
    (hunit : ∀ M,
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map (unitApp M) =
        (r.geometric.adj.ofNatIsoLeft e).unit.app
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M))
    (hcounit : ∀ N,
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
          sheafCompose (J.over U) (forget AddCommGrpCat.{w})).map (counitApp N) =
        (r.geometric.adj.ofNatIsoLeft e).counit.app
          ((SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
            sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj N))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (SheafOfModules.overFunctor (ringCatSheaf R) U).map (unitApp M) ≫
      counitApp ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) =
      𝟙 ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) := by
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  let F : SheafOfModules.{w} (ringCatSheaf R) ⥤
      SheafOfModules.{w} ((ringCatSheaf R).over U) :=
    SheafOfModules.overFunctor (ringCatSheaf R) U
  have hF_UT : F ⋙ UT_S = UT_R ⋙ J.overPullback (Type w) U := rfl
  have hF_map : ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (φ : M₁ ⟶ M₂),
      UT_S.map (F.map φ) = (J.overPullback (Type w) U).map (UT_R.map φ) := by
    intro M₁ M₂ φ; cases hF_UT; rfl
  have hF_obj : ∀ M₁, UT_S.obj (F.obj M₁) =
      (J.overPullback (Type w) U).obj (UT_R.obj M₁) := by
    intro M₁; cases hF_UT; rfl
  have UT_S_inj : ∀ {N₁ N₂ : SheafOfModules.{w} (ringCatSheaf (R.over U))}
      {φ ψ : N₁ ⟶ N₂}, UT_S.map φ = UT_S.map ψ → φ = ψ := by
    intro N₁ N₂ φ ψ h
    refine SheafOfModules.hom_ext ?_
    ext V x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) V) x
  refine UT_S_inj ?_
  cases hF_obj M
  refine (CategoryTheory.Functor.map_comp UT_S (F.map (unitApp M))
      (counitApp (F.obj M))).trans ?_
  rw [hF_map (unitApp M), hunit M, hcounit (F.obj M)]
  refine (a.left_triangle_components (UT_R.obj M)).trans ?_
  exact (CategoryTheory.Functor.map_id UT_S (F.obj M)).symm

/-- Right triangle for the slice module adjunction, after forgetting to the geometric adjunction. -/
private theorem sliceOverDirect_right_tri
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (unitApp : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      M ⟶ (Sheaf.moduleDirectImage r).obj
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M))
    (counitApp : ∀ N : SheafOfModules.{w} (ringCatSheaf (R.over U)),
      (SheafOfModules.overFunctor (ringCatSheaf R) U).obj
        ((Sheaf.moduleDirectImage r).obj N) ⟶ N)
    (hunit : ∀ M,
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map (unitApp M) =
        (r.geometric.adj.ofNatIsoLeft e).unit.app
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M))
    (hcounit : ∀ N,
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
          sheafCompose (J.over U) (forget AddCommGrpCat.{w})).map (counitApp N) =
        (r.geometric.adj.ofNatIsoLeft e).counit.app
          ((SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
            sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj N))
    (N : SheafOfModules.{w} (ringCatSheaf (R.over U))) :
    unitApp ((Sheaf.moduleDirectImage r).obj N) ≫
      (Sheaf.moduleDirectImage r).map (counitApp N) =
      𝟙 ((Sheaf.moduleDirectImage r).obj N) := by
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  let F : SheafOfModules.{w} (ringCatSheaf R) ⥤
      SheafOfModules.{w} ((ringCatSheaf R).over U) :=
    SheafOfModules.overFunctor (ringCatSheaf R) U
  let G : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤
      SheafOfModules.{w} (ringCatSheaf R) :=
    Sheaf.moduleDirectImage r
  have hG_UT : G ⋙ UT_R = UT_S ⋙ r.geometric.R :=
    CategoryTheory.Sheaf.moduleDirectImage_comp_underlying r
  have hG_map : ∀ {N₁ N₂ : SheafOfModules.{w} (ringCatSheaf (R.over U))} (φ : N₁ ⟶ N₂),
      UT_R.map (G.map φ) = r.geometric.R.map (UT_S.map φ) := by
    intro N₁ N₂ φ; cases hG_UT; rfl
  have hG_obj : ∀ N₁, UT_R.obj (G.obj N₁) = r.geometric.R.obj (UT_S.obj N₁) := by
    intro N₁; cases hG_UT; rfl
  have UT_R_inj : ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)}
      {φ ψ : M₁ ⟶ M₂}, UT_R.map φ = UT_R.map ψ → φ = ψ := by
    intro M₁ M₂ φ ψ h
    refine SheafOfModules.hom_ext ?_
    ext V x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) V) x
  refine UT_R_inj ?_
  cases hG_obj N
  refine (CategoryTheory.Functor.map_comp UT_R (unitApp (G.obj N))
      (G.map (counitApp N))).trans ?_
  rw [hunit (G.obj N), hG_map (counitApp N), hcounit N]
  refine (a.right_triangle_components (UT_S.obj N)).trans ?_
  exact (CategoryTheory.Functor.map_id UT_R (G.obj N)).symm

/-- Module restriction to the slice is left adjoint to module direct image along `r`,
with unit and counit that forget to the geometric adjunction transported by `e`. -/
private theorem sliceOverDirectAdjunctionExists
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hstruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    ∃ A : SheafOfModules.overFunctor (ringCatSheaf R) U ⊣ Sheaf.moduleDirectImage r,
      (∀ M : SheafOfModules.{w} (ringCatSheaf R),
        (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map (A.unit.app M) =
          (r.geometric.adj.ofNatIsoLeft e).unit.app
            ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{w})).obj M)) ∧
      (∀ N : SheafOfModules.{w} (ringCatSheaf (R.over U)),
        (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
          sheafCompose (J.over U) (forget AddCommGrpCat.{w})).map (A.counit.app N) =
          (r.geometric.adj.ofNatIsoLeft e).counit.app
            ((SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
              sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj N)) := by
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  let F : SheafOfModules.{w} (ringCatSheaf R) ⥤
      SheafOfModules.{w} ((ringCatSheaf R).over U) :=
    SheafOfModules.overFunctor (ringCatSheaf R) U
  let G : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤
      SheafOfModules.{w} (ringCatSheaf R) :=
    Sheaf.moduleDirectImage r
  have hG_UT : G ⋙ UT_R = UT_S ⋙ r.geometric.R :=
    CategoryTheory.Sheaf.moduleDirectImage_comp_underlying r
  have hG_map : ∀ {N N' : SheafOfModules.{w} (ringCatSheaf (R.over U))} (g : N ⟶ N'),
      UT_R.map (G.map g) = r.geometric.R.map (UT_S.map g) := by
    intro N N' g
    cases hG_UT
    rfl
  have hG_obj : ∀ N, UT_R.obj (G.obj N) = r.geometric.R.obj (UT_S.obj N) := by
    intro N
    cases hG_UT
    rfl
  let unitApp : ∀ M, M ⟶ G.obj (F.obj M) :=
    fun M => Classical.choose (sliceOverDirectImageUnitLift R U r e hstruct M)
  have unitApp_prop : ∀ M,
      UT_R.map (unitApp M) =
        r.geometric.adj.homEquiv _ _
          (e.hom.app (UT_R.obj M)) :=
    fun M => Classical.choose_spec (sliceOverDirectImageUnitLift R U r e hstruct M)
  have unitApp_a : ∀ M, UT_R.map (unitApp M) = a.unit.app (UT_R.obj M) := by
    intro M
    have h1 : a.unit.app (UT_R.obj M) =
        r.geometric.adj.homEquiv _ _ (e.hom.app (UT_R.obj M)) := by
      simp only [a, Adjunction.ofNatIsoLeft_unit, NatTrans.comp_app,
        Functor.whiskerRight_app, Adjunction.homEquiv_unit]
    exact (unitApp_prop M).trans h1.symm
  let counitApp : ∀ N, F.obj (G.obj N) ⟶ N :=
    fun N => Classical.choose (sliceOverDirectImageCounitLift R U r e hstruct N)
  have counitApp_prop : ∀ N,
      UT_S.map (counitApp N) =
        e.inv.app (UT_R.obj (G.obj N)) ≫
          r.geometric.adj.counit.app (UT_S.obj N) :=
    fun N => Classical.choose_spec (sliceOverDirectImageCounitLift R U r e hstruct N)
  have counitApp_a : ∀ N, UT_S.map (counitApp N) = a.counit.app (UT_S.obj N) := by
    intro N
    have h1 : a.counit.app (UT_S.obj N) =
        e.inv.app (r.geometric.R.obj (UT_S.obj N)) ≫
          r.geometric.adj.counit.app (UT_S.obj N) := by
      simp only [a, Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app,
        Functor.whiskerLeft_app]
    refine (counitApp_prop N).trans ?_
    -- Transport e.inv.app along hG_obj.
    cases hG_obj N
    exact h1.symm
  let A : F ⊣ G := Adjunction.mkOfUnitCounit
    { unit :=
        { app := unitApp
          naturality := fun _ _ f =>
            (sliceOverDirect_unit_nat R U r e unitApp unitApp_a f) }
      counit :=
        { app := counitApp
          naturality := fun _ _ g =>
            (sliceOverDirect_counit_nat R U r e counitApp counitApp_a g) }
      left_triangle := by
        ext M : 2
        simp only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerRight_app,
          Functor.whiskerLeft_app, Functor.associator_hom_app, Category.comp_id]
        exact (sliceOverDirect_left_tri R U r e unitApp counitApp unitApp_a counitApp_a M)
      right_triangle := by
        ext N : 2
        simp only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerRight_app,
          Functor.whiskerLeft_app, Functor.associator_inv_app, Category.comp_id]
        exact (sliceOverDirect_right_tri R U r e unitApp counitApp unitApp_a counitApp_a N) }
  refine ⟨A, ?_, ?_⟩
  · intro M
    change UT_R.map (unitApp M) = a.unit.app (UT_R.obj M)
    exact unitApp_a M
  · intro N
    change UT_S.map (counitApp N) = a.counit.app (UT_S.obj N)
    exact counitApp_a N

/-- The inverse of the over-unit comparison iso is the identity (general sites). -/
private theorem sliceOverUnitIso_inv_eq_id
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    (_root_.SheafOfModules.overUnitIso (R := R) U).inv = 𝟙 _ := by
  letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal := inferInstance
  letI : MonoidalCategory (PresheafOfModules ((ringCatSheaf R).over U).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (R.over U)
  letI : (PresheafOfModules.pushforward (F := Over.forget U)
      (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget U)
        (ringCatSheaf R)).inv).Monoidal :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesObjFunctorOppositeRingCatIsSheafRingCatSheafOverOverObjSheafSheafPushforwardContinuousForgetPushforwardInvPushforwardRingIso
      R U
  letI : (PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf R).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal R
  letI : (PresheafOfModules.sheafification
      (𝟙 ((ringCatSheaf R).over U).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal (R.over U)
  have hεR : Functor.LaxMonoidal.ε
        (PresheafOfModules.pushforward (F := Over.forget U)
          (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget U)
            (ringCatSheaf R)).inv) =
      𝟙 (𝟙_ (PresheafOfModules ((ringCatSheaf R).over U).obj)) := by
    ext W
    rfl
  rw [SheafOfModules.overUnitIso_inv_eq]
  erw [Functor.LaxMonoidal.comp_ε]
  erw [TauCeti.SheafOfModules.sheafification_η]
  erw [TauCeti.SheafOfModules.sheafificationUnitIso_hom]
  erw [TauCeti.SheafOfModules.pushforwardSheafificationIso_inv_comp_map_counit
    (Over.forget U) (ringCatSheaf R)
    (SheafOfModules.unit (ringCatSheaf R))]
  erw [hεR]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  have hεη :
      Functor.LaxMonoidal.ε
          (PresheafOfModules.sheafification
            (𝟙 ((ringCatSheaf R).over U).obj)) ≫
        Functor.OplaxMonoidal.η
          (PresheafOfModules.sheafification
            (𝟙 ((ringCatSheaf R).over U).obj)) =
      𝟙 _ :=
    Functor.Monoidal.ε_η _
  erw [TauCeti.SheafOfModules.sheafification_η (R.over U),
    TauCeti.SheafOfModules.sheafificationUnitIso_hom (R.over U)] at hεη
  exact hεη

/-- For the assembled slice adjunction, restriction η is the transpose of direct-image ε. -/
private theorem sliceOverDirectOplax_η
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hstruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (A : SheafOfModules.overFunctor (ringCatSheaf R) U ⊣ Sheaf.moduleDirectImage r)
    (hunit : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map (A.unit.app M) =
        (r.geometric.adj.ofNatIsoLeft e).unit.app
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M)) :
    letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U);
    letI : (Sheaf.moduleDirectImage r).LaxMonoidal :=
      Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r;
    Functor.OplaxMonoidal.η (SheafOfModules.overFunctor (ringCatSheaf R) U) =
      (A.homEquiv _ _).symm (Functor.LaxMonoidal.ε (Sheaf.moduleDirectImage r)) := by
  letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : (Sheaf.moduleDirectImage r).LaxMonoidal :=
    Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r
  letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal := inferInstance
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  let G := Sheaf.moduleDirectImage r
  let η : F.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) ⟶
      𝟙_ (SheafOfModules.{w} (ringCatSheaf (R.over U))) :=
    Functor.OplaxMonoidal.η F
  let ε : 𝟙_ (SheafOfModules.{w} (ringCatSheaf R)) ⟶ G.obj
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf (R.over U)))) :=
    Functor.LaxMonoidal.ε G
  -- η = (A.homEquiv).symm ε  ↔  ε = A.homEquiv η  ↔  A.unit ≫ G.map η = ε.
  rw [Eq.comm]
  refine (A.homEquiv
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf (R.over U))))).symm_apply_eq.mpr ?_
  have htr : A.homEquiv
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (R.over U)))) η =
      A.unit.app (𝟙_ _) ≫ G.map η :=
    Adjunction.homEquiv_unit A _ _ η
  rw [htr]
  -- (1) η = 𝟙 via overUnitIso.inv = id; (2) A.unit at 𝟙 = ε via UT_R.
  have hη_mod : η = 𝟙 (F.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) := by
    have hinv : (_root_.SheafOfModules.overUnitIso (R := R) U).inv = 𝟙 _ :=
      sliceOverUnitIso_inv_eq_id R U
    have hhom : (_root_.SheafOfModules.overUnitIso (R := R) U).hom = η :=
      SheafOfModules.overUnitIso_hom (R := R) U
    have h : (_root_.SheafOfModules.overUnitIso (R := R) U).hom ≫
        (_root_.SheafOfModules.overUnitIso (R := R) U).inv = 𝟙 _ :=
      (_root_.SheafOfModules.overUnitIso (R := R) U).hom_inv_id
    rw [hinv] at h
    have h' : (_root_.SheafOfModules.overUnitIso (R := R) U).hom = 𝟙 _ :=
      (Category.comp_id _).symm.trans h
    exact hhom.symm.trans h'
  have UT_R_inj : ∀ {M M' : SheafOfModules.{w} (ringCatSheaf R)}
      {f g : M ⟶ M'}, UT_R.map f = UT_R.map g → f = g := by
    intro M M' f g h
    refine SheafOfModules.hom_ext ?_
    ext V x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) V) x
  have hunit_ε : A.unit.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) = ε := by
    refine UT_R_inj ?_
    have hL : UT_R.map (A.unit.app (𝟙_ _)) = a.unit.app (UT_R.obj (𝟙_ _)) :=
      hunit (𝟙_ _)
    refine hL.trans ?_
    -- a.unit = geometric.adj.unit ≫ R.map e.hom after ofNatIsoLeft.
    have hunit_a : a.unit.app (UT_R.obj (𝟙_ _)) =
        r.geometric.adj.unit.app (UT_R.obj (𝟙_ _)) ≫
          r.geometric.R.map (e.hom.app (UT_R.obj (𝟙_ _))) := by
      simp only [a, Adjunction.ofNatIsoLeft_unit, NatTrans.comp_app,
        Functor.whiskerRight_app]
    refine hunit_a.symm.trans ?_
    -- UT_R.obj 𝟙_ is the ring as a Type sheaf.
    have hobj : UT_R.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
        (sheafCompose J (forget CommRingCat.{w})).obj R := by
      change (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) = _
      rw [TauCeti.SheafOfModules.tensorUnit_eq]
      rfl
    cases hobj
    -- Both sides equal the Type-level ring map by sliceOverDirectRingMap_app.
    apply InducedCategory.hom_ext
    ext V c
    have hc :
        (r.geometric.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
          r.geometric.R.map
            (e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))).hom.app V c =
          (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              r.geometric).homEquiv R (R.over U)) r.structureMap)).hom.app V) c :=
      (sliceOverDirectRingMap_app R U r e hstruct V c).symm
    refine hc.trans ?_
    -- Goal: ring-map Type section = (UT_R.map ε).hom.app V c.
    -- UT_R.map ε forgets to the Type image of the adjoint ring map (API).
    have hε :
        (UT_R.map ε).hom.app V c =
          (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              r.geometric).homEquiv R (R.over U)) r.structureMap)).hom.app V) c := by
      -- ε = moduleDirectImageLaxMonoidalEpsilon by the LaxMonoidal instance.
      change ((sheafCompose J (forget AddCommGrpCat.{w})).map
          ((SheafOfModules.toSheaf (ringCatSheaf R)).map
            (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon r))).hom.app V c = _
      exact CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon_forget_app r V c
    exact hε.symm
  have hGid : G.map (𝟙 (F.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))))) =
      𝟙 (G.obj (F.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))))) :=
    G.map_id _
  rw [hη_mod]
  exact Eq.symm <|
    (congrArg (CategoryTheory.CategoryStruct.comp (A.unit.app (𝟙_ _))) hGid).trans
      ((Category.comp_id _).trans hunit_ε)

/-- Evaluate the tensor of units followed by the two tensor comparisons on the pairing. -/
private theorem sliceOverDirectOplax_δ_hRHS
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (A : SheafOfModules.overFunctor (ringCatSheaf R) U ⊣ Sheaf.moduleDirectImage r)
    (hunit : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map (A.unit.app M) =
        (r.geometric.adj.ofNatIsoLeft e).unit.app
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M))
    (X Y : SheafOfModules.{w} (ringCatSheaf R)) :
    letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    letI : (Sheaf.moduleDirectImage r).LaxMonoidal :=
      Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r
    let F := SheafOfModules.overFunctor (ringCatSheaf R) U
    let G := Sheaf.moduleDirectImage r
    let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    let a := r.geometric.adj.ofNatIsoLeft e
    letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
    letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
    letI : PreservesLimitsOfSize.{0, 0} r.geometric.R :=
      r.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts r.geometric.R := inferInstance
    letI : r.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R X Y
    let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap (R.over U) (F.obj X) (F.obj Y)
    let μG := Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y)
    let μF := Functor.LaxMonoidal.μ F X Y
    let k := (A.unit.app X ⊗ₘ A.unit.app Y) ≫ μG
    let μR := Functor.LaxMonoidal.μ r.geometric.R (UT_S.obj (F.obj X)) (UT_S.obj (F.obj Y))
    bR ≫ UT_R.map (k ≫ G.map μF) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        μR ≫ r.geometric.R.map (bS ≫ UT_S.map μF) := by
  letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : (Sheaf.moduleDirectImage r).LaxMonoidal :=
    Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  let G := Sheaf.moduleDirectImage r
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
  letI : PreservesLimitsOfSize.{0, 0} r.geometric.R :=
    r.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts r.geometric.R := inferInstance
  letI : r.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R X Y
  let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap (R.over U) (F.obj X) (F.obj Y)
  let μG := Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y)
  let μF := Functor.LaxMonoidal.μ F X Y
  let uX := A.unit.app X
  let uY := A.unit.app Y
  let Mu := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalMu r (F.obj X) (F.obj Y)
  let k := (uX ⊗ₘ uY) ≫ μG
  have hG_UT : G ⋙ UT_R = UT_S ⋙ r.geometric.R :=
    CategoryTheory.Sheaf.moduleDirectImage_comp_underlying r
  have hG_map : ∀ {N N' : SheafOfModules.{w} (ringCatSheaf (R.over U))} (g : N ⟶ N'),
      UT_R.map (G.map g) = r.geometric.R.map (UT_S.map g) := by
    intro N N' g; cases hG_UT; rfl
  have hk : k = (uX ⊗ₘ uY) ≫ Mu := rfl
  let μR := Functor.LaxMonoidal.μ r.geometric.R (UT_S.obj (F.obj X)) (UT_S.obj (F.obj Y))
  let bilG := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R
    (G.obj (F.obj X)) (G.obj (F.obj Y))
  have hnatUY :
      bR ≫ UT_R.map (uX ⊗ₘ uY) =
        (UT_R.map uX ⊗ₘ UT_R.map uY) ≫ bilG :=
    CategoryTheory.Sheaf.bilinearSheafMap_naturality R uX uY
  -- Parenthesize so `bilG ≫ UT_R.map Mu` is a contiguous subterm for hstep2.
  have hstep1 :
      bR ≫ UT_R.map k =
        (UT_R.map uX ⊗ₘ UT_R.map uY) ≫ (bilG ≫ UT_R.map Mu) := by
    rw [hk, UT_R.map_comp]
    -- Avoid rw under ≫: use congrArg so hnatUY applies to the contiguous prefix.
    exact (congrArg (· ≫ UT_R.map Mu) hnatUY).trans (Category.assoc _ _ _)
  have hstep2 : bilG ≫ UT_R.map Mu = μR ≫ r.geometric.R.map bS :=
    CategoryTheory.Sheaf.RingedToposMorphism.bilinearSheafMap_comp_directImageMu R (R.over U) r
      (F.obj X) (F.obj Y)
  have huX : UT_R.map uX = a.unit.app (UT_R.obj X) := hunit X
  have huY : UT_R.map uY = a.unit.app (UT_R.obj Y) := hunit Y
  have hGμF : UT_R.map (G.map μF) = r.geometric.R.map (UT_S.map μF) := hG_map μF
  change bR ≫ UT_R.map (k ≫ G.map μF) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        μR ≫ r.geometric.R.map (bS ≫ UT_S.map μF)
  -- (bR ≫ map (k ≫ Gμ)) = (bR ≫ map k) ≫ map Gμ
  have hmap := UT_R.map_comp k (G.map μF)
  -- Use congrArg so hstep1/hstep2 hit contiguous prefixes.
  have H1 : bR ≫ UT_R.map (k ≫ G.map μF) =
      ((UT_R.map uX ⊗ₘ UT_R.map uY) ≫ (bilG ≫ UT_R.map Mu)) ≫ UT_R.map (G.map μF) :=
    (congrArg (bR ≫ ·) hmap).trans (congrArg (· ≫ UT_R.map (G.map μF)) hstep1)
  have H2 : ((UT_R.map uX ⊗ₘ UT_R.map uY) ≫ (bilG ≫ UT_R.map Mu)) ≫ UT_R.map (G.map μF) =
      ((UT_R.map uX ⊗ₘ UT_R.map uY) ≫ (μR ≫ r.geometric.R.map bS)) ≫ UT_R.map (G.map μF) :=
    congrArg (fun t => ((UT_R.map uX ⊗ₘ UT_R.map uY) ≫ t) ≫ UT_R.map (G.map μF)) hstep2
  have H3 : ((UT_R.map uX ⊗ₘ UT_R.map uY) ≫ (μR ≫ r.geometric.R.map bS)) ≫
        UT_R.map (G.map μF) =
      (UT_R.map uX ⊗ₘ UT_R.map uY) ≫ μR ≫ r.geometric.R.map (bS ≫ UT_S.map μF) := by
    rw [Category.assoc (UT_R.map uX ⊗ₘ UT_R.map uY)
        (μR ≫ r.geometric.R.map bS) (UT_R.map (G.map μF))]
    -- Goal: (u⊗u) ≫ ((μR ≫ R.map bS) ≫ Gμ) = (u⊗u) ≫ μR ≫ R.map (bS ≫ ...)
    refine congrArg ((UT_R.map uX ⊗ₘ UT_R.map uY) ≫ ·) ?_
    -- (μR ≫ R.map bS) ≫ Gμ = μR ≫ R.map bS ≫ Gμ = μR ≫ R.map (bS ≫ UT_S.map μF)
    refine (Category.assoc μR (r.geometric.R.map bS) (UT_R.map (G.map μF))).trans ?_
    -- After assoc: μR ≫ (R.map bS ≫ UT_R.map Gμ). Replace Gμ, then map_comp inside.
    rw [hGμF]
    exact congrArg (μR ≫ ·) (r.geometric.R.map_comp bS (UT_S.map μF)).symm
  have H4 : (UT_R.map uX ⊗ₘ UT_R.map uY) ≫ μR ≫ r.geometric.R.map (bS ≫ UT_S.map μF) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫ μR ≫
        r.geometric.R.map (bS ≫ UT_S.map μF) :=
    congrArg (fun t => t ≫ μR ≫ r.geometric.R.map (bS ≫ UT_S.map μF))
      (congrArg₂ (· ⊗ₘ ·) huX huY)
  exact H1.trans (H2.trans (H3.trans H4))

/-- Evaluate the unit at a tensor product by naturality of the geometric unit. -/
private theorem sliceOverDirectOplax_δ_hLHS
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (A : SheafOfModules.overFunctor (ringCatSheaf R) U ⊣ Sheaf.moduleDirectImage r)
    (hunit : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map (A.unit.app M) =
        (r.geometric.adj.ofNatIsoLeft e).unit.app
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M))
    (X Y : SheafOfModules.{w} (ringCatSheaf R)) :
    letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    let F := SheafOfModules.overFunctor (ringCatSheaf R) U
    let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    let a := r.geometric.adj.ofNatIsoLeft e
    letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
    letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
    letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
    letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
    letI : PreservesLimitsOfSize.{0, 0} r.geometric.R :=
      r.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts r.geometric.R := inferInstance
    letI hPmono : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (J.overPullback (Type w) U) :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : r.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R X Y
    let μR := Functor.LaxMonoidal.μ r.geometric.R (UT_S.obj (F.obj X)) (UT_S.obj (F.obj Y))
    let μP := @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hPmono.toLaxMonoidal
      (UT_R.obj X) (UT_R.obj Y)
    bR ≫ UT_R.map (A.unit.app (X ⊗ Y)) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        μR ≫ r.geometric.R.map (μP ≫ (J.overPullback (Type w) U).map bR) := by
  letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let a := r.geometric.adj.ofNatIsoLeft e
  letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
  letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
  letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
  letI : PreservesLimitsOfSize.{0, 0} r.geometric.R :=
    r.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts r.geometric.R := inferInstance
  letI hPmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (J.overPullback (Type w) U) :=
    Functor.Monoidal.ofChosenFiniteProducts _
  letI : r.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R X Y
  let μR := Functor.LaxMonoidal.μ r.geometric.R (UT_S.obj (F.obj X)) (UT_S.obj (F.obj Y))
  let μP := @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hPmono.toLaxMonoidal
    (UT_R.obj X) (UT_R.obj Y)
  -- Cartesian mate at UT X, UT Y (same as in δ).
  have hType :
      a.unit.app (UT_R.obj X ⊗ UT_R.obj Y) ≫
        r.geometric.R.map (inv μP) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        Functor.LaxMonoidal.μ r.geometric.R
          ((J.overPullback (Type w) U).obj (UT_R.obj X))
          ((J.overPullback (Type w) U).obj (UT_R.obj Y)) :=
    by
      letI hRmono : @Functor.Monoidal (Sheaf (J.over U) (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
          (Sheaf J (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
          r.geometric.R :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := hPmono
      letI := hRmono
      exact CategoryTheory.Sheaf.adj_unit_comp_inv_μ a (UT_R.obj X) (UT_R.obj Y)
  have hunitXY : UT_R.map (A.unit.app (X ⊗ Y)) = a.unit.app (UT_R.obj (X ⊗ Y)) :=
    hunit (X ⊗ Y)
  -- Unit naturality: (1).map bR ≫ unit = unit ≫ (P ⋙ R).map bR.
  have hnat :
      bR ≫ a.unit.app (UT_R.obj (X ⊗ Y)) =
        a.unit.app (UT_R.obj X ⊗ UT_R.obj Y) ≫
          r.geometric.R.map ((J.overPullback (Type w) U).map bR) := by
    have h := a.unit.naturality bR
    -- h: (1).map bR ≫ unit.app(cod) = unit.app(dom) ≫ (P ⋙ R).map bR
    calc bR ≫ a.unit.app (UT_R.obj (X ⊗ Y))
        = (𝟭 _).map bR ≫ a.unit.app (UT_R.obj (X ⊗ Y)) := by rw [Functor.id_map]
      _ = a.unit.app (UT_R.obj X ⊗ UT_R.obj Y) ≫
            (J.overPullback (Type w) U ⋙ r.geometric.R).map bR := h
      _ = a.unit.app (UT_R.obj X ⊗ UT_R.obj Y) ≫
            r.geometric.R.map ((J.overPullback (Type w) U).map bR) := by
          rw [Functor.comp_map]
  -- Cancel inv μ_P from hType.
  have hType' :
      a.unit.app (UT_R.obj X ⊗ UT_R.obj Y) =
        (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
          Functor.LaxMonoidal.μ r.geometric.R
            ((J.overPullback (Type w) U).obj (UT_R.obj X))
            ((J.overPullback (Type w) U).obj (UT_R.obj Y)) ≫
          r.geometric.R.map μP := by
    have h := congrArg (fun t => t ≫ r.geometric.R.map μP) hType
    -- unit ≫ R.map (inv μP) ≫ R.map μP = ((unit⊗unit) ≫ μ_R_P) ≫ R.map μP
    simp only [Category.assoc, ← r.geometric.R.map_comp, IsIso.inv_hom_id,
      r.geometric.R.map_id, Category.comp_id] at h
    -- h: unit ≫ 𝟙 = (unit⊗unit) ≫ μ_R_P ≫ R.map μP
    rw [← Category.comp_id (a.unit.app (UT_R.obj X ⊗ UT_R.obj Y))]
    exact h
  -- Align P.obj (UT_R _) with UT_S.obj (F _) definitionally in μR slots.
  change bR ≫ UT_R.map (A.unit.app (X ⊗ Y)) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        Functor.LaxMonoidal.μ r.geometric.R
          ((J.overPullback (Type w) U).obj (UT_R.obj X))
          ((J.overPullback (Type w) U).obj (UT_R.obj Y)) ≫
        r.geometric.R.map (μP ≫ (J.overPullback (Type w) U).map bR)
  rw [hunitXY]
  -- bR ≫ unit.app(X⊗Y) = unit.app(X⊗Y type) ≫ R.map (P.map bR)  [hnat]
  --   = ((unit⊗unit) ≫ μ_R_P ≫ R.map μP) ≫ R.map (P.map bR)  [hType']
  --   = (unit⊗unit) ≫ μ_R_P ≫ R.map (μP ≫ P.map bR)
  have H1 : bR ≫ a.unit.app (UT_R.obj (X ⊗ Y)) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        Functor.LaxMonoidal.μ r.geometric.R
          ((J.overPullback (Type w) U).obj (UT_R.obj X))
          ((J.overPullback (Type w) U).obj (UT_R.obj Y)) ≫
        r.geometric.R.map μP ≫
          r.geometric.R.map ((J.overPullback (Type w) U).map bR) := by
    rw [hnat, hType', Category.assoc, Category.assoc]
  have H2 :
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        Functor.LaxMonoidal.μ r.geometric.R
          ((J.overPullback (Type w) U).obj (UT_R.obj X))
          ((J.overPullback (Type w) U).obj (UT_R.obj Y)) ≫
        r.geometric.R.map μP ≫
          r.geometric.R.map ((J.overPullback (Type w) U).map bR) =
      (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        Functor.LaxMonoidal.μ r.geometric.R
          ((J.overPullback (Type w) U).obj (UT_R.obj X))
          ((J.overPullback (Type w) U).obj (UT_R.obj Y)) ≫
        r.geometric.R.map (μP ≫ (J.overPullback (Type w) U).map bR) := by
    refine congrArg (fun t => (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
        Functor.LaxMonoidal.μ r.geometric.R
          ((J.overPullback (Type w) U).obj (UT_R.obj X))
          ((J.overPullback (Type w) U).obj (UT_R.obj Y)) ≫ t) ?_
    exact (r.geometric.R.map_comp μP ((J.overPullback (Type w) U).map bR)).symm
  exact H1.trans H2

/-- On sections the bilinear pairing is the tensor comparison of the forgetful functor
applied to a pure tensor. -/
private theorem slicePairing_app
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (X Y : SheafOfModules.{w} (ringCatSheaf R))
    (V : Cᵒᵖ) (m : X.val.obj V) (n : Y.val.obj V) :
    (Sheaf.moduleTensorBilinearSheafMap R X Y).hom.app V (m, n) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) X Y).app V
        (m ⊗ₜ[↑(R.obj.obj V)] n) := by
  refine (Sheaf.moduleTensorBilinearSheafMap_app_tmul R X Y V m n).trans ?_
  rw [TauCeti.SheafOfModules.forget_μ,
    TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
  rfl

/-- Restriction to the slice preserves the bilinear pairing. -/
private theorem sliceOverDirectOplax_δ_hcomp
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (X Y : SheafOfModules.{w} (ringCatSheaf R)) :
    letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    let F := SheafOfModules.overFunctor (ringCatSheaf R) U
    let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
    letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
    letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
    letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
    letI hPmono : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (J.overPullback (Type w) U) :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R X Y
    let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap (R.over U) (F.obj X) (F.obj Y)
    let μF := Functor.LaxMonoidal.μ F X Y
    let μP := @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hPmono.toLaxMonoidal
      (UT_R.obj X) (UT_R.obj Y)
    μP ≫ (J.overPullback (Type w) U).map bR = bS ≫ UT_S.map μF := by
  letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
    SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
  letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
  letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
  letI hPmono : @Functor.Monoidal (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (Sheaf (J.over U) (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
      (J.overPullback (Type w) U) :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R X Y
  let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap (R.over U) (F.obj X) (F.obj Y)
  let μF := Functor.LaxMonoidal.μ F X Y
  let μP := @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hPmono.toLaxMonoidal
    (UT_R.obj X) (UT_R.obj Y)
  let P := J.overPullback (Type w) U
  let M := UT_R.obj X
  let N := UT_R.obj Y
  have hμ : μP = 𝟙 (P.obj M ⊗ P.obj N) := by
    refine CartesianMonoidalCategory.hom_ext (X := P.obj M) (Y := P.obj N)
      μP (𝟙 _) ?_ ?_
    · rw [Category.id_comp]
      exact Functor.Monoidal.μ_fst P M N
    · rw [Category.id_comp]
      exact Functor.Monoidal.μ_snd P M N
  have hc : μP ≫ P.map bR = P.map bR :=
    (congrArg (fun t : P.obj M ⊗ P.obj N ⟶ P.obj (M ⊗ N) => t ≫ P.map bR) hμ).trans
      (Category.id_comp (P.map bR))
  refine hc.trans ?_
  apply Sheaf.hom_ext
  ext V p
  rcases p with ⟨m, n⟩
  let W := (Over.forget U).op.obj V
  have hbase := slicePairing_app R X Y W m n
  have hslice := slicePairing_app (R.over U) (X.over U) (Y.over U) V m n
  have hres := SheafOfModules.overFunctor_μ_app_tmul R U X Y V m n
  exact hbase.trans (hres.symm.trans (congrArg (μF.val.app V) hslice.symm))

/-- For the assembled slice adjunction, restriction δ is the transpose of the
tensor of units followed by direct-image μ. -/
private theorem sliceOverDirectOplax_δ
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (A : SheafOfModules.overFunctor (ringCatSheaf R) U ⊣ Sheaf.moduleDirectImage r)
    (hunit : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map (A.unit.app M) =
        (r.geometric.adj.ofNatIsoLeft e).unit.app
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).obj M))
    (X Y : SheafOfModules.{w} (ringCatSheaf R)) :
    letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U);
    letI : (Sheaf.moduleDirectImage r).LaxMonoidal :=
      Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r;
    Functor.OplaxMonoidal.δ (SheafOfModules.overFunctor (ringCatSheaf R) U) X Y =
      (A.homEquiv _ _).symm
        ((A.unit.app X ⊗ₘ A.unit.app Y) ≫
          Functor.LaxMonoidal.μ (Sheaf.moduleDirectImage r)
            ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj X)
            ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj Y)) := by
  letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : (Sheaf.moduleDirectImage r).LaxMonoidal :=
    Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r
  letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal := inferInstance
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  let G := Sheaf.moduleDirectImage r
  let δXY : F.obj (X ⊗ Y) ⟶ F.obj X ⊗ F.obj Y := Functor.OplaxMonoidal.δ F X Y
  let μG : G.obj (F.obj X) ⊗ G.obj (F.obj Y) ⟶ G.obj (F.obj X ⊗ F.obj Y) :=
    Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y)
  let μF : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) := Functor.LaxMonoidal.μ F X Y
  -- δ = (A.homEquiv).symm ((unit⊗unit) ≫ μ_G)  ↔  unit_(X⊗Y) ≫ G.map δ = (unit⊗unit) ≫ μ_G
  rw [Eq.comm]
  refine (A.homEquiv (X ⊗ Y) (F.obj X ⊗ F.obj Y)).symm_apply_eq.mpr ?_
  have htr : A.homEquiv (X ⊗ Y) (F.obj X ⊗ F.obj Y) δXY =
      A.unit.app (X ⊗ Y) ≫ G.map δXY :=
    Adjunction.homEquiv_unit A (X ⊗ Y) (F.obj X ⊗ F.obj Y) δXY
  rw [htr]
  -- Equivalent form: unit_(X⊗Y) = (unit⊗unit) ≫ μ_G ≫ G.map μ_F
  have hμδ : μF ≫ δXY = 𝟙 (F.obj X ⊗ F.obj Y) := Functor.Monoidal.μ_δ F X Y
  have hgoal' : A.unit.app (X ⊗ Y) =
      (A.unit.app X ⊗ₘ A.unit.app Y) ≫ μG ≫ G.map μF := by
    let UT_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let UT_S : SheafOfModules.{w} (ringCatSheaf (R.over U)) ⥤ Sheaf (J.over U) (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})
    letI : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
    letI : CartesianMonoidalCategory (Sheaf (J.over U) (Type w)) := inferInstance
    letI : PreservesFiniteLimits (J.overPullback (Type w) U) := inferInstance
    letI : PreservesFiniteProducts (J.overPullback (Type w) U) := inferInstance
    letI : PreservesLimitsOfSize.{0, 0} r.geometric.R :=
      r.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts r.geometric.R := inferInstance
    letI hPmono : @Functor.Monoidal (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (Sheaf (J.over U) (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        (J.overPullback (Type w) U) :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : r.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let bR := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R X Y
    let bS := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap (R.over U) (F.obj X) (F.obj Y)
    let k : X ⊗ Y ⟶ G.obj (F.obj X ⊗ F.obj Y) :=
      (A.unit.app X ⊗ₘ A.unit.app Y) ≫ μG
    let μR := Functor.LaxMonoidal.μ r.geometric.R (UT_S.obj (F.obj X)) (UT_S.obj (F.obj Y))
    let μP := @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ hPmono.toLaxMonoidal
      (UT_R.obj X) (UT_R.obj Y)
    have hLHS := sliceOverDirectOplax_δ_hLHS R U r e A hunit X Y
    have hRHS := sliceOverDirectOplax_δ_hRHS R U r e A hunit X Y
    have hcomp := sliceOverDirectOplax_δ_hcomp R U X Y
    have hbridge : bR ≫ UT_R.map (A.unit.app (X ⊗ Y)) =
        bR ≫ UT_R.map (k ≫ G.map μF) := by
      let a := r.geometric.adj.ofNatIsoLeft e
      refine hLHS.trans (Eq.trans ?_ hRHS.symm)
      exact congrArg
        (fun t => (a.unit.app (UT_R.obj X) ⊗ₘ a.unit.app (UT_R.obj Y)) ≫
          μR ≫ r.geometric.R.map t)
        hcomp
    -- k ≫ G.map μF unfolds to (unit⊗unit) ≫ μG ≫ G.map μF.
    have hk : k ≫ G.map μF =
        (A.unit.app X ⊗ₘ A.unit.app Y) ≫ μG ≫ G.map μF := by
      dsimp [k]; exact Category.assoc _ _ _
    rw [← hk]
    exact CategoryTheory.Sheaf.moduleTensorPairingHomInjective R hbridge
  have hGμδ : G.map μF ≫ G.map δXY = 𝟙 (G.obj (F.obj X ⊗ F.obj Y)) :=
    (G.map_comp μF δXY).symm.trans ((congrArg G.map hμδ).trans (G.map_id _))
  have hreassoc :
      ((A.unit.app X ⊗ₘ A.unit.app Y) ≫ μG ≫ G.map μF) ≫ G.map δXY =
        (A.unit.app X ⊗ₘ A.unit.app Y) ≫ μG := by
    simp only [Category.assoc, hGμδ, Category.comp_id]
  exact Eq.symm <| (congrArg (fun t => t ≫ G.map δXY) hgoal').trans hreassoc

/-- For the canonical ringed slice projection, identified by its geometric inverse
image and structure map, module pullback is monoidally isomorphic to ordinary
restriction of sheaves of modules to the slice site. -/
@[blueprint "slice_projection_module_pullback_monoidal_iso"]
theorem sliceProjectionModulePullback_monoidalIso
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hstruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U);
    ∃ b : Sheaf.modulePullback R (R.over U) r ≅
        SheafOfModules.overFunctor (ringCatSheaf R) U,
      @NatTrans.IsMonoidal _ _ _ _ _ _
        (Sheaf.modulePullback R (R.over U) r)
        (SheafOfModules.overFunctor (ringCatSheaf R) U) b.hom
        (Sheaf.modulePullbackMonoidal R (R.over U) r).toLaxMonoidal
        (inferInstance : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal).toLaxMonoidal := by
  letI : MonoidalCategory (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : (Sheaf.modulePullback R (R.over U) r).Monoidal :=
    Sheaf.modulePullbackMonoidal R (R.over U) r
  letI : (Sheaf.moduleDirectImage r).LaxMonoidal :=
    Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r
  letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal := inferInstance
  let adj1 := Sheaf.modulePullbackDirectImageAdjunction R (R.over U) r
  obtain ⟨adj', hunit, _hcounit⟩ := sliceOverDirectAdjunctionExists R U r e hstruct
  have hηover :
      Functor.OplaxMonoidal.η (SheafOfModules.overFunctor (ringCatSheaf R) U) =
        (adj'.homEquiv _ _).symm (Functor.LaxMonoidal.ε (Sheaf.moduleDirectImage r)) :=
    sliceOverDirectOplax_η R U r e hstruct adj' hunit
  have hδover : ∀ X Y : SheafOfModules.{w} (ringCatSheaf R),
      Functor.OplaxMonoidal.δ (SheafOfModules.overFunctor (ringCatSheaf R) U) X Y =
        (adj'.homEquiv _ _).symm
          ((adj'.unit.app X ⊗ₘ adj'.unit.app Y) ≫
            Functor.LaxMonoidal.μ (Sheaf.moduleDirectImage r)
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj X)
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj Y)) :=
    fun X Y => sliceOverDirectOplax_δ R U r e adj' hunit X Y
  refine ⟨Adjunction.leftAdjointUniq adj1 adj', ?_⟩
  refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ _
    (Sheaf.modulePullbackMonoidal R (R.over U) r).toLaxMonoidal
    (inferInstance : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal).toLaxMonoidal ?_ ?_
  · refine @Adjunction.conjugateIso_ε_of_right_ε _ _ _ _ _ _ _ _ _ _ adj1 adj'
      (Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r)
      (Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r)
      (Sheaf.modulePullbackMonoidal R (R.over U) r)
      (inferInstance : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal)
      rfl ?_ (Iso.refl _) (by simp)
    exact hηover
  · intro X Y
    refine @Adjunction.conjugateIso_μ_of_right_μ _ _ _ _ _ _ _ _ _ _ adj1 adj'
      (Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r)
      (Sheaf.moduleDirectImageLaxMonoidal R (R.over U) r)
      (Sheaf.modulePullbackMonoidal R (R.over U) r)
      (inferInstance : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal)
      (fun _ _ => rfl) ?_ (Iso.refl _) (fun _ _ => by simp) X Y
    intro X' Y'
    exact hδover X' Y'

end HodgeAtoms.Stack
