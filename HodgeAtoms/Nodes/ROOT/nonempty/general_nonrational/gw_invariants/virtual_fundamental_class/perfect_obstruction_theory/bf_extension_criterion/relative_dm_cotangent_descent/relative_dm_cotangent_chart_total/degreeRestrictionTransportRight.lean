module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionTransportCounit
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EquivariantQuasicoherentPullback.Reindexing
import StacksFrontier.CategoryTheory.Sites.Simplicial.AbelianTransitionCocycle

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
universe u
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
local instance (priority := high) instBraidedSheafTypeRight
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C} :
    BraidedCategory (Sheaf J (Type (u + 1))) :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- The three right-hand transport comparisons forget to identity maps. -/
theorem transportAlphaCR_rightMaps
    {CY CX DX : Type (u + 1)} [SmallCategory CY] [SmallCategory CX] [SmallCategory DX]
    {JY : GrothendieckTopology CY} {JX : GrothendieckTopology CX} {KX : GrothendieckTopology DX}
    (g : GeometricMorphism JY JX) (FX : DX ⥤ CX) [FX.IsContinuous KX JX]
    [PreservesFiniteProducts (FX.sheafPushforwardContinuous (Type (u + 1)) KX JX)]
    (A : Sheaf JY CommRingCat.{u + 1}) :
    let resX := FX.sheafPushforwardContinuous (Type (u + 1)) KX JX
    letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
    letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
    letI : resX.Braided := Functor.Braided.ofChosenFiniteProducts resX
    let EJY := Sheaf.sheafCommRingEquivCommRingObj JY
    let EJ := Sheaf.sheafCommRingEquivCommRingObj JX
    let EK := Sheaf.sheafCommRingEquivCommRingObj KX
    let T := finiteProductCommRingObjectTransport.1
    let r₀ := EJY.functor.obj A
    let rX := (T _ _ g.L).1.obj r₀
    let c2 := finiteProductCommRingObjectTransport.2.2.1
      (Sheaf JY (Type (u + 1))) (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))) g.L resX
    let fK := sheafCompose KX (forget CommRingCat.{u + 1})
    let e5 := EK.inverse.mapIso (c2.app r₀)
    let e6 := EK.inverse.mapIso ((T _ _ resX).1.mapIso (EJ.counitIso.symm.app rX))
    let e7 := transportAlongPushforwardIso (J := KX) FX ((Sheaf.ringedInverseImage g).obj A)
    (fK.map e5.hom = 𝟙 _) ∧ (fK.map e6.hom = 𝟙 _) ∧ (fK.map e7.hom = 𝟙 _) := by
  let resX := FX.sheafPushforwardContinuous (Type (u + 1)) KX JX
  letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  letI : resX.Braided := Functor.Braided.ofChosenFiniteProducts resX
  let EJY := Sheaf.sheafCommRingEquivCommRingObj JY
  let EJ := Sheaf.sheafCommRingEquivCommRingObj JX
  let EK := Sheaf.sheafCommRingEquivCommRingObj KX
  let T := finiteProductCommRingObjectTransport.1
  let r₀ := EJY.functor.obj A
  let rX := (T _ _ g.L).1.obj r₀
  let c2 := finiteProductCommRingObjectTransport.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))) g.L resX
  let fK := sheafCompose KX (forget CommRingCat.{u + 1})
  let e5 := EK.inverse.mapIso (c2.app r₀)
  let e6 := EK.inverse.mapIso ((T _ _ resX).1.mapIso (EJ.counitIso.symm.app rX))
  let e7 := transportAlongPushforwardIso (J := KX) FX ((Sheaf.ringedInverseImage g).obj A)
  have h5 : fK.map e5.hom = 𝟙 _ := by
    apply Sheaf.hom_ext
    ext W x
    rfl
  have h6 : fK.map e6.hom = 𝟙 _ := ringTransport_counit_inv_forget_id resX rX
  have h7 : fK.map e7.hom = 𝟙 _ :=
    transportAlongPushforwardIso_hom_forget FX ((Sheaf.ringedInverseImage g).obj A)
  exact ⟨h5, h6, h7⟩

private lemma id_three {C : Type*} [Category C] (X : C) :
    𝟙 X ≫ (𝟙 X ≫ 𝟙 X) = 𝟙 X := by simp only [Category.id_comp]

/-- The composite of the three right transport maps forgets to the identity. -/
theorem transportAlphaCR_rightComp
    {CY CX DX : Type (u + 1)} [SmallCategory CY] [SmallCategory CX] [SmallCategory DX]
    {JY : GrothendieckTopology CY} {JX : GrothendieckTopology CX} {KX : GrothendieckTopology DX}
    (g : GeometricMorphism JY JX) (FX : DX ⥤ CX) [FX.IsContinuous KX JX]
    [PreservesFiniteProducts (FX.sheafPushforwardContinuous (Type (u + 1)) KX JX)]
    (A : Sheaf JY CommRingCat.{u + 1}) :
    let resX := FX.sheafPushforwardContinuous (Type (u + 1)) KX JX
    letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
    letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
    letI : resX.Braided := Functor.Braided.ofChosenFiniteProducts resX
    let EJY := Sheaf.sheafCommRingEquivCommRingObj JY
    let EJ := Sheaf.sheafCommRingEquivCommRingObj JX
    let EK := Sheaf.sheafCommRingEquivCommRingObj KX
    let T := finiteProductCommRingObjectTransport.1
    let r₀ := EJY.functor.obj A
    let rX := (T _ _ g.L).1.obj r₀
    let c2 := finiteProductCommRingObjectTransport.2.2.1
      (Sheaf JY (Type (u + 1))) (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))) g.L resX
    let fK := sheafCompose KX (forget CommRingCat.{u + 1})
    let e5 := EK.inverse.mapIso (c2.app r₀)
    let e6 := EK.inverse.mapIso ((T _ _ resX).1.mapIso (EJ.counitIso.symm.app rX))
    let e7 := transportAlongPushforwardIso (J := KX) FX ((Sheaf.ringedInverseImage g).obj A)
    fK.map (e5.hom ≫ e6.hom ≫ e7.hom) = 𝟙 _ := by
  let resX := FX.sheafPushforwardContinuous (Type (u + 1)) KX JX
  letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  letI : resX.Braided := Functor.Braided.ofChosenFiniteProducts resX
  let EJY := Sheaf.sheafCommRingEquivCommRingObj JY
  let EJ := Sheaf.sheafCommRingEquivCommRingObj JX
  let EK := Sheaf.sheafCommRingEquivCommRingObj KX
  let T := finiteProductCommRingObjectTransport.1
  let r₀ := EJY.functor.obj A
  let rX := (T _ _ g.L).1.obj r₀
  let c2 := finiteProductCommRingObjectTransport.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))) g.L resX
  let fK := sheafCompose KX (forget CommRingCat.{u + 1})
  let e5 := EK.inverse.mapIso (c2.app r₀)
  let e6 := EK.inverse.mapIso ((T _ _ resX).1.mapIso (EJ.counitIso.symm.app rX))
  let e7 := transportAlongPushforwardIso (J := KX) FX ((Sheaf.ringedInverseImage g).obj A)
  have hh := transportAlphaCR_rightMaps (JY := JY) (JX := JX) (KX := KX) g FX A
  obtain ⟨h5, h6, h7⟩ := hh
  let U := (g.L ⋙ resX).obj ((sheafCompose JY (forget CommRingCat.{u + 1})).obj A)
  change fK.map e5.hom = 𝟙 U at h5
  change fK.map e6.hom = 𝟙 U at h6
  change fK.map e7.hom = 𝟙 U at h7
  change fK.map (e5.hom ≫ e6.hom ≫ e7.hom) = 𝟙 U
  have hcomp := Stacks.CategoryTheory.Functor.map_comp₃ fK e5.hom e6.hom e7.hom
  have hvals := Stacks.CategoryTheory.comp₃_congr h5 h6 h7
  exact hcomp.trans (hvals.trans (id_three _))

end HodgeAtoms.Stack
