module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedComp_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_ring_map_app
import Mathlib.CategoryTheory.Sites.Continuous

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The lifted Zariski ringed-topos morphism of a composite scheme morphism is
isomorphic to the composite of the lifted Zariski ringed-topos morphisms of the
factors, in the order of composition. -/
@[blueprint "zariski_lifted_ringed_topos_morphism_comp_iso"]
theorem zariskiLiftedRingedToposMorphism_comp_iso_nonempty
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    Nonempty (RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f))) := by
  -- Section formula for the transpose of a lifted Zariski morphism.
  have hTsec : ∀ {X S : Scheme.{u}} (h : X ⟶ S),
      let JS := AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology S)
      let JX := AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)
      let : @BraidedCategory (Sheaf JS (Type (u + 1))) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let : @BraidedCategory (Sheaf JX (Type (u + 1))) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let US := (sheafCommRingEquivCommRingObj JS).functor ⋙
        CommRingObjCat.forget (Sheaf JS (Type (u + 1)))
      let UX := (sheafCommRingEquivCommRingObj JX).functor ⋙
        CommRingObjCat.forget (Sheaf JX (Type (u + 1)))
      ∀ (V : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
        (s : (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).obj.obj V),
        ((zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric.adj.homEquiv
          (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
          (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          ((RingedToposMorphism.underlyingInverseImageIdentification
              (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric).hom.app
              (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
            UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} h).structureMap)).hom.app V s =
          ULift.up ((h.toLRSHom.c.app
            (Opposite.op (AsSmall.down.obj V.unop))).hom s.down) := by
    intro X S h JS JX _ _ US UX V s
    have hagree := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement
      (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} h).structureMap
    have hDinv : (RingedToposMorphism.underlyingDirectImageIdentification
        (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric).inv.app
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 = 𝟙 _ := rfl
    have hagree' : US.map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
            (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric).homEquiv
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} h).structureMap) ≫
        (RingedToposMorphism.underlyingDirectImageIdentification
          (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric).inv.app
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 =
      (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric.adj.homEquiv
        (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
        (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric).hom.app
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
          UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} h).structureMap) := hagree
    have hT : (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric.adj.homEquiv
        (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
        (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric).hom.app
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
          UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} h).structureMap) =
      US.map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
            (zariskiLiftedRingedToposMorphism.{u, u + 1} h).geometric).homEquiv
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} h).structureMap) := by
      rw [← hagree', hDinv]
      exact Category.comp_id _
    rw [hT]
    exact zariskiLiftedModuleDirectImageRingMap_app h V s
  -- The comparison of direct images for the composite geometric morphism.
  let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
  let eY : Y.Opens ≌ AsSmall.{u + 1} Y.Opens := AsSmall.equiv
  let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let JS : GrothendieckTopology (AsSmall.{u + 1} S.Opens) :=
    eS.inverse.inducedTopology (Opens.grothendieckTopology S)
  let JY : GrothendieckTopology (AsSmall.{u + 1} Y.Opens) :=
    eY.inverse.inducedTopology (Opens.grothendieckTopology Y)
  let JX : GrothendieckTopology (AsSmall.{u + 1} X.Opens) :=
    eX.inverse.inducedTopology (Opens.grothendieckTopology X)
  let Gg : S.Opens ⥤ AsSmall.{u + 1} Y.Opens :=
    TopologicalSpace.Opens.map g.base ⋙ eY.functor
  let Gf : Y.Opens ⥤ AsSmall.{u + 1} X.Opens :=
    TopologicalSpace.Opens.map f.base ⋙ eX.functor
  letI : Gg.IsContinuous (Opens.grothendieckTopology S) JY :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology S)
      (Opens.grothendieckTopology Y) JY
  letI : Gf.IsContinuous (Opens.grothendieckTopology Y) JX :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X) JX
  let Fg : AsSmall.{u + 1} S.Opens ⥤ AsSmall.{u + 1} Y.Opens := eS.inverse ⋙ Gg
  let Ff : AsSmall.{u + 1} Y.Opens ⥤ AsSmall.{u + 1} X.Opens := eY.inverse ⋙ Gf
  letI : Fg.IsContinuous JS JY :=
    Functor.isContinuous_comp _ _ JS (Opens.grothendieckTopology S) JY
  letI : Ff.IsContinuous JY JX :=
    Functor.isContinuous_comp _ _ JY (Opens.grothendieckTopology Y) JX
  letI : @BraidedCategory (Sheaf JS (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf JY (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf JX (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let US := (sheafCommRingEquivCommRingObj JS).functor ⋙
    CommRingObjCat.forget (Sheaf JS (Type (u + 1)))
  let UY := (sheafCommRingEquivCommRingObj JY).functor ⋙
    CommRingObjCat.forget (Sheaf JY (Type (u + 1)))
  let UX := (sheafCommRingEquivCommRingObj JX).functor ⋙
    CommRingObjCat.forget (Sheaf JX (Type (u + 1)))
  have hTg : ∀ (V : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
      (s : (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).obj.obj V),
      ((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.homEquiv
        (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
        (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
        ((RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).hom.app
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
          UY.map (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap)).hom.app V s =
        ULift.up ((g.toLRSHom.c.app (Opposite.op (AsSmall.down.obj V.unop))).hom s.down) :=
    fun V s => hTsec g V s
  have hTf : ∀ (V : (AsSmall.{u + 1} Y.Opens)ᵒᵖ)
      (s : (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1).obj.obj V),
      ((zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.adj.homEquiv
        (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
        (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric).hom.app
            (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1 ≫
          UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} f).structureMap)).hom.app V s =
        ULift.up ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj V.unop))).hom s.down) :=
    fun V s => hTsec f V s
  have hTfg : ∀ (V : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
      (s : (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).obj.obj V),
      ((zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric.adj.homEquiv
        (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
        (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric).hom.app
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
          UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).structureMap)).hom.app V s =
        ULift.up (((f ≫ g).toLRSHom.c.app
          (Opposite.op (AsSmall.down.obj V.unop))).hom s.down) :=
    fun V s => hTsec (f ≫ g) V s
  have hcomp' :
      (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric.adj.homEquiv
        (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
        (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((RingedToposMorphism.underlyingInverseImageIdentification
            (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric).hom.app
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
          UX.map (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).structureMap) =
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.homEquiv
        (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
        (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
        ((RingedToposMorphism.underlyingInverseImageIdentification
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).hom.app
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
          UY.map (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap) ≫
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.map
          ((zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.adj.homEquiv
            (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
            (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
            ((RingedToposMorphism.underlyingInverseImageIdentification
                (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric).hom.app
                (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1 ≫
              UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} f).structureMap)) :=
    HodgeAtoms.Stack.ringedComp_underlying_transpose
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let b := (Functor.sheafPushforwardContinuousComp Fg Ff (Type (u + 1)) JS JY JX).symm
  obtain ⟨δ, -⟩ := HodgeAtoms.Stack.ringedSquare_of_transpose_eq
    (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
    (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) b (by
      show (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric.adj.homEquiv
          (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
          (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          ((RingedToposMorphism.underlyingInverseImageIdentification
              (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
                (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric).hom.app
              (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
            UX.map (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).structureMap) ≫
          b.inv.app (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) =
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric.adj.homEquiv
          (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
          (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          ((RingedToposMorphism.underlyingInverseImageIdentification
              (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric).hom.app
              (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
            UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).structureMap)
      rw [hcomp']
      ext V s
      show ((zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.adj.homEquiv
          (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
          (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          ((RingedToposMorphism.underlyingInverseImageIdentification
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric).hom.app
              (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1 ≫
            UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} f).structureMap)).hom.app
          (Fg.op.obj V)
          (((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.homEquiv
            (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
            (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
            ((RingedToposMorphism.underlyingInverseImageIdentification
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).hom.app
                (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
              UY.map (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap)).hom.app V s) =
        ((zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric.adj.homEquiv
          (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
          (UX.obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
          ((RingedToposMorphism.underlyingInverseImageIdentification
              (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric).hom.app
              (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
            UX.map (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).structureMap)).hom.app V s
      have e1 := hTf (Fg.op.obj V)
        (((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.homEquiv
          (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
          (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
          ((RingedToposMorphism.underlyingInverseImageIdentification
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).hom.app
              (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
            UY.map (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap)).hom.app V s)
      have e2 := hTg V s
      have e3 := hTfg V s
      have hdown : (((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.homEquiv
            (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
            (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
            ((RingedToposMorphism.underlyingInverseImageIdentification
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).hom.app
                (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
              UY.map (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap)).hom.app V s).down =
          (g.toLRSHom.c.app (Opposite.op (AsSmall.down.obj V.unop))).hom s.down :=
        congrArg ULift.down e2
      have e4 : (f.toLRSHom.c.app
            (Opposite.op (AsSmall.down.obj (Fg.op.obj V).unop))).hom
            (((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.homEquiv
              (US.obj (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
              (UY.obj (zariskiLiftedCommRingSheaf.{u, u + 1} Y).1)
              ((RingedToposMorphism.underlyingInverseImageIdentification
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).hom.app
                  (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 ≫
                UY.map (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap)).hom.app V s).down =
          ((f ≫ g).toLRSHom.c.app (Opposite.op (AsSmall.down.obj V.unop))).hom s.down := by
        rw [hdown]
        exact (ConcreteCategory.congr_hom
          (AlgebraicGeometry.Scheme.Hom.comp_app f g (AsSmall.down.obj V.unop)) s.down).symm
      exact e1.trans ((congrArg ULift.up e4).trans e3.symm))
  exact ⟨δ⟩

end HodgeAtoms.SchemeEtaleZariski
