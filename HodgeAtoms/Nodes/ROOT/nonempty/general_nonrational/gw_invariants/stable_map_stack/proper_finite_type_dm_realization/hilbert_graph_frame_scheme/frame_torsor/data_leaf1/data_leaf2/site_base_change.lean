module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Family
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupSpaces.ModuleBaseChange
public import StacksFrontier.AlgebraicGeometry.Quot.DerivedPullbackSectionFunctor
public import StacksFrontier.AlgebraicGeometry.Quot.CurveDeformationsSchemes
public import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u

noncomputable section

/-- The base scheme `S` as an object of the big fppf site over `S`. -/
abbrev siteS (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
  Stacks.AlgebraicGeometry.siteObject B S hS hS (𝟙 S)

/-- The total scheme `C` as an object of the big fppf site over `S`. -/
abbrev siteC (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S) :
    Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
  Stacks.AlgebraicGeometry.siteObject B S hS hC π

/-- The structure morphism `π` as a morphism of the big fppf site over `S`. -/
abbrev siteπ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S) :
    siteC B S C hS hC π ⟶ siteS B S hS :=
  Over.homMk (ObjectProperty.homMk π) (by
    show (ObjectProperty.homMk π : B.obj hC ⟶ B.obj hS) ≫
        (ObjectProperty.homMk (𝟙 S) : B.obj hS ⟶ B.obj hS) =
      (ObjectProperty.homMk π : B.obj hC ⟶ B.obj hS)
    exact ObjectProperty.hom_ext _ (Category.comp_id π))

/-- The unique morphism from an object of the big fppf site over `S` to `S`. -/
abbrev siteToS (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (t : Stacks.AlgebraicGeometry.BigFppfOver B S hS) : t ⟶ siteS B S hS :=
  Over.homMk t.hom (Category.comp_id _)

/-- The object `S` is terminal in the big fppf site over `S`. -/
theorem siteToS_unique (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (t : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (f g : t ⟶ siteS B S hS) : f = g := by
  have key : ∀ k : t ⟶ siteS B S hS, k.left = t.hom := fun k =>
    (Category.comp_id k.left).symm.trans (Over.w k)
  exact Over.OverMorphism.ext ((key f).trans (key g).symm)

/-- A big fppf site containing `S`, `C` and an object `t` contains the fibre product
`t ×_S C`. -/
theorem site_contains_fiber (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    (t : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    B.Contains (Limits.pullback
      ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj t).hom π) := by
  haveI := Stacks.AlgebraicGeometry.hasPullbacks_bigFppfOver (B := B) (S := S) (hS := hS)
  have h : IsPullback
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
        (Limits.pullback.fst (siteToS B S hS t) (siteπ B S C hS hC π)))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
        (Limits.pullback.snd (siteToS B S hS t) (siteπ B S C hS hC π)))
      ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj t).hom π :=
    IsPullback.map (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)
      (IsPullback.of_hasPullback (siteToS B S hS t) (siteπ B S C hS hC π))
  exact B.contains_of_mono h.isoPullback.inv
    (Limits.pullback (siteToS B S hS t) (siteπ B S C hS hC π)).left.property

/-- The base change `t ×_S C` of an object of the site, with its underlying scheme the chosen
fibre product of schemes. -/
abbrev siteFiber (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    (t : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
  Stacks.AlgebraicGeometry.siteObject B S hS (site_contains_fiber B S C hS hC π t)
    (Limits.pullback.snd ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj t).hom π ≫ π)

/-- The projection `t ×_S C ⟶ C` in the site. -/
abbrev siteFiberSnd (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    (t : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    siteFiber B S C hS hC π t ⟶ siteC B S C hS hC π :=
  Over.homMk (ObjectProperty.homMk
    (Limits.pullback.snd ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj t).hom π))
    (ObjectProperty.hom_ext _ rfl)

/-- The projection `t ×_S C ⟶ t` in the site. -/
abbrev siteFiberFst (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    (t : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    siteFiber B S C hS hC π t ⟶ t :=
  Over.homMk (ObjectProperty.homMk
    (Limits.pullback.fst ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj t).hom π))
    (ObjectProperty.hom_ext _ Limits.pullback.condition)

/-- Base change of objects of the site along `π`, as a functor.  Transparent: its value at an
object is `siteFiber`. -/
abbrev siteFiberFunctor (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S) :
    Stacks.AlgebraicGeometry.BigFppfOver B S hS ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS where
  obj t := siteFiber B S C hS hC π t
  map {t t'} g := Over.homMk (ObjectProperty.homMk ((Over.pullback π).map
      ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map g)).left)
    (ObjectProperty.hom_ext _ (by
      show ((Over.pullback π).map
          ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map g)).left ≫
          (Limits.pullback.snd _ π ≫ π) = Limits.pullback.snd _ π ≫ π
      rw [← Category.assoc]
      exact congrArg (· ≫ π) (Over.w ((Over.pullback π).map
        ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map g)))))
  map_id t := Over.OverMorphism.ext (ObjectProperty.hom_ext _ (by
    show ((Over.pullback π).map
      ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map (𝟙 t))).left = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl))
  map_comp f g := Over.OverMorphism.ext (ObjectProperty.hom_ext _ (by
    show ((Over.pullback π).map
      ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map (f ≫ g))).left =
      ((Over.pullback π).map ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map f)).left ≫
      ((Over.pullback π).map ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map g)).left
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl))

/-- The projections `t ×_S C ⟶ C` are compatible with base change. -/
theorem siteFiberFunctor_map_snd (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    {t t' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : t ⟶ t') :
    (siteFiberFunctor B S C hS hC π).map g ≫ siteFiberSnd B S C hS hC π t' =
      siteFiberSnd B S C hS hC π t :=
  Over.OverMorphism.ext (ObjectProperty.hom_ext _ (Over.w ((Over.pullback π).map
    ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).map g))))

/-- The projections `t ×_S C ⟶ t` are natural in `t`. -/
theorem siteFiberFunctor_map_fst (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    {t t' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : t ⟶ t') :
    (siteFiberFunctor B S C hS hC π).map g ≫ siteFiberFst B S C hS hC π t' =
      siteFiberFst B S C hS hC π t ≫ g :=
  Over.OverMorphism.ext (ObjectProperty.hom_ext _ (Limits.pullback.lift_fst _ _ _))

/-- The square of `t ×_S C` over `S` is cartesian in the site. -/
theorem isPullback_siteFiber (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    (t : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    IsPullback (siteFiberSnd B S C hS hC π t) (siteFiberFst B S C hS hC π t)
      (siteπ B S C hS hC π) (siteToS B S hS t) :=
  IsPullback.of_map (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)
    (siteToS_unique B S hS _ _ _)
    (IsPullback.of_hasPullback
      ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj t).hom π).flip

/-- The projections `t ×_S C ⟶ C`, read as algebraic spaces, form a cone over `C`. -/
abbrev siteFiberCone (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S) :
    Stacks.CategoryTheory.PullbackData.ConeTo
      (siteFiberFunctor B S C hS hC π ⋙ Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS)
      (Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)) where
  leg t := Stacks.AlgebraicGeometry.schemeSpaceMap (siteFiberSnd B S C hS hC π t)
  w {t t'} g := by
    show Stacks.AlgebraicGeometry.schemeSpaceMap ((siteFiberFunctor B S C hS hC π).map g) ≫
        Stacks.AlgebraicGeometry.schemeSpaceMap (siteFiberSnd B S C hS hC π t') =
      Stacks.AlgebraicGeometry.schemeSpaceMap (siteFiberSnd B S C hS hC π t)
    rw [← siteFiberFunctor_map_snd B S C hS hC π g]
    exact ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map_comp _ _).symm

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
