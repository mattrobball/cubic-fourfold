module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.site_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small

/-!
# Functions on the small big flat site of a stack over a base and on its extension

The functor from points of a stack `F` over `S` to points of its extension to all schemes does not
change the test scheme. This gives a natural isomorphism from the functions on the first site to
the functions on the second.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Transport of a function along an equality of schemes, read in a presheaf equal to the sheaf of
functions. -/
theorem functions_transport {E : Type*} [Category* E] (q : E ⥤ Scheme.{0}) (P : Eᵒᵖ ⥤ CommRingCat.{0})
    (hP : P = q.op ⋙ Scheme.Γ) (y : E) (T : Scheme.{0}) (e : q.obj y = T)
    (h : CommRingCat.of (ULift.{1} (P.obj (op y))) = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op T))))
    (a : Scheme.Γ.obj (op T)) :
    Scheme.Γ.map (eqToHom e.symm).op ((eqToHom hP).app (op y)
      (ULift.down ((eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op T))) ⟶
        CommRingCat.of (ULift.{1} (P.obj (op y)))) (ULift.up a)))) = a := by
  subst e
  subst hP
  have h1 : Scheme.Γ.map (eqToHom (rfl : q.obj y = q.obj y)).op =
      𝟙 (Scheme.Γ.obj (op (q.obj y))) := Scheme.Γ.map_id _
  exact congrArg (fun t => t a) h1

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

/-- The lifted functions at a point of `F`, as functions of the given site. -/
def bigFlatRingDown (Z : AsSmall.{1} F.CoGrothendieck) :
    (site.structureSheafAsSmall.{0, 1, 1}).obj.obj (op Z) ≃+*
      site.carrierSheaf.obj.obj (op (AsSmall.down.obj Z)) :=
  ULift.ringEquiv

/-- The map from functions at a point `Z` of `F` to functions at the corresponding point of the
extension of `F`. -/
def bigFlatRingMap (Z : AsSmall.{1} F.CoGrothendieck) :
    (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj (op Z) →+*
      (ringCatSheaf (StackBigFlatSite.structureSheaf
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
        (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op ((bigFlatToTotal F).obj Z)) :=
  (Scheme.Γ.map ((bigFlatToTotalBase F).hom.app Z).op).hom.comp
    (((eqToHom site.carrierSheaf_eq).app (op (AsSmall.down.obj Z))).hom.comp
      (bigFlatRingDown F hF site Z).toRingHom)

/-- The map on functions is natural in the point. -/
theorem bigFlatRingMap_natural {Z Z' : AsSmall.{1} F.CoGrothendieck} (g : Z' ⟶ Z)
    (a : (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj (op Z)) :
    bigFlatRingMap F hF hStk site Z'
        ((ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.map g.op a) =
      (ringCatSheaf (StackBigFlatSite.structureSheaf
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
        (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.map ((bigFlatToTotal F).map g).op
          (bigFlatRingMap F hF hStk site Z a) := by
  have h1 := congrArg (fun t => t (bigFlatRingDown F hF site Z a))
    ((eqToHom site.carrierSheaf_eq).naturality (AsSmall.down.map g).op)
  have h2 := congrArg (fun t => Scheme.Γ.map t.op
    ((eqToHom site.carrierSheaf_eq).app (op (AsSmall.down.obj Z)) (bigFlatRingDown F hF site Z a)))
    ((bigFlatToTotalBase F).hom.naturality g)
  refine (congrArg (Scheme.Γ.map ((bigFlatToTotalBase F).hom.app Z').op) h1).trans ?_
  have h3 : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (k : B ⟶ C) (t : Scheme.Γ.obj (op C)),
      Scheme.Γ.map (f ≫ k).op t = Scheme.Γ.map f.op (Scheme.Γ.map k.op t) := fun f k t =>
    congrArg (fun m => m t) (Scheme.Γ.map_comp k.op f.op)
  exact (h3 _ _ _).symm.trans (h2.symm.trans (h3 _ _ _))

/-- The map on functions is bijective. -/
theorem bigFlatRingMap_bijective (Z : AsSmall.{1} F.CoGrothendieck) :
    Function.Bijective (bigFlatRingMap F hF hStk site Z) := by
  have h1 : Function.Bijective (Scheme.Γ.map ((bigFlatToTotalBase F).hom.app Z).op) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have h2 : Function.Bijective ((eqToHom site.carrierSheaf_eq).app (op (AsSmall.down.obj Z))) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  exact h1.comp (h2.comp (bigFlatRingDown F hF site Z).bijective)

/-- The value of the map on functions. -/
theorem bigFlatRingMap_apply (Z : AsSmall.{1} F.CoGrothendieck)
    (b : (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj (op Z)) :
    bigFlatRingMap F hF hStk site Z b =
      Scheme.Γ.map ((bigFlatToTotalBase F).hom.app Z).op
        ((eqToHom site.carrierSheaf_eq).app (op (AsSmall.down.obj Z))
          (bigFlatRingDown F hF site Z b)) := by rfl

/-- If `f` is `g` followed by `k` and the pullback of `t` along `k` is `a`, then the pullback of `t`
along `f` is the pullback of `a` along `g`. -/
theorem functions_map_of_comp {A B C : Scheme.{0}} {f : A ⟶ C} {g : A ⟶ B} {k : B ⟶ C}
    (hf : f = g ≫ k) {t : Scheme.Γ.obj (op C)} {a : Scheme.Γ.obj (op B)}
    (ht : Scheme.Γ.map k.op t = a) : Scheme.Γ.map f.op t = Scheme.Γ.map g.op a := by
  subst hf ht
  exact congrArg (fun m => m t) (Scheme.Γ.map_comp k.op g.op)

/-- The function on the test scheme of `x` given by `a`, read at the image of `x`. -/
theorem bigFlatRingDown_transport (x : (sliceExtension F).CoGrothendieck)
    (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
        (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)) =
      CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
    (a : Scheme.Γ.obj (op x.base)) :
    Scheme.Γ.map (eqToHom x.fiber.2.symm).op ((eqToHom site.carrierSheaf_eq).app
      (op ((sliceExtensionTotalComparison F).obj x))
        (bigFlatRingDown F hF site ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)
          ((eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
            (ULift.up a)))) = a :=
  functions_transport (totalProj F) site.carrierSheaf.obj site.carrierSheaf_eq
    ((sliceExtensionTotalComparison F).obj x) x.base x.fiber.2 h a

/-- At a point which comes from a point `x` of the extension, the map on functions is restriction
along the comparison of `x` with its image. -/
theorem bigFlatRingMap_up (x : (sliceExtension F).CoGrothendieck)
    (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
        (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)) =
      CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
    (a : Scheme.Γ.obj (op x.base)) :
    bigFlatRingMap F hF hStk site ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)
        ((eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
          (ULift.up a)) =
      (ringCatSheaf (StackBigFlatSite.structureSheaf
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
        (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.map
          ((bigFlatToTotalUnit F).hom.app x).op a := by
  refine (bigFlatRingMap_apply F hF hStk site _ _).trans ?_
  exact functions_map_of_comp (bigFlatToTotalBase_up F x)
    (bigFlatRingDown_transport F hF site x h a)

end HodgeAtoms.Stack
