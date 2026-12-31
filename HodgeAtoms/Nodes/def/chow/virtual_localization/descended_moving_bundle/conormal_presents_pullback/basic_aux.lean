module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api

/-!
# A map out of a module pullback applied to a basic section
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Any map out of the module pullback along `g` sends the basic section built from a section
`x` of `A` over `V` and a section pair `p` to the value at `p` of the transpose of the map
applied to `x`. -/
theorem etalePullbackComparison_basic_aux
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W))
    (A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (c : (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj A ⟶ B)
    (x x' : A.val.obj (op V)) (hx : x = x') (y : B.val.obj (op W))
    (b : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
      A).val.obj (op W))
    (hb : b = etaleDirectImageCastEval g hX hX' V
      ((((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app A).val.app (op V) x))
      W p)
    (hy : (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
      (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).homEquiv A B c).val.app (op V)).hom
        x').hom.app (op W) p = y) :
    (c.val.app (op W)).hom b = y := by
  subst hb
  subst hx
  refine (etaleDirectImageCastEval_transpose_gen g hX hX' c V _ W p).trans ?_
  have hadj : (((Sheaf.moduleDirectImage
          (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app (op V)).hom
        ((((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app A).val.app (op V) x)) =
      (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).homEquiv A B c).val.app (op V)).hom x := by
    have h := (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).homEquiv_unit A B c
    rw [h]
    rfl
  rw [hadj, etaleDirectImageCastEval_eq_cast]
  have hcast_apply : ∀ {α β γ : Type (u + 1)} (h : α = β) (f : β → γ) (g' : α → γ),
      HEq f g' → ∀ a : α, f (cast h a) = g' a := by
    intro α β γ h f g' hfg a
    cases h
    simp only [eq_of_heq hfg, cast_eq]
  exact (hcast_apply
    (inducedEtaleDirectImage_obj_eq g hX hX' B (op V))
    (fun η => η.hom.app (op W) p)
    (fun a => (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
          a).hom.app (op W) p)
    HEq.rfl _).trans hy

/-- The transpose of a composite `L.map f ≫ g` along an adjunction `L ⊣ R` is `f` followed by
the transpose of `g`, stated so that the two adjunctions and functors may be only
heterogeneously equal: after substitution both sides are the same adjunction. -/
theorem homEquiv_eq_of_heq {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R)
    (hL : L = L') (hadj : HEq adj adj')
    {A A' : C} {B : D} (f : A ⟶ A') (g : L'.obj A' ⟶ B) {c : L.obj A ⟶ B}
    (hc : HEq c (L'.map f ≫ g)) :
    adj.homEquiv A B c = f ≫ adj'.homEquiv A' B g := by
  cases hL
  cases eq_of_heq hadj
  cases eq_of_heq hc
  exact adj.homEquiv_naturality_left f g

end HodgeAtoms.Stack
