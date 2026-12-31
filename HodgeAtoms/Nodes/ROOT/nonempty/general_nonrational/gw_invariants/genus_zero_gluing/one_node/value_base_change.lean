module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

/-- The derived-pullback comparison for the symmetric 2-cell is the inverse comparison. -/
theorem dmEtaleDerivedTwoMorphism_symm_hom_app {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : StackInGroupoids.Hom Y X} (e : Cell(Y, X; f, g)) (K : D[X]) :
    (dmEtaleDerivedTwoMorphism hX hY e.symm).hom.app K =
      (dmEtaleDerivedTwoMorphism hX hY e).inv.app K := by
  have h₁ : (dmEtaleDerivedTwoMorphism hX hY e).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hX hY e.symm).hom.app K = 𝟙 _ := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app hX hY e e.symm K, Iso.self_symm_id,
      dmEtaleDerivedTwoMorphism_refl_app hX hY f K]
  have h₂ : (dmEtaleDerivedTwoMorphism hX hY e).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hX hY e).inv.app K = 𝟙 _ :=
    Iso.hom_inv_id_app _ _
  exact (cancel_epi ((dmEtaleDerivedTwoMorphism hX hY e).hom.app K)).mp (h₁.trans h₂.symm)

/-- For any adjunction, pulling back along the left adjoint the transpose of a map and then
applying the counit recovers the map. -/
theorem derivedAdj_map_homEquiv_comp_counit {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {Y : D} (φ : L.obj X ⟶ Y) :
    L.map (adj.homEquiv X Y φ) ≫ adj.counit.app Y = φ := by
  have hnat := adj.counit.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at hnat
  rw [adj.homEquiv_apply, Functor.map_comp, Category.assoc, hnat, ← Category.assoc,
    adj.left_triangle_components, Category.id_comp]

/-- The evaluation along a composite `l' ∘ l` is the evaluation along `l` pulled back along
`l'`, pre- and post-composed with the comparisons for the cells of `l'` and the composites. -/
theorem mapEvaluation_comp {M U P Q Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hQ : IsDeligneMumford Q) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) (l' : StackInGroupoids.Hom Q P)
    {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {ϖ' : StackInGroupoids.Hom Q M} (c' : Cell(Q, M; ϖ', l'.vcomp ϖ))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G))
    {G' : StackInGroupoids.Hom Q Y} (ε' : Cell(Q, Y; l'.vcomp G, G')) (Z : D[Y]) :
    mapEvaluation hM hU hQ hY π F (l'.vcomp l)
        (c' ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π).symm)
        (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε ≪≫ ε') Z =
      (dmEtaleDerivedTwoMorphism hM hQ c' ≪≫
          dmDerivedPullbackCompIso ϖ l' hM hP hQ).hom.app _ ≫
        (dmStackDerivedPullback l' hP hQ).map (mapEvaluation hM hU hP hY π F l c ε Z) ≫
          ((dmDerivedPullbackCompIso G l' hY hP hQ).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hQ ε').hom.app Z) := by
  have hWLc := dmDerivedPullbackCompIso_whiskerLeft_app hM hP hQ l' c
    ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))
  have hAssocπ : (dmEtaleDerivedTwoMorphism hM hQ
        (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).hom.app
        ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
      (dmDerivedPullbackCompIso (l.vcomp π) l' hM hP hQ).hom.app
        ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
      (dmStackDerivedPullback l' hP hQ).map
        ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) =
    (dmDerivedPullbackCompIso π (l'.vcomp l) hM hU hQ).hom.app
        ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
      (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
        ((dmStackDerivedPullback π hM hU).obj
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) :=
    dmDerivedPullbackCompIso_assoc_app hM hU hP hQ π l l'
      ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))
  have hWLε := dmDerivedPullbackCompIso_whiskerLeft_app hY hP hQ l' ε Z
  have hAssocF : (dmEtaleDerivedTwoMorphism hY hQ
        (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z ≫
      (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).hom.app Z ≫
      (dmStackDerivedPullback l' hP hQ).map
        ((dmDerivedPullbackCompIso F l hY hU hP).hom.app Z) =
    (dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).hom.app Z ≫
      (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
        ((dmStackDerivedPullback F hY hU).obj Z) :=
    dmDerivedPullbackCompIso_assoc_app hY hU hP hQ F l l' Z
  have hNatC : (dmStackDerivedPullback (l'.vcomp l) hU hQ).map
        ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback F hY hU).obj Z) =
      (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback π hM hU).obj
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmStackDerivedPullback l hU hP).map
            ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z))) := by
    have h := (dmDerivedPullbackCompIso l l' hU hP hQ).hom.naturality
      ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z))
    simp only [Functor.comp_map] at h
    exact h
  have segPre : (dmDerivedPullbackCompIso ϖ l' hM hP hQ).hom.app
        ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmEtaleDerivedTwoMorphism hM hP c).hom.app
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) =
      (dmEtaleDerivedTwoMorphism hM hQ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c)).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmEtaleDerivedTwoMorphism hM hQ
          (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).inv.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso π (l'.vcomp l) hM hU hQ).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback π hM hU).obj
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
    calc (dmDerivedPullbackCompIso ϖ l' hM hP hQ).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmStackDerivedPullback l' hP hQ).map
            ((dmEtaleDerivedTwoMorphism hM hP c).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
          (dmStackDerivedPullback l' hP hQ).map
            ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
        = ((dmDerivedPullbackCompIso ϖ l' hM hP hQ).hom.app
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmEtaleDerivedTwoMorphism hM hP c).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))) ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) :=
          (Category.assoc _ _ _).symm
      _ = ((dmEtaleDerivedTwoMorphism hM hQ
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c)).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso (l.vcomp π) l' hM hP hQ).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
          rw [← hWLc]
      _ = (dmEtaleDerivedTwoMorphism hM hQ
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c)).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso (l.vcomp π) l' hM hP hQ).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) :=
          Category.assoc _ _ _
      _ = (dmEtaleDerivedTwoMorphism hM hQ
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c)).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmEtaleDerivedTwoMorphism hM hQ
              (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).inv.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            ((dmEtaleDerivedTwoMorphism hM hQ
                (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
              (dmDerivedPullbackCompIso (l.vcomp π) l' hM hP hQ).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
              (dmStackDerivedPullback l' hP hQ).map
                ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
                  ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))) := by
          rw [← Category.assoc
            ((dmEtaleDerivedTwoMorphism hM hQ
                (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).inv.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
            ((dmEtaleDerivedTwoMorphism hM hQ
                (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
            ((dmDerivedPullbackCompIso (l.vcomp π) l' hM hP hQ).hom.app
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
              (dmStackDerivedPullback l' hP hQ).map
                ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
                  ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))),
            Iso.inv_hom_id_app, Category.id_comp]
      _ = (dmEtaleDerivedTwoMorphism hM hQ
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c)).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmEtaleDerivedTwoMorphism hM hQ
              (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).inv.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso π (l'.vcomp l) hM hU hQ).hom.app
              ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
              ((dmStackDerivedPullback π hM hU).obj
                ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
          rw [hAssocπ]
  have segPost : (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
        ((dmStackDerivedPullback F hY hU).obj Z) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) ≫
        (dmDerivedPullbackCompIso G l' hY hP hQ).inv.app Z =
      (dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).inv.app Z ≫
        (dmEtaleDerivedTwoMorphism hY hQ
          (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z ≫
        (dmEtaleDerivedTwoMorphism hY hQ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε)).hom.app Z := by
    have hWLε' : (dmStackDerivedPullback l' hP hQ).map
          ((dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) ≫
          (dmDerivedPullbackCompIso G l' hY hP hQ).inv.app Z =
        (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z ≫
          (dmEtaleDerivedTwoMorphism hY hQ
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε)).hom.app Z := by
      apply (cancel_epi ((dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).hom.app Z)).mp
      rw [← Category.assoc, ← Category.assoc, ← hWLε]
      simp only [Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    have hmid : (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).hom.app Z ≫
          (dmStackDerivedPullback l' hP hQ).map
            ((dmDerivedPullbackCompIso F l hY hU hP).hom.app Z) ≫
          (dmStackDerivedPullback l' hP hQ).map
            ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
          (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z = 𝟙 _ := by
      rw [← Category.assoc
          ((dmStackDerivedPullback l' hP hQ).map
            ((dmDerivedPullbackCompIso F l hY hU hP).hom.app Z))
          ((dmStackDerivedPullback l' hP hQ).map
            ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z))
          ((dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z),
        ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id_app]
    have inner : (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback F hY hU).obj Z) ≫
          (dmStackDerivedPullback l' hP hQ).map
            ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
          (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z =
        (dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).inv.app Z ≫
          (dmEtaleDerivedTwoMorphism hY hQ
            (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z := by
      apply (cancel_epi ((dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).hom.app Z)).mp
      rw [← Category.assoc ((dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).hom.app Z)
          ((dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).inv.app Z)
          ((dmEtaleDerivedTwoMorphism hY hQ
              (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z),
        Iso.hom_inv_id_app, Category.id_comp,
        ← Category.assoc ((dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).hom.app Z)
          ((dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
            ((dmStackDerivedPullback F hY hU).obj Z))
          ((dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
            (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z),
        ← hAssocF]
      have h3 : (dmEtaleDerivedTwoMorphism hY hQ
            (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z ≫
          ((dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).hom.app Z ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso F l hY hU hP).hom.app Z) ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
            (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z) =
          (dmEtaleDerivedTwoMorphism hY hQ
            (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z :=
        (congrArg
          (fun x => (dmEtaleDerivedTwoMorphism hY hQ
              (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z ≫ x) hmid).trans
          (Category.comp_id _)
      rw [Category.assoc, Category.assoc]
      exact h3
    calc (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback F hY hU).obj Z) ≫
          (dmStackDerivedPullback l' hP hQ).map
            ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
          (dmStackDerivedPullback l' hP hQ).map
            ((dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) ≫
          (dmDerivedPullbackCompIso G l' hY hP hQ).inv.app Z
        = (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
            ((dmStackDerivedPullback F hY hU).obj Z) ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
            ((dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z ≫
              (dmEtaleDerivedTwoMorphism hY hQ
                (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε)).hom.app Z) := by
          rw [hWLε']
      _ = ((dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
            ((dmStackDerivedPullback F hY hU).obj Z) ≫
            (dmStackDerivedPullback l' hP hQ).map
              ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
            (dmDerivedPullbackCompIso (l.vcomp F) l' hY hP hQ).inv.app Z) ≫
            (dmEtaleDerivedTwoMorphism hY hQ
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε)).hom.app Z := by
          simp only [Category.assoc]
      _ = (dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hQ
              (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hQ
              (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε)).hom.app Z := by
          rw [inner]
          simp only [Category.assoc]
  have segPreAssoc : ∀ {W : D[Q]} (w : (dmStackDerivedPullback l' hP hQ).obj
        ((dmStackDerivedPullback l hU hP).obj
          ((dmStackDerivedPullback π hM hU).obj
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))) ⟶ W),
      (dmDerivedPullbackCompIso ϖ l' hM hP hQ).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmEtaleDerivedTwoMorphism hM hP c).hom.app
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmDerivedPullbackCompIso π l hM hU hP).hom.app
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ w =
      (dmEtaleDerivedTwoMorphism hM hQ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c)).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmEtaleDerivedTwoMorphism hM hQ
          (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π)).inv.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso π (l'.vcomp l) hM hU hQ).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback π hM hU).obj
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ w := by
    intro W w
    have h := congrArg (· ≫ w) segPre
    simp only [Category.assoc] at h ⊢
    exact h
  have hNatCAssoc : ∀ {W : D[Q]} (w : (dmStackDerivedPullback l' hP hQ).obj
        ((dmStackDerivedPullback l hU hP).obj ((dmStackDerivedPullback F hY hU).obj Z)) ⟶ W),
      (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback π hM hU).obj
            ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmStackDerivedPullback l hU hP).map
            ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z))) ≫ w =
      (dmStackDerivedPullback (l'.vcomp l) hU hQ).map
          ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback F hY hU).obj Z) ≫ w := by
    intro W w
    have h := congrArg (· ≫ w) hNatC.symm
    simp only [Category.assoc] at h ⊢
    exact h
  have segPostAssoc : ∀ {W : D[Q]} (w : (dmStackDerivedPullback (l'.vcomp G) hY hQ).obj Z ⟶ W),
      (dmDerivedPullbackCompIso l l' hU hP hQ).hom.app
          ((dmStackDerivedPullback F hY hU).obj Z) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z) ≫
        (dmStackDerivedPullback l' hP hQ).map
          ((dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) ≫
        (dmDerivedPullbackCompIso G l' hY hP hQ).inv.app Z ≫ w =
      (dmDerivedPullbackCompIso F (l'.vcomp l) hY hU hQ).inv.app Z ≫
        (dmEtaleDerivedTwoMorphism hY hQ
          (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F)).hom.app Z ≫
        (dmEtaleDerivedTwoMorphism hY hQ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε)).hom.app Z ≫ w := by
    intro W w
    have h := congrArg (· ≫ w) segPost
    simp only [Category.assoc] at h ⊢
    exact h
  have hTwoMerge : ∀ {W : D[Q]} (w : (dmStackDerivedPullback ((l'.vcomp l).vcomp π) hM hQ).obj
        ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ⟶ W),
      (dmEtaleDerivedTwoMorphism hM hQ c').hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmEtaleDerivedTwoMorphism hM hQ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c)).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmEtaleDerivedTwoMorphism hM hQ
          (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π).symm).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ w =
      (dmEtaleDerivedTwoMorphism hM hQ
          (c' ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π).symm)).hom.app
          ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ w := by
    intro W w
    simp only [← Category.assoc]
    rw [← dmEtaleDerivedTwoMorphism_trans_app hM hQ, ← dmEtaleDerivedTwoMorphism_trans_app hM hQ,
      Iso.trans_assoc]
  rw [mapEvaluation_eq, mapEvaluation_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [segPreAssoc, hNatCAssoc, segPostAssoc, ← dmEtaleDerivedTwoMorphism_symm_hom_app, hTwoMerge]
  simp only [← dmEtaleDerivedTwoMorphism_trans_app hY hQ]

/-- **Values at a section and base change.** Let `k : U' ⟶ U` be a map of families of curves over
`g : N ⟶ M`, and let the section `s'` of `U'` map to the section `s` of `U`. Then the value at `s` of
a section of the pulled-back `Z`, pulled back to `N`, is the value at `s'` of its base change. -/
theorem mapValue_baseChange {M U N U' Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hU : IsDeligneMumford U) (hN : IsDeligneMumford N) (hU' : IsDeligneMumford U')
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    {π' : StackInGroupoids.Hom U' N} {g : StackInGroupoids.Hom N M} (k : StackInGroupoids.Hom U' U)
    (a : Cell(U', M; π'.vcomp g, k.vcomp π)) {F' : StackInGroupoids.Hom U' Y}
    (ε : Cell(U', Y; k.vcomp F, F'))
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    (s' : StackInGroupoids.Hom N U')
    (c' : Cell(N, N; Pseudofunctor.StrongTrans.id N.toSchPseudofunctor, s'.vcomp π'))
    (κ : Cell(N, U; s'.vcomp k, g.vcomp s))
    (hπ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm)
    {t : StackInGroupoids.Hom M Y} (η : Cell(M, Y; s.vcomp F, t)) {t' : StackInGroupoids.Hom N Y}
    (η' : Cell(N, Y; s'.vcomp F', t')) (ζ : Cell(N, Y; g.vcomp t, t'))
    (hη : (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η') (Z : D[Y]) :
    (dmStackDerivedPullback g hM hN).map (mapValue hM hU hY π F s c η Z) ≫
        ((dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ζ).hom.app Z =
      mapBaseChange hM hU hU' hY π F k hN a ε Z ≫ mapValue hN hU' hY π' F' s' c' η' Z := by
  have hπ' : ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π = (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm := by
    calc ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π
        = (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π) := by
          simp only [Iso.trans_assoc]
      _ = (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm) := by
          rw [hπ]
      _ = (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm := by
          rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  have hη' : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ = Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η' := by
    calc Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ
        = Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ ((Bicategory.associator (B := SchPseudofunctor.{0}) s' k F).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ) := by
          rw [← Iso.trans_assoc (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F) ((Bicategory.associator (B := SchPseudofunctor.{0}) s' k F).symm) (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ), Iso.self_symm_id, Iso.refl_trans]
      _ = Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η' := by
          rw [hη]
  have hEvalAB : mapEvaluation hM hU hN hY π F (g.vcomp s) ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ) Z =
      mapEvaluation hM hU hN hY π F (s'.vcomp k) ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η') Z := by
    have keyM : (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm) ≪≫
          dmDerivedPullbackCompIso π (g.vcomp s) hM hU hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
        (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) ≪≫
          dmDerivedPullbackCompIso π (s'.vcomp k) hM hU hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback π hM hU).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
      have hWR := dmDerivedPullbackCompIso_whiskerRight_app hM hU hN π κ ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))
      simp only [Iso.trans_hom, NatTrans.comp_app]
      rw [← hπ', dmEtaleDerivedTwoMorphism_trans_app, Category.assoc, hWR]
      simp only [Category.assoc]
    have keyC : (dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback π hM hU).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
          (dmStackDerivedPullback (g.vcomp s) hU hN).map
            ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) =
        (dmStackDerivedPullback (s'.vcomp k) hU hN).map
            ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback F hY hU).obj Z) :=
      ((dmEtaleDerivedTwoMorphism hU hN κ).hom.naturality
        ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z))).symm
    have keyF : (dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback F hY hU).obj Z) ≫
          (dmDerivedPullbackCompIso F (g.vcomp s) hY hU hN).inv.app Z =
        (dmDerivedPullbackCompIso F (s'.vcomp k) hY hU hN).inv.app Z ≫
          (dmEtaleDerivedTwoMorphism hY hN (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F)).hom.app Z := by
      have hWRF := dmDerivedPullbackCompIso_whiskerRight_app hY hU hN F κ Z
      apply (cancel_mono ((dmDerivedPullbackCompIso F (g.vcomp s) hY hU hN).hom.app Z)).mp
      simp only [Category.assoc, Iso.inv_hom_id_app]
      rw [hWRF]
      simp only [Iso.inv_hom_id_app_assoc]
      exact Category.comp_id
        ((dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback F hY hU).obj Z))
    have keyY : (dmEtaleDerivedTwoMorphism hY hN (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F)).hom.app Z ≫
          (dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ)).hom.app Z =
        (dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η')).hom.app Z := by
      rw [← dmEtaleDerivedTwoMorphism_trans_app, hη']
    calc mapEvaluation hM hU hN hY π F (g.vcomp s) ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ) Z
        = (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm) ≪≫
            dmDerivedPullbackCompIso π (g.vcomp s) hM hU hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback (g.vcomp s) hU hN).map
              ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso F (g.vcomp s) hY hU hN).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ)).hom.app Z := by
          rw [mapEvaluation_eq]
      _ = (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) ≪≫
            dmDerivedPullbackCompIso π (s'.vcomp k) hM hU hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback π hM hU).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
            (dmStackDerivedPullback (g.vcomp s) hU hN).map
              ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso F (g.vcomp s) hY hU hN).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ)).hom.app Z := by
          rw [keyM]
          simp only [Category.assoc]
      _ = (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) ≪≫
            dmDerivedPullbackCompIso π (s'.vcomp k) hM hU hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback (s'.vcomp k) hU hN).map
              ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback F hY hU).obj Z) ≫
            (dmDerivedPullbackCompIso F (g.vcomp s) hY hU hN).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ)).hom.app Z := by
          rw [← Category.assoc ((dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback π hM hU).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))))
            ((dmStackDerivedPullback (g.vcomp s) hU hN).map
              ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)))
            ((dmDerivedPullbackCompIso F (g.vcomp s) hY hU hN).inv.app Z ≫
              (dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ)).hom.app Z), keyC]
          simp only [Category.assoc]
      _ = (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) ≪≫
            dmDerivedPullbackCompIso π (s'.vcomp k) hM hU hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback (s'.vcomp k) hU hN).map
              ((adj(π, hM, hU)).counit.app ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso F (s'.vcomp k) hY hU hN).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η')).hom.app Z := by
          rw [← Category.assoc ((dmEtaleDerivedTwoMorphism hU hN κ).hom.app ((dmStackDerivedPullback F hY hU).obj Z))
            ((dmDerivedPullbackCompIso F (g.vcomp s) hY hU hN).inv.app Z)
            ((dmEtaleDerivedTwoMorphism hY hN (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ)).hom.app Z), keyF, Category.assoc, keyY]
      _ = mapEvaluation hM hU hN hY π F (s'.vcomp k) ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η') Z := by
          rw [mapEvaluation_eq]
  have hIdM : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) g hM hM hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
      (dmStackDerivedPullback g hM hN).map ((dmDerivedPullbackIdentityIso M hM).inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
    have hRU : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
        (dmDerivedPullbackCompIso (𝟙 M.toSchPseudofunctor) g hM hM hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmStackDerivedPullback g hM hN).map ((dmDerivedPullbackIdentityIso M hM).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
      have h := congrArg (fun e => e.hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) (dmEtaleDerivedPullbackRightUnit hM hN g)
      simpa using h
    have hRU' : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
        (dmDerivedPullbackCompIso (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) g hM hM hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmStackDerivedPullback g hM hN).map ((dmDerivedPullbackIdentityIso M hM).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
      exact hRU
    apply (cancel_mono ((dmStackDerivedPullback g hM hN).map
      ((dmDerivedPullbackIdentityIso M hM).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))))).mp
    rw [Category.assoc, ← hRU', ← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id,
      dmEtaleDerivedTwoMorphism_refl_app, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
    rfl
  have hLHS : (dmStackDerivedPullback g hM hN).map (mapValue hM hU hY π F s c η Z) ≫
        ((dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫
          dmEtaleDerivedTwoMorphism hY hN ζ).hom.app Z =
      mapEvaluation hM hU hN hY π F (g.vcomp s) ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g η ≪≫ ζ) Z := by
    have hStep2A := mapEvaluation_comp hM hU hM hN hY π F s g c (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm η ζ Z
    rw [mapValue_eq, Functor.map_comp, hStep2A]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [hIdM]
    simp only [Category.assoc]
  have hAdj : (adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) ≫ (dmDerivedPullbackIdentityIso N hN).inv.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z)) =
      (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) := by
    have natId := (dmDerivedPullbackIdentityIso N hN).inv.naturality ((adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z))
    simp only [Functor.id_map] at natId
    have natTheta := (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.naturality ((adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z))
    simp only [Functor.comp_map] at natTheta
    have hcounit : (dmStackDerivedPullback π' hN hU').map ((adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z)) ≫ ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z)) = ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) :=
      derivedAdj_map_homEquiv_comp_counit _ _
    calc (adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) ≫ (dmDerivedPullbackIdentityIso N hN).inv.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z))
        = (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) hN hN).map ((adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z)) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z)) := by
          rw [← Category.assoc ((adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z)) ((dmDerivedPullbackIdentityIso N hN).inv.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z))) ((dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z))), natId, Category.assoc]
      _ = (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmStackDerivedPullback s' hU' hN).map ((dmStackDerivedPullback π' hN hU').map ((adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z))) ≫ (dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z)) := by
          rw [← Category.assoc ((dmStackDerivedPullback (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) hN hN).map ((adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z))) ((dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z))) ((dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z))), natTheta, Category.assoc]
      _ = (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) := by
          rw [← Functor.map_comp, hcounit]
  have hAdjAssoc : ∀ {W : D[N]} (w : (dmStackDerivedPullback s' hU' hN).obj ((dmStackDerivedPullback F' hY hU').obj Z) ⟶ W),
      (adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) ≫ (dmDerivedPullbackIdentityIso N hN).inv.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ w =
      (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) ≫ w := by
    intro W w
    have h := congrArg (· ≫ w) hAdj
    simp only [Category.assoc] at h ⊢
    exact h
  have hIdN : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso g (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
      (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
    have hLU : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
        (dmDerivedPullbackCompIso g (𝟙 N.toSchPseudofunctor) hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmDerivedPullbackIdentityIso N hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
      have h := congrArg (fun e => e.hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) (dmEtaleDerivedPullbackLeftUnit hM hN g)
      simpa using h
    have hLU' : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
        (dmDerivedPullbackCompIso g (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmDerivedPullbackIdentityIso N hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
      exact hLU
    apply (cancel_mono ((dmDerivedPullbackIdentityIso N hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))))).mp
    rw [Category.assoc, ← hLU', ← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id,
      dmEtaleDerivedTwoMorphism_refl_app, Iso.inv_hom_id_app]
    rfl
  have hPRE : (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) =
      (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
    have hWR : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmDerivedPullbackCompIso g (s'.vcomp π') hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) =
        (dmDerivedPullbackCompIso g (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmEtaleDerivedTwoMorphism hN hN c').hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) :=
      dmDerivedPullbackCompIso_whiskerRight_app hM hN hN g c' ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))
    have hAssoc : (dmEtaleDerivedTwoMorphism hM hN (Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) =
        (dmDerivedPullbackCompIso g (s'.vcomp π') hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
          (dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) :=
      dmDerivedPullbackCompIso_assoc_app hM hN hU' hN g π' s' ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))
    calc (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
        = (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c').hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
            (dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
          simp only [Iso.trans_hom, NatTrans.comp_app]
      _ = ((dmEtaleDerivedTwoMorphism hM hN (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso g (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
            (dmEtaleDerivedTwoMorphism hN hN c').hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫
            (dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
          rw [← hIdN]
      _ = (dmEtaleDerivedTwoMorphism hM hN (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmEtaleDerivedTwoMorphism hM hN (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmEtaleDerivedTwoMorphism hM hN (Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
          rw [Category.assoc,
            ← Category.assoc ((dmDerivedPullbackCompIso g (Pseudofunctor.StrongTrans.id N.toSchPseudofunctor) hM hN hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
              ((dmEtaleDerivedTwoMorphism hN hN c').hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))))
              ((dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))), ← hWR,
            Category.assoc, ← hAssoc]
      _ = (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) := by
          rw [← Category.assoc ((dmEtaleDerivedTwoMorphism hM hN (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
            ((dmEtaleDerivedTwoMorphism hM hN (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
            ((dmEtaleDerivedTwoMorphism hM hN (Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
              (dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
              (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))),
            ← dmEtaleDerivedTwoMorphism_trans_app,
            ← Category.assoc ((dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
              ((dmEtaleDerivedTwoMorphism hM hN (Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
              ((dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
                (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))),
            ← dmEtaleDerivedTwoMorphism_trans_app, Iso.trans_assoc]
  have hPREAssoc : ∀ {W : D[N]} (w : (dmStackDerivedPullback s' hU' hN).obj ((dmStackDerivedPullback π' hN hU').obj ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))) ⟶ W),
      (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ w =
      (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
        (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ w := by
    intro W w
    have h := congrArg (· ≫ w) hPRE
    simp only [Category.assoc] at h ⊢
    exact h
  have hStep2B := mapEvaluation_comp hM hU hU' hN hY π F k s' a ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g) ε η' Z
  have hEvalB2 : mapEvaluation hM hU hN hY π F (s'.vcomp k) (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η') Z =
      mapEvaluation hM hU hN hY π F (s'.vcomp k) ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η') Z := by
    simp only [Iso.trans_assoc]
  have hRHS : mapBaseChange hM hU hU' hY π F k hN a ε Z ≫
        mapValue hN hU' hY π' F' s' c' η' Z =
      mapEvaluation hM hU hN hY π F (s'.vcomp k) ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η') Z := by
    calc mapBaseChange hM hU hU' hY π F k hN a ε Z ≫ mapValue hN hU' hY π' F' s' c' η' Z
        = (adj(π', hN, hU')).homEquiv _ _ ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) ≫ (dmDerivedPullbackIdentityIso N hN).inv.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((R*(π', hN, hU')).obj ((dmStackDerivedPullback F' hY hU').obj Z)) ≫ (dmStackDerivedPullback s' hU' hN).map ((adj(π', hN, hU')).counit.app ((dmStackDerivedPullback F' hY hU').obj Z)) ≫
            (dmDerivedPullbackCompIso F' s' hY hU' hN).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hN η').hom.app Z := by
          rw [mapBaseChange_eq, mapValue_eq, mapEvaluation_eq hN hU' hN hY π' F' s' c' η' Z]
      _ = (dmDerivedPullbackIdentityIso N hN).inv.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmEtaleDerivedTwoMorphism hN hN c' ≪≫ dmDerivedPullbackCompIso π' s' hN hU' hN).hom.app ((dmStackDerivedPullback g hM hN).obj ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) ≫ (dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z) ≫
            (dmDerivedPullbackCompIso F' s' hY hU' hN).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hN η').hom.app Z := by
          rw [hAdjAssoc]
      _ = (dmEtaleDerivedTwoMorphism hM hN ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g)).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmDerivedPullbackCompIso (π'.vcomp g) s' hM hU' hN).hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫
            (dmStackDerivedPullback s' hU' hN).map (mapEvaluation hM hU hU' hY π F k a ε Z) ≫
            (dmDerivedPullbackCompIso F' s' hY hU' hN).inv.app Z ≫
            (dmEtaleDerivedTwoMorphism hY hN η').hom.app Z := by
          rw [hPREAssoc,
            ← Category.assoc ((dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))))
              ((dmStackDerivedPullback s' hU' hN).map ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ≫ mapEvaluation hM hU hU' hY π F k a ε Z))
              ((dmDerivedPullbackCompIso F' s' hY hU' hN).inv.app Z ≫
                (dmEtaleDerivedTwoMorphism hY hN η').hom.app Z),
            ← Functor.map_comp,
            ← Category.assoc ((dmDerivedPullbackCompIso g π' hM hN hU').hom.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)))
              ((dmDerivedPullbackCompIso g π' hM hN hU').inv.app ((R*(π, hM, hU)).obj ((dmStackDerivedPullback F hY hU).obj Z))) (mapEvaluation hM hU hU' hY π F k a ε Z),
            Iso.hom_inv_id_app, Category.id_comp]
      _ = mapEvaluation hM hU hN hY π F (s'.vcomp k) ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm) (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε ≪≫ η') Z := by
          rw [← hEvalB2, hStep2B]
          simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  exact hLHS.trans (hEvalAB.trans hRHS.symm)

end HodgeAtoms.Stack
