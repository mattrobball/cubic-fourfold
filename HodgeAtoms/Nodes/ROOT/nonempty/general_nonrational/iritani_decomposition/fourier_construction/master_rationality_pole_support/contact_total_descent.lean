module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_line

public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_charts
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_scheme_eval

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_descent

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_evaluation_family {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) (X : Over S₀) [act : ModObj G.X X]
    {F : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (rep : F = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (hA : A.action = (schemeActionPoints G X ⋙ discreteCat.{0, 1}).toPseudofunctor')
    (W : Q.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let Sec := fun x : Q.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X // s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _}
    let ev := fun x (s : Sec x) =>
      let U := (R.obj x).base
      let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj (R.obj x))
        U s.val (W.obj x).fiber
      let h := congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
      (show U ⟶ X from ((eqToHom h).toFunctor.obj y).down.as)
    ∃ v : ∀ x, (torsorTotalSpace G).obj (R.obj x) ⟶ ({ X := X, mod := act } : Mod (Over S₀) G.X),
      (∀ {x y} (k : x ⟶ y), (torsorTotalSpace G).map (R.map k) ≫ v y = v x) ∧
      ∀ x s, ev x s = s.val ≫ (v x).hom := by
  intro R Sec ev
  obtain ⟨v, hv, he⟩ := contact_torsor_evaluation G X A rep hA
  refine ⟨fun x => v (W.obj x), ?_, ?_⟩
  · intro x y k
    exact hv (W.map k)
  · intro x s
    exact he (W.obj x) _ s.val

theorem contact_total_descent {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) (X : Over S₀) [act : ModObj G.X X]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X.left X.hom act L.obj)
    {F : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (rep : F = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (hA : A.action = (schemeActionPoints G X ⋙ discreteCat.{0, 1}).toPseudofunctor')
    (W : Q.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (χ : (W ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj _ ≅
      Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) :
    letI : ModObj G.X (Over.mk X.hom) := act
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let Sec := fun x : Q.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X // s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _}
    let ev := fun x (s : Sec x) =>
      let U := (R.obj x).base
      let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj (R.obj x))
        U s.val (W.obj x).fiber
      let h := congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
      (show U ⟶ X from ((eqToHom h).toFunctor.obj y).down.as)
    ∃ B : StackFiniteLocallyFreeModule Q, (∀ x t, (B.pullback x).rank t = 1) ∧
      ContactTorsorLine (Q := Q) G X L lin R χ ev B := by
  intro R Sec ev
  exact contact_torsor_descent (Q := Q) G X L lin R χ ev
    (contact_evaluation_family (Q := Q) G X A rep hA W)

end HodgeAtoms
