module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_corner
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.classification
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.comparison
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.torsor_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.unit_arrow
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.value
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.unit_section
import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget

/-- The torsor of a point of the quotient by an action depends on the point over the base: an arrow
over an identification of objects goes to an arrow over an identification of objects. -/
theorem totalProj_map_quotientTorsor {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {a b : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck} (g : a ⟶ b)
    (hg : ∃ h, g.base = eqToHom h) :
    let P := stackActionQuotientSlicePresentation G X A
    let W : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal G A := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (W.map g).base = eqToHom h :=
  eqToHom_map_of_iso (actionQuotientUnderlyingTestMarking G X A).val
    (fun x => ⟨_, (actionQuotientUnderlyingTestMarking G X A).property x⟩) g hg

/-- The pullback of a torsor to the mixed quotient of a stack is an atlas with a marked map to the
stack. Its square over the base scheme is 2-Cartesian. At every point, the value of the equivariant
map of the quotient at the section given by the torsor is the image of the point in the stack. -/
theorem exists_torsorMarkedChart {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (y : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let M := StackOver.ofSlice X.val X.property.1 X.property.2
    let D := quotientStackOver G.X (Over.mk (𝟙 S))
    let I : M.X.toSchPseudofunctor.CoGrothendieck ⥤ X.val.CoGrothendieck :=
      sliceExtensionTotalComparison X.val
    let W : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal G A := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    ∀ (c : (schemeStack B.left).toSchPseudofunctor ⟶ D.X.toSchPseudofunctor)
      (_ : Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅ torsorPoint G B y)),
    let Z := twoFibreProductStack q.left c
    let z : Z.toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left c
    let f : Z.toSchPseudofunctor ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left c
    let π : (schemeStack y.E.left).toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor :=
      schemeStackMap y.π.left
    let C := twoFibreProductStack z π
    let v : C.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z π
    let w : C.toSchPseudofunctor ⟶ (schemeStack y.E.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z π
    let U : (schemeStack y.E.left).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
      schemeStackMap y.E.hom
    ∃ (ρ : map f ⋙ W ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
        (Functor.const _).obj (⟨B, y⟩ : H.CoGrothendieck))
      (p : C.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) (e : p ≫ M.toBase ≅ w ≫ U),
      (∀ x, ∃ h, (totalProj H).map (ρ.app x) = eqToHom h ≫ ((map z).obj x).fiber.down.as) ∧
      IsTwoCartesianWithCell (F := M.X) (X := schemeStack S) (F' := C) (X' := schemeStack y.E.left)
        M.toBase U p w e ∧
      ∀ (x : C.toSchPseudofunctor.CoGrothendieck),
        let w₁ := W.obj ((map f).obj ((map v).obj x))
        ∀ s : w₁.base.base ⟶ ((torsorTotalSpace G).obj w₁.base).X,
          s ≫ w₁.base.fiber.π = 𝟙 _ →
          (∃ h, (s ≫ ((torsorTotalSpace G).map (ρ.app ((map v).obj x))).hom).left =
            eqToHom h ≫ ((map w).obj x).fiber.down.as) →
          ∃ e : (⟨w₁.base.base, coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w₁.base)
              w₁.base.base s w₁.fiber⟩ : X.val.CoGrothendieck) ≅ I.obj ((map p).obj x),
            ∃ h, e.hom.base.left = eqToHom h := by
  intro P H q M D I W c i Z z f π C v w U
  let J : D.X.toSchPseudofunctor.CoGrothendieck ⥤ H.CoGrothendieck :=
    sliceExtensionTotalComparison H
  let L := trivialTorsorFunctor G
  let T := schemeStackTotalFunctor S
  obtain ⟨k, t, et, eQ, β, hβ, het, heQ, hz⟩ := exists_markedUnitAtlas G X A
  obtain ⟨ε, b, η, hη, hε, hb, hsq⟩ := exists_markedTorsorSquare G B y t et het c i
  obtain ⟨p, γ, e, -, he, hcell⟩ := doublePullbackAtlas_coherence
    (U := schemeStack y.E.left) (B := schemeStack B.left) (Q := (stackActionQuotient G X A).X)
    (X := M.X) (S := schemeStack S) (D := D.X) π U c t q.left k M.toBase η β hη hβ
  obtain ⟨ρ, hρ⟩ := exists_classificationArrow (twoFibreProductComm.{u, u + 1} q.left c) J
    (W ⋙ Pseudofunctor.CoGrothendieck.forget _) eQ b
  have hW {a b : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck} (g : a ⟶ b)
      (hg : ∃ h, g.base = eqToHom h) : ∃ h, (totalProj H).map (W.map g).base = eqToHom h :=
    totalProj_map_quotientTorsor G X A g hg
  refine ⟨ρ, p, e, ?_, he, ?_⟩
  · intro x
    have h₁ : ∃ h, (totalProj H).map (eQ.inv.app ((map f).obj x)) = eqToHom h := by
      refine eqToHom_of_comp (heQ ((map f).obj x)) ⟨rfl, ?_⟩
      exact ((totalProj H).map_comp _ _).symm.trans ((congrArg (totalProj H).map
        (eQ.inv_hom_id_app ((map f).obj x))).trans ((totalProj H).map_id _))
    exact map_comp_eqToHom_comp (totalProj H) (hρ x) h₁ (totalProj_map_classifying G
      (coGrothendieckCellComponent (twoFibreProductComm.{u, u + 1} q.left c) x)
      ⟨rfl, coGrothendieckCellComponent_base _ x⟩) (hb ((map z).obj x))
  · intro x w₁ s hs hu
    obtain ⟨m, g, hm, hg, hmg, e₀, h₀, he₀⟩ := hz ((map p).obj x)
    obtain ⟨g₂, hg₂, ht⟩ := hsq ((map w).obj x)
    let κ : w₁ ⟶ W.obj ((map k).obj ((map p).obj x)) := W.map (coGrothendieckCellComponent γ x)
    have : IsIso κ := inferInstanceAs (IsIso (W.map (coGrothendieckCellComponent γ x)))
    let κ' := (inv κ).base
    have hκ : κ' ≫ κ.base = 𝟙 _ := congrArg Pseudofunctor.CoGrothendieck.Hom.base (IsIso.inv_hom_id κ)
    let g' := g ≫ T.map (coGrothendieckCellComponent e x) ≫ g₂
    have hchain : (m ≫ κ') ≫ ρ.app ((map v).obj x) = L.map g' ≫ ε := by
      refine (unitArrow_comp_classification η β (twoFibreProductComm.{u, u + 1} z π)
        (twoFibreProductComm.{u, u + 1} q.left c) γ e hcell J b (T ⋙ L) et
        (W ⋙ Pseudofunctor.CoGrothendieck.forget _) eQ ρ hρ x m κ' hκ (L.map g) hmg (L.map g₂) ε
        ht).trans ?_
      exact congrArg (· ≫ ε) (((L.map_comp g _).trans (congrArg (L.map g ≫ ·)
        (L.map_comp _ g₂))).symm)
    have hν : ∃ h, (m ≫ κ').base.left = eqToHom h := by
      refine eqToHom_of_comp (f := (totalProj H).map (m ≫ κ'))
        (hW (coGrothendieckCellComponent γ x) ⟨rfl, coGrothendieckCellComponent_base γ x⟩) ?_
      obtain ⟨h, hh⟩ := hm
      refine ⟨h, ?_⟩
      rw [← hh, ← Functor.map_comp]
      exact congrArg (totalProj H).map
        ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hκ).trans (Category.comp_id m)))
    have : IsIso (m ≫ κ').base := by
      obtain ⟨h, hh⟩ := hν
      have : IsIso ((Over.forget S).map (m ≫ κ').base) := by
        change IsIso (m ≫ κ').base.left
        rw [hh]
        infer_instance
      exact isIso_of_reflects_iso _ (Over.forget S)
    have hkey := unitSection_eq_of_point G (m ≫ κ') (ρ.app ((map v).obj x)) ε hε g
      (T.map (coGrothendieckCellComponent e x)) g₂ s ((map w).obj x).fiber.down.as hν hg
      (schemeStackTotalFunctor_map_left _ ⟨rfl, coGrothendieckCellComponent_base e x⟩) hg₂ hu
    obtain ⟨e₁, he₁⟩ := value_iso_of_torsorMarking G A X.property.1 κ m (m ≫ κ')
      (by rw [Category.assoc, hκ, Category.comp_id]) (ρ.app ((map v).obj x)) ε g' hchain s hs hkey
    refine ⟨e₁ ≪≫ e₀, ?_⟩
    have h₁ : ∃ h, e₁.hom.base.left = eqToHom h := by
      refine eqToHom_of_comp_left hν ⟨rfl, ?_⟩
      rw [he₁]
      exact congrArg Over.Hom.left (IsIso.hom_inv_id (m ≫ κ').base)
    exact eqToHom_comp_of h₁ ⟨_, (congrArg Over.Hom.left he₀).trans
      (eqToHom_map (Over.forget S) h₀)⟩

end HodgeAtoms.Stack
