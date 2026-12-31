module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.project_cell
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_data
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map map_comp_eq)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_secondArrowIdentity {G W V : StackInGroupoids.{0}}
    {hW : IsDeligneMumford W} {d : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW d Q)
    (g : StackInGroupoids.Hom G W) (p : StackInGroupoids.Hom V W)
    (i : StackInGroupoids.Hom G V) (b : StackInGroupoids.Hom V D.total)
    (hip : i.vcomp p = g) (hbp : b.vcomp D.proj = p)
    (h : (g.vcomp D.zero).vcomp D.proj = (i.vcomp b).vcomp D.proj)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := G.toSchPseudofunctor) (G := D.total.toSchPseudofunctor))
          (g.vcomp D.zero) (i.vcomp b))
    (hc : ∀ (T : Scheme) (y : G.toSchPseudofunctor.obj ⟨op T⟩),
        (D.proj.app ⟨op T⟩).toFunctor.map (cellAt cell.hom ⟨op T⟩ y) =
          cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := G.toSchPseudofunctor) (G := W.toSchPseudofunctor)) _ _ h).hom ⟨op T⟩ y)
    (x : G.toSchPseudofunctor.CoGrothendieck)
    {T : Scheme.{0}} (τ : StackInGroupoids.Hom (schemeStack T) V)
    (l : (map i).obj x ⟶ schemePointObject τ)
    {u : W.toSchPseudofunctor.CoGrothendieck}
    (k : (map p).obj (schemePointObject τ) ⟶ u) (n : (map g).obj x ⟶ u)
    (hl : (map p).map l ≫ k = eqToHom (Functor.congr_obj (congrArg map hip) x) ≫ n) :
    let c : (map D.zero).obj ((map g).obj x) ⟶ schemePointObject (τ.vcomp b) :=
      squareCellComponent g D.zero i b cell x ≫ (map b).map l
    let e := (map_comp_eq b D.proj).symm.trans (congrArg map hbp)
    ∀ (cl : AlgebraicGeometry.IsClosedImmersion (show x.base ⟶ T from c.base))
      (term : Nonempty (IsTerminal (CostructuredArrow.mk c))),
      let C : ClosedBaseChangeChart D.zero := ⟨T, τ.vcomp b, (map g).obj x, c, cl, term⟩
      verticalChartArrow D C ≫ eqToHom (Functor.congr_obj e (schemePointObject τ)) ≫ k = n := by
  intro c e cl term C
  have nat {F F' : V.toSchPseudofunctor.CoGrothendieck ⥤ W.toSchPseudofunctor.CoGrothendieck}
      (a : F = F') : F.map l ≫ eqToHom (Functor.congr_obj a (schemePointObject τ)) =
        eqToHom (Functor.congr_obj a ((map i).obj x)) ≫ F'.map l := by
    subst F'
    simp
  have he := nat e
  rw [Functor.comp_map] at he
  unfold verticalChartArrow
  dsimp only [C, c]
  rw [Functor.map_comp, coneSpecialization_projectCell g D.zero i b D.proj h cell hc x,
    Category.assoc, Category.assoc, ← Category.assoc _ (eqToHom _) k, he,
    Category.assoc, hl]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
end HodgeAtoms.Stack
