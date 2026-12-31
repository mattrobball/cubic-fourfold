module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translate_conjugate
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}}
local notation "Y" => (schemeStack S)

/-- Translation of restricted obstruction descent on a test curve is the
pullback of the translated target action under the curve comparison. -/
theorem bigJFixed_section_restriction {X U TU TY V : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hTU : IsDeligneMumford TU) (hTY : IsDeligneMumford TY) (hV : IsDeligneMumford V)
    (F : StackInGroupoids.Hom U Y) (H : StackInGroupoids.Hom TU TY)
    (p a : StackInGroupoids.Hom TY Y) (k k₂ : StackInGroupoids.Hom TU U)
    (b : Cell(TU,Y;k.vcomp F,H.vcomp p)) (c : Cell(TU,Y;k₂.vcomp F,H.vcomp a))
    (i : StackInGroupoids.Hom X TU) (r : StackInGroupoids.Hom X U)
    (e : Cell(X,U;i.vcomp k,r)) (e₂ : Cell(X,U;i.vcomp k₂,r))
    (g : StackInGroupoids.Hom V Y) (D : StackInGroupoids.Hom X V)
    (cell : Cell(X,Y;r.vcomp F,D.vcomp g))
    (τ : StackInGroupoids.Hom V TY) (ep : Cell(V,Y;τ.vcomp p,g)) (ea : Cell(V,Y;τ.vcomp a,g))
    (h : Cell(X,TY;i.vcomp H,D.vcomp τ)) (Z : D[Y])
    (θ : (dmStackDerivedPullback p hY hTY).obj Z ≅ (dmStackDerivedPullback a hY hTY).obj Z) :
    let ψ := (dmDerivedPullbackCompIso g D hY hV hX).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hX cell).symm ≪≫ dmDerivedPullbackCompIso F r hY hU hX
    let α := fixedObstructionDescentIso F H p a k k₂ b c hY hU hTY hTU Z θ
    let A := (dmStackDerivedPullback F hY hU).obj Z
    let t := (dmEtaleDerivedTriangleComparison k i r e hTU hU hX).inv.app A ≫
      (dmStackDerivedPullback i hTU hX).map α.hom ≫
      (dmEtaleDerivedTriangleComparison k₂ i r e₂ hTU hU hX).hom.app A
    let opT := (dmEtaleDerivedTriangleComparison p τ g ep hTY hY hV).inv.app Z ≫
      (dmStackDerivedPullback τ hTY hV).map θ.hom ≫
      (dmEtaleDerivedTriangleComparison a τ g ea hTY hY hV).hom.app Z
    t ≫ ψ.inv.app Z = ψ.inv.app Z ≫ (dmStackDerivedPullback D hV hX).map opT := by
  intro ψ α A t opT
  let C := (dmDerivedPullbackCompIso H i hTY hTU hX).symm ≪≫
    dmEtaleDerivedTwoMorphism hTY hX h ≪≫ dmDerivedPullbackCompIso τ D hTY hV hX
  let I := dmStackDerivedPullback i hTU hX
  let B := dmDerivedPullbackSquareOfTwoCell F k p H b hY hU hTY hTU
  let E := dmDerivedPullbackSquareOfTwoCell F k₂ a H c hY hU hTY hTU
  let P := dmEtaleDerivedTriangleComparison k i r e hTU hU hX
  let R := dmEtaleDerivedTriangleComparison k₂ i r e₂ hTU hU hX
  have hx := bigJFixed_translate_conjugate (dmStackDerivedPullback D hV hX)
    (I.mapIso ((dmStackDerivedPullback H hTY hTU).mapIso θ))
    ((dmStackDerivedPullback τ hTY hV).mapIso θ)
    (C.app _) (C.app _) (ψ.app Z).symm
    ((dmEtaleDerivedTriangleComparison p τ g ep hTY hY hV).app Z)
    ((dmEtaleDerivedTriangleComparison a τ g ea hTY hY hV).app Z)
    (I.mapIso (B.app Z).symm ≪≫ P.app A) (I.mapIso (E.app Z).symm ≪≫ R.app A)
    (bigJFixed_section_comparison hY hX hU hTU hTY hV F H p k b i r e g D cell τ ep h Z)
    (bigJFixed_section_comparison hY hX hU hTU hTY hV F H a k₂ c i r e₂ g D cell τ ea h Z)
    (C.hom.naturality θ.hom)
  have ht : t = ψ.inv.app Z ≫ (dmStackDerivedPullback D hV hX).map opT ≫ ψ.hom.app Z := by
    dsimp only [t, α]
    rw [fixedObstructionDescentIso_def]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc]
    simpa only [I, P, R, B, E, opT, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Functor.map_comp,
      Category.assoc] using hx
  rw [ht, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  exact congrArg (ψ.inv.app Z ≫ ·) (Category.comp_id _)

end HodgeAtoms.Stack
