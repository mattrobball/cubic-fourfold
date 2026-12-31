module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coefficient_transport
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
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

/-- On the universal curve the marked coefficient map splits off the
fixed summand for translation, using the given equivariant model. -/
theorem bigJFixed_section_separation {X U TU TY V : StackInGroupoids.{0}}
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
    let P := dmStackDerivedPullback k hU hTU
    let Q := dmStackDerivedPullback k₂ hU hTU
    let J := dmStackDerivedPullback r hU hX
    let L := dmStackDerivedPullback D hV hX
    let act := (dmEtaleDerivedTriangleComparison p τ g ep hTY hY hV).symm.app Z ≪≫
      (dmStackDerivedPullback τ hTY hV).mapIso θ ≪≫
      (dmEtaleDerivedTriangleComparison a τ g ea hTY hY hV).app Z
    ∀ {W : D[V]} (δ : (dmStackDerivedPullback g hY hV).obj Z ⟶ W),
      (∃ s, s ≫ δ = 𝟙 W ∧ act.inv ≫ δ = δ ∧ s ≫ act.inv = s ∧
        IsIso (act.inv - 𝟙 _ + δ ≫ s)) →
    ∀ {B : D[U]} (j : B ≅ A) (β : P.obj B ≅ Q.obj B),
      P.map j.inv ≫ β.hom = α.hom ≫ Q.map j.inv →
    ∀ {C : D[X]} (u : J.obj B ≅ L.obj ((dmStackDerivedPullback g hY hV).obj Z))
      (v : C ≅ L.obj W), u.hom = J.map j.hom ≫ ψ.inv.app Z →
    let q := u.hom ≫ L.map δ ≫ v.inv
    let t := (dmEtaleDerivedTriangleComparison k i r e hTU hU hX).inv.app B ≫
      (dmStackDerivedPullback i hTU hX).map β.hom ≫
      (dmEtaleDerivedTriangleComparison k₂ i r e₂ hTU hU hX).hom.app B
    ∃ s, s ≫ q = 𝟙 C ∧ t ≫ q = q ∧ s ≫ t = s ∧ IsIso (t - 𝟙 _ + q ≫ s) := by
  intro ψ α A P Q J L act W δ hs B j β hj C u v hu q t
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := hs
  have hsec := bigJFixed_section_restriction hY hX hU hTU hTY hV F H p a k k₂
    b c i r e e₂ g D cell τ ep ea h Z θ
  let E := dmEtaleDerivedTriangleComparison k i r e hTU hU hX
  let E₂ := dmEtaleDerivedTriangleComparison k₂ i r e₂ hTU hU hX
  let I := dmStackDerivedPullback i hTU hX
  have hh := bigJFixed_translateSquare I E E₂ α β j.inv hj
  have : L.Additive := dmStackDerivedPullback_additive D hV hX
  refine bigJFixed_coefficient_transport L δ s h₁ act h₂ h₃ h₄ u v t ?_
  have he : J.map j.inv ≫ u.hom = ψ.inv.app Z := by
    rw [hu, ← Category.assoc, ← J.map_comp, j.inv_hom_id, J.map_id, Category.id_comp]
  have ht : J.map j.inv ≫ t = (E.inv.app A ≫ I.map α.hom ≫ E₂.hom.app A) ≫ J.map j.inv :=
    hh.symm
  rw [← cancel_epi (J.map j.inv), ← Category.assoc, ht, Category.assoc, he,
    ← Category.assoc (J.map j.inv), he]
  exact hsec
end HodgeAtoms.Stack
